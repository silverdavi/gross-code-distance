/-!
# An upper bound on the distance of the gross code family

The bivariate bicycle codes of arXiv:2506.03094, Section 5, have qubits on two copies of
an `l × m` torus, with `l = 6(r + b)`, `m = 6r`, `b ∈ {0, 1}`, and polynomials

  A = 1 + y + x^3 y^{-1},   B = 1 + x + x^{-1} y^{-3}.

The paper conjectures distance `6(2r + b - 1)`. For every `t ≥ 1` and every `l` divisible
by 6, this file gives an X operator on the `l × 762t` torus that commutes with every
Z check, is not a product of X checks, and has weight at most `1080t`. For `r = 127t` and
`b = 1` the conjectured distance is `1524t`.

The file uses Lean 4.36.0 without Mathlib.
-/

namespace GrossDistance

/-! ## 1. Finite-support 2D Laurent polynomials over `𝔽₂` -/

/-- A 2D Laurent polynomial over `𝔽₂`, represented as a list of exponent pairs `(i, j)`
    for monomials `x^i * y^j`, summed modulo 2. -/
abbrev F2Poly := List (Int × Int)

/-- Coefficient of `x^i * y^j` in `p` over `𝔽₂`. -/
def coeff (p : F2Poly) (i j : Int) : Bool :=
  match p with
  | [] => false
  | (a, b) :: rest => xor (decide (a = i ∧ b = j)) (coeff rest i j)

/-- Pointwise equality of Laurent polynomials over `𝔽₂`. -/
def samePoly (p q : F2Poly) : Prop :=
  ∀ i j : Int, coeff p i j = coeff q i j

theorem xor_comm' (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
theorem xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem xor_left_comm' (a b c : Bool) : xor a (xor b c) = xor b (xor a c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem xor_self' (a : Bool) : xor a a = false := by cases a <;> rfl
theorem false_xor' (a : Bool) : xor false a = a := by cases a <;> rfl
theorem xor_false' (a : Bool) : xor a false = a := by cases a <;> rfl

theorem samePoly_refl (p : F2Poly) : samePoly p p := fun _ _ => rfl

theorem samePoly_symm {p q : F2Poly} (h : samePoly p q) : samePoly q p :=
  fun i j => (h i j).symm

theorem samePoly_trans {p q r : F2Poly} (h1 : samePoly p q) (h2 : samePoly q r) :
    samePoly p r := fun i j => (h1 i j).trans (h2 i j)

theorem coeff_nil (i j : Int) : coeff [] i j = false := rfl

theorem coeff_cons (a b : Int) (p : F2Poly) (i j : Int) :
    coeff ((a, b) :: p) i j = xor (decide (a = i ∧ b = j)) (coeff p i j) := rfl

theorem coeff_append (p q : F2Poly) (i j : Int) :
    coeff (p ++ q) i j = xor (coeff p i j) (coeff q i j) := by
  induction p with
  | nil => rw [List.nil_append, coeff_nil, false_xor']
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      rw [List.cons_append, coeff_cons, coeff_cons, ih, xor_assoc']

theorem coeff_self_cancel (p : F2Poly) (i j : Int) :
    coeff (p ++ p) i j = false := by
  rw [coeff_append, xor_self']

theorem samePoly_add_comm (p q : F2Poly) : samePoly (p ++ q) (q ++ p) := by
  intro i j; rw [coeff_append, coeff_append, xor_comm']

theorem samePoly_add_assoc (p q r : F2Poly) : samePoly ((p ++ q) ++ r) (p ++ (q ++ r)) := by
  intro i j; rw [coeff_append, coeff_append, coeff_append, coeff_append, xor_assoc']

theorem samePoly_add_congr {p₁ p₂ q₁ q₂ : F2Poly}
    (hp : samePoly p₁ p₂) (hq : samePoly q₁ q₂) : samePoly (p₁ ++ q₁) (p₂ ++ q₂) := by
  intro i j; rw [coeff_append, coeff_append, hp i j, hq i j]

/-- Shift (multiply by `x^dx * y^dy`). -/
def shift (dx dy : Int) (p : F2Poly) : F2Poly :=
  p.map fun (a, b) => (a + dx, b + dy)

theorem coeff_shift (dx dy : Int) (p : F2Poly) (i j : Int) :
    coeff (shift dx dy p) i j = coeff p (i - dx) (j - dy) := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      change xor (decide (a + dx = i ∧ b + dy = j)) (coeff (shift dx dy tl) i j) =
             xor (decide (a = i - dx ∧ b = j - dy)) (coeff tl (i - dx) (j - dy))
      rw [ih]
      have h : (a + dx = i ∧ b + dy = j) ↔ (a = i - dx ∧ b = j - dy) := by
        constructor <;> (rintro ⟨h1, h2⟩; constructor <;> omega)
      simp only [h]

theorem shift_zero (p : F2Poly) : samePoly (shift 0 0 p) p := by
  intro i j; rw [coeff_shift, Int.sub_zero, Int.sub_zero]

theorem shift_add (dx₁ dy₁ dx₂ dy₂ : Int) (p : F2Poly) :
    samePoly (shift dx₁ dy₁ (shift dx₂ dy₂ p)) (shift (dx₁ + dx₂) (dy₁ + dy₂) p) := by
  intro i j
  rw [coeff_shift, coeff_shift, coeff_shift]
  have h1 : i - dx₁ - dx₂ = i - (dx₁ + dx₂) := by omega
  have h2 : j - dy₁ - dy₂ = j - (dy₁ + dy₂) := by omega
  rw [h1, h2]

theorem shift_append (dx dy : Int) (p q : F2Poly) :
    shift dx dy (p ++ q) = shift dx dy p ++ shift dx dy q := by
  simp only [shift, List.map_append]

theorem samePoly_shift_congr (dx dy : Int) {p q : F2Poly} (h : samePoly p q) :
    samePoly (shift dx dy p) (shift dx dy q) := by
  intro i j; rw [coeff_shift, coeff_shift, h]

/-- Multiplication of Laurent polynomials over `𝔽₂`. -/
def mul (p q : F2Poly) : F2Poly :=
  p.flatMap fun (a, b) => shift a b q

theorem mul_nil_left (q : F2Poly) : mul [] q = [] := rfl

theorem mul_cons_left (a b : Int) (p q : F2Poly) :
    mul ((a, b) :: p) q = shift a b q ++ mul p q := rfl

theorem mul_append_left (p₁ p₂ q : F2Poly) :
    mul (p₁ ++ p₂) q = mul p₁ q ++ mul p₂ q := by
  simp only [mul, List.flatMap_append]

theorem mul_append_right (p q₁ q₂ : F2Poly) :
    samePoly (mul p (q₁ ++ q₂)) (mul p q₁ ++ mul p q₂) := by
  induction p with
  | nil => intro i j; rfl
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      intro i j
      rw [mul_cons_left, shift_append, coeff_append, coeff_append, ih i j,
          mul_cons_left, mul_cons_left, coeff_append, coeff_append,
          coeff_append, coeff_append]
      have hx : ∀ (p1 p2 p3 p4 : Bool), xor (xor p1 p2) (xor p3 p4) = xor (xor p1 p3) (xor p2 p4) := by
        intro p1 p2 p3 p4; cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> rfl
      exact hx _ _ _ _

theorem mul_single_left (a b : Int) (q : F2Poly) :
    mul [(a, b)] q = shift a b q := by
  simp only [mul_cons_left, mul_nil_left, List.append_nil]

theorem mul_nil_right (p : F2Poly) : samePoly (mul p []) [] := by
  induction p with
  | nil => intro i j; rfl
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      intro i j
      rw [mul_cons_left, coeff_append, ih i j]
      rfl

theorem mul_comm (p q : F2Poly) : samePoly (mul p q) (mul q p) := by
  induction p with
  | nil => exact samePoly_symm (mul_nil_right q)
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      intro i j
      rw [mul_cons_left, coeff_append, ih i j]
      have hsingle : ∀ r : F2Poly, coeff (mul r [(a, b)]) i j = coeff (shift a b r) i j := by
        intro r
        induction r with
        | nil => rfl
        | cons rhd rtl rih =>
          cases rhd with
          | mk c d =>
            rw [mul_cons_left, coeff_append, rih]
            simp only [shift, List.map_cons, List.map_nil, coeff_cons, coeff_nil, xor_false']
            have heq : (c + a = i ∧ d + b = j) ↔ (a + c = i ∧ b + d = j) := by
              constructor <;> (rintro ⟨h1, h2⟩; constructor <;> omega)
            simp only [heq]
      rw [← hsingle q]
      have hstep : samePoly (mul q ((a, b) :: tl)) (mul q [(a, b)] ++ mul q tl) :=
        mul_append_right q [(a, b)] tl
      rw [hstep i j, coeff_append]

theorem samePoly_mul_congr_right (p : F2Poly) {q₁ q₂ : F2Poly} (h : samePoly q₁ q₂) :
    samePoly (mul p q₁) (mul p q₂) := by
  induction p with
  | nil => exact samePoly_refl []
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      exact samePoly_add_congr (samePoly_shift_congr a b h) ih

theorem samePoly_mul_congr_left {p₁ p₂ : F2Poly} (h : samePoly p₁ p₂) (q : F2Poly) :
    samePoly (mul p₁ q) (mul p₂ q) :=
  samePoly_trans (mul_comm p₁ q) (samePoly_trans (samePoly_mul_congr_right q h) (mul_comm q p₂))

theorem mul_shift_left (dx dy : Int) (p q : F2Poly) :
    samePoly (mul (shift dx dy p) q) (shift dx dy (mul p q)) := by
  induction p with
  | nil => intro i j; rfl
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      intro i j
      change coeff (shift (a + dx) (b + dy) q ++ mul (shift dx dy tl) q) i j =
             coeff (shift dx dy (shift a b q ++ mul tl q)) i j
      rw [shift_append, coeff_append, coeff_append, ih i j]
      have h1 := shift_add dx dy a b q i j
      have hcomm : a + dx = dx + a ∧ b + dy = dy + b := by omega
      rw [hcomm.1, hcomm.2, ← h1]

theorem mul_assoc (p q r : F2Poly) : samePoly (mul (mul p q) r) (mul p (mul q r)) := by
  induction p with
  | nil => intro i j; rfl
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      intro i j
      rw [mul_cons_left, mul_append_left, coeff_append, mul_cons_left, coeff_append,
          mul_shift_left a b q r i j, ih i j]

/-! ## 2. Normalization and representation-independent Hamming weight -/

/-- Toggle presence of a monomial in a duplicate-free list (addition modulo 2). -/
def toggle (m : Int × Int) : F2Poly → F2Poly
  | [] => [m]
  | x :: xs => if x = m then xs else x :: toggle m xs

theorem coeff_toggle (m : Int × Int) (p : F2Poly) (i j : Int) :
    coeff (toggle m p) i j = xor (decide (m = (i, j))) (coeff p i j) := by
  induction p with
  | nil =>
    cases m with | mk c d =>
    simp only [toggle, coeff_cons, coeff_nil, Prod.mk.injEq]
  | cons x xs ih =>
    cases x with | mk a b =>
    cases m with | mk c d =>
    simp only [toggle]
    split
    · rename_i heq
      cases heq
      simp only [coeff_cons, Prod.mk.injEq]
      rw [← xor_assoc', xor_self', false_xor']
    · simp only [coeff_cons, ih, Prod.mk.injEq]
      rw [xor_left_comm']

theorem mem_toggle_of_ne {m x : Int × Int} {p : F2Poly} (hne : x ≠ m) :
    x ∈ toggle m p ↔ x ∈ p := by
  induction p with
  | nil => simp [toggle, hne]
  | cons y ys ih =>
    simp only [toggle]
    split
    · rename_i heq; subst heq; simp [hne]
    · simp [ih]

theorem nodup_toggle (m : Int × Int) {p : F2Poly} (hnd : p.Nodup) :
    (toggle m p).Nodup := by
  induction p with
  | nil => simp [toggle]
  | cons y ys ih =>
    have ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    simp only [toggle]
    split
    · exact hys
    · rename_i hne
      apply List.nodup_cons.mpr
      refine ⟨?_, ih hys⟩
      rw [mem_toggle_of_ne hne]
      exact hy

theorem length_toggle_le (m : Int × Int) (p : F2Poly) :
    (toggle m p).length ≤ p.length + 1 := by
  induction p with
  | nil => simp [toggle]
  | cons y ys ih =>
    simp only [toggle]
    split
    · simp; omega
    · simp; omega

/-- Normalize a Laurent polynomial into a duplicate-free list of nonzero monomials. -/
def normalize (p : F2Poly) : F2Poly :=
  p.foldr toggle []

theorem coeff_normalize (p : F2Poly) (i j : Int) :
    coeff (normalize p) i j = coeff p i j := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      simp only [normalize, List.foldr_cons] at ih ⊢
      rw [coeff_toggle, ih, coeff_cons]
      simp only [Prod.mk.injEq]

theorem nodup_normalize (p : F2Poly) : (normalize p).Nodup := by
  induction p with
  | nil => simp [normalize]
  | cons hd tl ih =>
    simp only [normalize, List.foldr_cons] at ih ⊢
    exact nodup_toggle hd ih

theorem length_normalize_le (p : F2Poly) : (normalize p).length ≤ p.length := by
  induction p with
  | nil => simp [normalize]
  | cons hd tl ih =>
    simp only [normalize, List.foldr_cons] at ih ⊢
    have := length_toggle_le hd (tl.foldr toggle [])
    simp only [List.length_cons]
    omega

theorem coeff_of_nodup {p : F2Poly} (hnd : p.Nodup) (i j : Int) :
    coeff p i j = decide ((i, j) ∈ p) := by
  induction p with
  | nil => simp [coeff]
  | cons hd tl ih =>
    have ⟨hhead, htl⟩ := List.nodup_cons.mp hnd
    cases hd with
    | mk a b =>
      rw [coeff_cons, ih htl]
      by_cases h : a = i ∧ b = j
      · rcases h with ⟨rfl, rfl⟩
        have hnot : (a, b) ∉ tl := hhead
        simp [hnot]
      · have hd1 : decide (a = i ∧ b = j) = false := decide_eq_false h
        have hne : (i, j) ≠ (a, b) := by
          intro heq; cases heq; exact h ⟨rfl, rfl⟩
        rw [hd1, false_xor']
        simp only [List.mem_cons, hne, false_or]

theorem mem_normalize_iff (p : F2Poly) (i j : Int) :
    (i, j) ∈ normalize p ↔ coeff p i j = true := by
  rw [← coeff_normalize p i j, coeff_of_nodup (nodup_normalize p) i j]
  simp

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    have ⟨ha, has⟩ := List.nodup_cons.mp hnd
    have hmem : a ∈ l₂ := hsub a (by simp)
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem hmem
      have hpos : 0 < l₂.length := List.length_pos_of_mem hmem
      omega
    have hsub' : ∀ x, x ∈ as → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (by simp [hx]))
    have hih := ih has hsub'
    simp only [List.length_cons]
    omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hx (hinj y x hfy ▸ hy)

/-- Representation-independent Hamming weight (cardinality of the nonzero support). -/
def weight (p : F2Poly) : Nat :=
  (normalize p).length

theorem weight_le_length (p : F2Poly) : weight p ≤ p.length :=
  length_normalize_le p

theorem weight_eq_length_of_nodup {p : F2Poly} (hnd : p.Nodup) : weight p = p.length := by
  have h1 : (normalize p).length ≤ p.length := length_normalize_le p
  have h2 : p.length ≤ (normalize p).length :=
    length_le_of_nodup_subset hnd fun ⟨i, j⟩ hm => by
      rw [mem_normalize_iff, coeff_of_nodup hnd]; simp [hm]
  exact Nat.le_antisymm h1 h2

theorem weight_congr {p q : F2Poly} (h : samePoly p q) : weight p = weight q := by
  have h1 : (normalize p).length ≤ (normalize q).length :=
    length_le_of_nodup_subset (nodup_normalize p) fun ⟨i, j⟩ hm => by
      rw [mem_normalize_iff] at hm ⊢; rwa [← h i j]
  have h2 : (normalize q).length ≤ (normalize p).length :=
    length_le_of_nodup_subset (nodup_normalize q) fun ⟨i, j⟩ hm => by
      rw [mem_normalize_iff] at hm ⊢; rwa [h i j]
  exact Nat.le_antisymm h1 h2

theorem weight_append_le (p q : F2Poly) : weight (p ++ q) ≤ weight p + weight q := by
  have hsame : samePoly (p ++ q) (normalize p ++ normalize q) := by
    intro i j; rw [coeff_append, coeff_append, coeff_normalize, coeff_normalize]
  rw [weight_congr hsame]
  have hle := weight_le_length (normalize p ++ normalize q)
  rw [List.length_append] at hle
  exact hle

theorem weight_shift (dx dy : Int) (p : F2Poly) : weight (shift dx dy p) = weight p := by
  have hsame : samePoly (shift dx dy p) (shift dx dy (normalize p)) :=
    samePoly_shift_congr dx dy (fun i j => (coeff_normalize p i j).symm)
  rw [weight_congr hsame]
  have hnd : (shift dx dy (normalize p)).Nodup := by
    apply nodup_map_of_inj _ (nodup_normalize p)
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    simp only [Prod.mk.injEq] at heq
    have ha : a₁ = a₂ := by omega
    have hb : b₁ = b₂ := by omega
    rw [ha, hb]
  rw [weight_eq_length_of_nodup hnd]
  simp only [shift, List.length_map, weight]

/-- Exact cancellation bound: if `cs` is a duplicate-free list of monomials present
    in both `p` and `q`, then adding `p` and `q` saves at least `2 * cs.length`. -/
theorem weight_append_cancel_le (p q cs : F2Poly) (hcs : cs.Nodup)
    (hp : ∀ c ∈ cs, coeff p c.1 c.2 = true)
    (hq : ∀ c ∈ cs, coeff q c.1 c.2 = true) :
    weight (p ++ q) + 2 * cs.length ≤ weight p + weight q := by
  have hsplit : ∀ (L : F2Poly),
      (L.filter fun x => decide (x ∉ cs)).length +
      (L.filter fun x => decide (x ∈ cs)).length = L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x ∈ cs
      · simp only [List.filter_cons, hx, not_true_eq_false, decide_false, decide_true,
                   Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [List.filter_cons, hx, not_false_eq_true, decide_true, decide_false,
                   Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
  have hlen_filter : ∀ (L : F2Poly), L.Nodup → (∀ c ∈ cs, c ∈ L) →
      (L.filter fun x => decide (x ∉ cs)).length + cs.length = L.length := by
    intro L hLnd hsub
    have hs := hsplit L
    have hLcs_nd : (L.filter fun x => decide (x ∈ cs)).Nodup := hLnd.filter _
    have hcs_eq : (L.filter fun x => decide (x ∈ cs)).length = cs.length := by
      apply Nat.le_antisymm
      · exact length_le_of_nodup_subset hLcs_nd fun x hx =>
          decide_eq_true_eq.mp (List.mem_filter.mp hx).2
      · exact length_le_of_nodup_subset hcs fun x hx =>
          List.mem_filter.mpr ⟨hsub x hx, decide_eq_true hx⟩
    omega
  have hPsub : ∀ c ∈ cs, c ∈ normalize p := fun c hc => by
    cases c with | mk i j => exact (mem_normalize_iff p i j).mpr (hp (i, j) hc)
  have hQsub : ∀ c ∈ cs, c ∈ normalize q := fun c hc => by
    cases c with | mk i j => exact (mem_normalize_iff q i j).mpr (hq (i, j) hc)
  have hP'len := hlen_filter (normalize p) (nodup_normalize p) hPsub
  have hQ'len := hlen_filter (normalize q) (nodup_normalize q) hQsub
  have hsub_union : ∀ x, x ∈ normalize (p ++ q) →
      x ∈ (normalize p).filter (fun y => decide (y ∉ cs)) ++
          (normalize q).filter (fun y => decide (y ∉ cs)) := by
    intro ⟨i, j⟩ hx
    rw [mem_normalize_iff, coeff_append] at hx
    have hnotcs : (i, j) ∉ cs := by
      intro hmem
      rw [hp (i, j) hmem, hq (i, j) hmem] at hx
      cases hx
    by_cases h1 : coeff p i j = true
    · exact List.mem_append_left _ (List.mem_filter.mpr
        ⟨(mem_normalize_iff p i j).mpr h1, decide_eq_true hnotcs⟩)
    · have h1f : coeff p i j = false := by cases h : coeff p i j <;> simp_all
      rw [h1f, false_xor'] at hx
      exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨(mem_normalize_iff q i j).mpr hx, decide_eq_true hnotcs⟩)
  have hle : (normalize (p ++ q)).length ≤
      ((normalize p).filter (fun y => decide (y ∉ cs)) ++
       (normalize q).filter (fun y => decide (y ∉ cs))).length :=
    length_le_of_nodup_subset (nodup_normalize (p ++ q)) hsub_union
  rw [List.length_append] at hle
  unfold weight
  omega

/-! ## 3. Map congruence, torus reduction, and quotient by `1 + y^m` -/

theorem coeff_map_toggle (f : Int × Int → Int × Int) (m₀ : Int × Int) (r : F2Poly) (i j : Int) :
    coeff ((toggle m₀ r).map f) i j =
      xor (decide (f m₀ = (i, j))) (coeff (r.map f) i j) := by
  induction r with
  | nil =>
    cases hf : f m₀ with | mk a b =>
    simp only [toggle, List.map_cons, List.map_nil, hf, coeff_cons, coeff_nil, Prod.mk.injEq]
  | cons x xs ih =>
    simp only [toggle]
    split
    · rename_i heq; subst heq
      cases hf : f x with | mk a b =>
      simp only [List.map_cons, hf, coeff_cons, Prod.mk.injEq]
      rw [← xor_assoc', xor_self', false_xor']
    · cases hfx : f x with | mk a b =>
      simp only [List.map_cons, hfx, coeff_cons, ih]
      rw [xor_left_comm']

theorem coeff_map_normalize (f : Int × Int → Int × Int) (r : F2Poly) (i j : Int) :
    coeff ((normalize r).map f) i j = coeff (r.map f) i j := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    simp only [normalize, List.foldr_cons] at ih ⊢
    rw [coeff_map_toggle, ih]
    cases hf : f hd with | mk a b =>
    simp only [List.map_cons, hf, coeff_cons, Prod.mk.injEq]

theorem coeff_map_erase (f : Int × Int → Int × Int) (x : Int × Int) {L : F2Poly}
    (hmem : x ∈ L) (i j : Int) :
    coeff (L.map f) i j = xor (decide (f x = (i, j))) (coeff ((L.erase x).map f) i j) := by
  induction L with
  | nil => cases hmem
  | cons z zs ih =>
    simp only [List.erase_cons]
    by_cases hzx : z = x
    · subst hzx
      have hbeq : (z == z) = true := beq_self_eq_true z
      rw [hbeq]
      cases hf : f z with | mk a b =>
      simp only [↓reduceIte, List.map_cons, hf, coeff_cons, Prod.mk.injEq]
    · have hmem' : x ∈ zs := by
        rcases List.mem_cons.mp hmem with heq | h'
        · exact absurd heq.symm hzx
        · exact h'
      have hbeq : (z == x) = false := beq_eq_false_iff_ne.mpr hzx
      rw [hbeq]
      cases hfz : f z with | mk a b =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, hfz, coeff_cons, ih hmem']
      rw [← xor_assoc', xor_comm' (decide (a = i ∧ b = j)) _, xor_assoc']

theorem ne_of_mem_erase_of_nodup {α : Type} [DecidableEq α] {x y : α} {l : List α}
    (hnd : l.Nodup) (hy : y ∈ l.erase x) : y ≠ x := by
  intro heq; subst heq
  induction l with
  | nil => cases hy
  | cons z zs ih =>
    have ⟨hz, hzs⟩ := List.nodup_cons.mp hnd
    simp only [List.erase_cons] at hy
    by_cases hzx : z = y
    · subst hzx; rw [beq_self_eq_true] at hy; exact hz hy
    · rw [beq_eq_false_iff_ne.mpr hzx] at hy
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hy
      rcases hy with rfl | h'
      · exact hzx rfl
      · exact ih hzs h'

theorem samePoly_map_of_nodup_iff (f : Int × Int → Int × Int) {r₁ r₂ : F2Poly}
    (hnd₁ : r₁.Nodup) (hnd₂ : r₂.Nodup) (hiff : ∀ x, x ∈ r₁ ↔ x ∈ r₂) :
    samePoly (r₁.map f) (r₂.map f) := by
  intro i j
  induction r₁ generalizing r₂ with
  | nil =>
    cases r₂ with
    | nil => rfl
    | cons y ys => exact absurd ((hiff y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd₁
    have hx2 : x ∈ r₂ := (hiff x).mp (by simp)
    have hrem_iff : ∀ y, y ∈ xs ↔ y ∈ r₂.erase x := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun heq => hx (by rw [← heq]; exact hy)
        exact List.mem_erase_of_ne hne |>.mpr ((hiff y).mp (by simp [hy]))
      · intro hy
        have hne : y ≠ x := ne_of_mem_erase_of_nodup hnd₂ hy
        have hmem : y ∈ r₂ := List.mem_of_mem_erase hy
        have := (hiff y).mpr hmem
        simp [hne] at this
        exact this
    have hih := ih hxs (hnd₂.erase x) hrem_iff
    rw [coeff_map_erase f x hx2 i j]
    cases hfx : f x with | mk a b =>
    simp only [List.map_cons, hfx, coeff_cons, Prod.mk.injEq]
    rw [hih]

/-- Any monomial-wise map preserves `samePoly` (hence induces an additive homomorphism). -/
theorem samePoly_map_congr (f : Int × Int → Int × Int) {p q : F2Poly} (h : samePoly p q) :
    samePoly (p.map f) (q.map f) := by
  intro i j
  rw [← coeff_map_normalize f p i j, ← coeff_map_normalize f q i j]
  exact samePoly_map_of_nodup_iff f (nodup_normalize p) (nodup_normalize q)
    (fun ⟨a, b⟩ => by rw [mem_normalize_iff, mem_normalize_iff, h a b]) i j

/-- Reduce `x`-exponents modulo `l`. -/
def reduceX (l : Nat) (p : F2Poly) : F2Poly :=
  p.map fun (a, b) => (a % (l : Int), b)

/-- Reduce `y`-exponents modulo `m`. -/
def reduceY (m : Nat) (p : F2Poly) : F2Poly :=
  p.map fun (a, b) => (a, b % (m : Int))

/-- Reduce both exponents modulo `(l, m)`. -/
def reduceTorus (l m : Nat) (p : F2Poly) : F2Poly :=
  p.map fun (a, b) => (a % (l : Int), b % (m : Int))

theorem samePoly_reduceX_congr (l : Nat) {p q : F2Poly} (h : samePoly p q) :
    samePoly (reduceX l p) (reduceX l q) :=
  samePoly_map_congr (fun (a, b) => (a % (l : Int), b)) h

theorem samePoly_reduceY_congr (m : Nat) {p q : F2Poly} (h : samePoly p q) :
    samePoly (reduceY m p) (reduceY m q) :=
  samePoly_map_congr (fun (a, b) => (a, b % (m : Int))) h

theorem samePoly_reduceTorus_congr (l m : Nat) {p q : F2Poly} (h : samePoly p q) :
    samePoly (reduceTorus l m p) (reduceTorus l m q) :=
  samePoly_map_congr (fun (a, b) => (a % (l : Int), b % (m : Int))) h

theorem reduceTorus_eq_reduceY_reduceX (l m : Nat) (p : F2Poly) :
    reduceTorus l m p = reduceY m (reduceX l p) := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    cases hd; simp only [reduceTorus, reduceY, reduceX, List.map_cons] at ih ⊢; rw [ih]

theorem reduceX_append (l : Nat) (p q : F2Poly) :
    reduceX l (p ++ q) = reduceX l p ++ reduceX l q := by
  simp only [reduceX, List.map_append]

theorem reduceTorus_append (l m : Nat) (p q : F2Poly) :
    reduceTorus l m (p ++ q) = reduceTorus l m p ++ reduceTorus l m q := by
  simp only [reduceTorus, List.map_append]

theorem weight_reduceTorus_le (l m : Nat) (p : F2Poly) :
    weight (reduceTorus l m p) ≤ weight p := by
  have hsame : samePoly (reduceTorus l m p) (reduceTorus l m (normalize p)) :=
    samePoly_reduceTorus_congr l m (fun i j => (coeff_normalize p i j).symm)
  rw [weight_congr hsame]
  have hle := weight_le_length (reduceTorus l m (normalize p))
  simp only [reduceTorus, List.length_map, weight] at hle ⊢
  exact hle

theorem reduceX_mul_left (l : Nat) (p q : F2Poly) :
    samePoly (reduceX l (mul (reduceX l p) q)) (reduceX l (mul p q)) := by
  induction p with
  | nil => intro i j; rfl
  | cons hd tl ih =>
    cases hd with | mk a b =>
    intro i j
    change coeff (reduceX l (shift (a % (l : Int)) b q ++ mul (reduceX l tl) q)) i j =
           coeff (reduceX l (shift a b q ++ mul tl q)) i j
    rw [reduceX_append, reduceX_append, coeff_append, coeff_append, ih i j]
    have hshift : ∀ r : F2Poly,
        coeff (reduceX l (shift (a % (l : Int)) b r)) i j =
          coeff (reduceX l (shift a b r)) i j := by
      intro r
      induction r with
      | nil => rfl
      | cons rhd rtl rih =>
        cases rhd with | mk c d =>
        change xor (decide ((c + a % (l : Int)) % (l : Int) = i ∧ d + b = j))
                   (coeff (reduceX l (shift (a % (l : Int)) b rtl)) i j) =
               xor (decide ((c + a) % (l : Int) = i ∧ d + b = j))
                   (coeff (reduceX l (shift a b rtl)) i j)
        have hmod : (c + a % (l : Int)) % (l : Int) = (c + a) % (l : Int) := by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        rw [hmod, rih]
    rw [hshift q]

theorem samePoly_reduceTorus_of_reduceX_eq {l m : Nat} {p q : F2Poly}
    (h : samePoly (reduceX l p) (reduceX l q)) :
    samePoly (reduceTorus l m p) (reduceTorus l m q) := by
  rw [reduceTorus_eq_reduceY_reduceX, reduceTorus_eq_reduceY_reduceX]
  exact samePoly_reduceY_congr m h

/-- The polynomial `1 + y^m`. -/
def oneAddYm (m : Nat) : F2Poly := [(0, 0), (0, (m : Int))]

/-- Telescoping sum `∑_{k=0}^{n-1} x^a * y^{start + k * m}`. -/
def teleSum (m : Nat) (a start : Int) : Nat → F2Poly
  | 0 => []
  | n + 1 => (a, start) :: teleSum m a (start + (m : Int)) n

theorem mul_oneAddYm_teleSum (m : Nat) (a start : Int) (n : Nat) :
    samePoly (mul (oneAddYm m) (teleSum m a start n))
             [(a, start), (a, start + (n : Int) * (m : Int))] := by
  induction n generalizing start with
  | zero =>
    intro i j
    simp only [teleSum, Int.natCast_zero, Int.zero_mul, Int.add_zero,
               coeff_cons, coeff_nil, xor_false', xor_self']
    exact mul_nil_right (oneAddYm m) i j
  | succ n ih =>
    intro i j
    have hmul : samePoly (mul (oneAddYm m) ((a, start) :: teleSum m a (start + m) n))
        (mul (oneAddYm m) [(a, start)] ++ mul (oneAddYm m) (teleSum m a (start + m) n)) :=
      mul_append_right (oneAddYm m) [(a, start)] (teleSum m a (start + m) n)
    rw [teleSum, hmul i j, coeff_append, ih (start + m) i j]
    have h1 : coeff (mul (oneAddYm m) [(a, start)]) i j =
        xor (decide (a = i ∧ start = j)) (decide (a = i ∧ start + m = j)) := by
      simp only [oneAddYm, mul_cons_left, mul_nil_left, shift, List.map_cons, List.map_nil,
                 coeff_append, coeff_cons, coeff_nil, Int.add_zero, xor_false']
    rw [h1]
    simp only [coeff_cons, coeff_nil, xor_false']
    have hstep : start + (m : Int) + (n : Int) * (m : Int) =
        start + ((n + 1 : Nat) : Int) * (m : Int) := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
    rw [hstep, xor_assoc', ← xor_assoc' (decide (a = i ∧ start + ↑m = j)) _ _,
        xor_self', false_xor']

/-- Constructive quotient of `x^a * (y^b + y^{b % m})` by `1 + y^m`. -/
def teleTerm (m : Nat) (a b : Int) : F2Poly :=
  let r := b % (m : Int)
  match b / (m : Int) with
  | Int.ofNat n => teleSum m a r n
  | Int.negSucc n => teleSum m a b (n + 1)

theorem mul_oneAddYm_teleTerm (m : Nat) (_hm : 0 < m) (a b : Int) :
    samePoly (mul (oneAddYm m) (teleTerm m a b))
             [(a, b), (a, b % (m : Int))] := by
  have hdiv : (m : Int) * (b / (m : Int)) + b % (m : Int) = b := Int.mul_ediv_add_emod b m
  unfold teleTerm
  cases hd : b / (m : Int) with
  | ofNat n =>
    intro i j
    rw [mul_oneAddYm_teleSum m a (b % m) n i j]
    have hb : b % (m : Int) + (n : Int) * (m : Int) = b := by
      rw [hd] at hdiv
      have hc : (n : Int) * (m : Int) = (m : Int) * Int.ofNat n := by
        change (n : Int) * (m : Int) = (m : Int) * (n : Int)
        exact Int.mul_comm _ _
      omega
    rw [hb, coeff_cons, coeff_cons, coeff_nil, xor_false',
        coeff_cons, coeff_cons, coeff_nil, xor_false', xor_comm']
  | negSucc n =>
    intro i j
    rw [mul_oneAddYm_teleSum m a b (n + 1) i j]
    have hr : b + ((n + 1 : Nat) : Int) * (m : Int) = b % (m : Int) := by
      rw [hd] at hdiv
      have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := Int.negSucc_eq n
      rw [hneg] at hdiv
      have hmul : (m : Int) * (-((n + 1 : Nat) : Int)) = -(((n + 1 : Nat) : Int) * (m : Int)) := by
        rw [Int.mul_neg, Int.mul_comm]
      rw [hmul] at hdiv
      omega
    rw [hr]

/-- Constructive quotient of `p + reduceY m p` by `1 + y^m`. -/
def quoY (m : Nat) (p : F2Poly) : F2Poly :=
  p.flatMap fun (a, b) => teleTerm m a b

theorem mul_oneAddYm_quoY (m : Nat) (hm : 0 < m) (p : F2Poly) :
    samePoly (mul (oneAddYm m) (quoY m p)) (p ++ reduceY m p) := by
  induction p with
  | nil => intro i j; rfl
  | cons hd tl ih =>
    cases hd with | mk a b =>
    intro i j
    simp only [quoY, List.flatMap_cons, reduceY, List.map_cons] at ih ⊢
    rw [mul_append_right (oneAddYm m) (teleTerm m a b) _ i j, coeff_append,
        mul_oneAddYm_teleTerm m hm a b i j, ih i j]
    rw [coeff_cons, coeff_cons, coeff_nil, xor_false',
        List.cons_append, coeff_cons, coeff_append,
        coeff_append tl ((a, b % (m : Int)) :: List.map (fun x => (x.1, x.2 % (m : Int))) tl) i j,
        coeff_cons a (b % (m : Int)) (List.map (fun x => (x.1, x.2 % (m : Int))) tl) i j]
    have hx : ∀ (p1 p2 p3 p4 : Bool), xor (xor p1 p2) (xor p3 p4) = xor p1 (xor p3 (xor p2 p4)) := by
      intro p1 p2 p3 p4; cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> rfl
    exact hx _ _ _ _

/-! ## 4. Monic cancellation over any additive structure (and commutative rings) -/

/-- General monic cancellation for `1 + y^m` over any type with `zero` and `add`.
    If `f : Int → R` vanishes above `hi`, `m ≥ 1`, and `f j + f (j - m) = 0` for all `j`,
    then `f j = 0` for all `j`. This holds even when `R` has zero divisors. -/
theorem monic_one_add_ym_cancel {R : Type} (zero : R) (add : R → R → R)
    (zero_add : ∀ a, add zero a = a) (m : Nat) (hm : 0 < m)
    (f : Int → R) (hi : Int) (hbound : ∀ j : Int, hi < j → f j = zero)
    (hzero : ∀ j : Int, add (f j) (f (j - (m : Int))) = zero) :
    ∀ j : Int, f j = zero := by
  have hstep : ∀ k : Nat, ∀ j : Int, hi - (k : Int) < j → f j = zero := by
    intro k
    induction k with
    | zero =>
      intro j hj
      exact hbound j (by omega)
    | succ k ih =>
      intro j hj
      have hjm : hi - (k : Int) < j + (m : Int) := by omega
      have hfj : f (j + (m : Int)) = zero := ih (j + (m : Int)) hjm
      have hz := hzero (j + (m : Int))
      rw [hfj, zero_add] at hz
      have hsub : j + (m : Int) - (m : Int) = j := by omega
      rwa [hsub] at hz
  intro j
  exact hstep (hi - j + 1).toNat j (by omega)

/-- Structure bundling a commutative ring (used to state ring-level monic cancellation). -/
structure CommRingLike (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Abstract Laurent polynomial over a commutative ring `R` with explicit support bounds. -/
structure RingLaurent (R : Type) (CR : CommRingLike R) where
  coeff : Int → R
  lo : Int
  hi : Int
  vanish_lo : ∀ j, j < lo → coeff j = CR.zero
  vanish_hi : ∀ j, hi < j → coeff j = CR.zero

/-- Over ANY commutative ring `R` (even with zero divisors), multiplication by `1 + y^m`
    (`m ≥ 1`) is injective on `R[y^±1]`. -/
theorem ring_laurent_mul_one_add_ym_zero {R : Type} (CR : CommRingLike R)
    (m : Nat) (hm : 0 < m) (f : RingLaurent R CR)
    (h : ∀ j : Int, CR.add (f.coeff j) (f.coeff (j - (m : Int))) = CR.zero) :
    ∀ j : Int, f.coeff j = CR.zero :=
  monic_one_add_ym_cancel CR.zero CR.add CR.zero_add m hm f.coeff f.hi f.vanish_hi h

/-- Upper bound on all `y`-exponents appearing in `p`. -/
def maxY (p : F2Poly) : Int :=
  match p with
  | [] => 0
  | (_, b) :: rest => max b (maxY rest)

theorem coeff_eq_false_of_gt_maxY (p : F2Poly) (i j : Int) (h : maxY p < j) :
    coeff p i j = false := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with | mk a b =>
    simp only [maxY] at h
    have hb : b < j := by omega
    have htl : maxY tl < j := by omega
    rw [coeff_cons, ih htl, xor_false']
    exact decide_eq_false fun ⟨_, heq⟩ => by omega

/-- Monic cancellation in `K = (𝔽₂[x^±1]/(x^l - 1))[y^±1]`. -/
theorem cancel_oneAddYm_F2Poly (m : Nat) (hm : 0 < m) (p : F2Poly)
    (h : samePoly (mul (oneAddYm m) p) []) : samePoly p [] := by
  intro i j
  have hmul : ∀ j' : Int,
      xor (coeff p i j') (coeff p i (j' - (m : Int))) = false := by
    intro j'
    have hj := h i j'
    have h1 : coeff (mul (oneAddYm m) p) i j' =
        xor (coeff p i j') (coeff p i (j' - (m : Int))) := by
      rw [oneAddYm, mul_cons_left, mul_cons_left, mul_nil_left,
          coeff_append, coeff_append, coeff_nil, xor_false',
          shift_zero p i j', coeff_shift, Int.sub_zero]
    rw [h1] at hj
    exact hj
  exact monic_one_add_ym_cancel false xor false_xor' m hm (coeff p i) (maxY p)
    (fun j' hj' => coeff_eq_false_of_gt_maxY p i j' hj') hmul j

/-! ## 5. The code polynomials and the steps `S` and `K` -/

/-- `A(x, y) = 1 + y + x^3 * y^{-1}`. -/
def polyA : F2Poly := [(0, 0), (0, 1), (3, -1)]

/-- `B(x, y) = 1 + x + x^{-1} * y^{-3}`. -/
def polyB : F2Poly := [(0, 0), (1, 0), (-1, -3)]

/-- `C(x, y) = (1 + x^3) * (1 + y)`. -/
def polyC : F2Poly := [(0, 0), (3, 0), (0, 1), (3, 1)]

/-- Normalized `P = x * y^3 * B = 1 + (x + x^2) * y^3`. -/
def polyP : F2Poly := [(0, 0), (1, 3), (2, 3)]

/-- Normalized `R = x^{-3} * y * A = 1 + x^{-3} * (y + y^2)`. -/
def polyR : F2Poly := [(0, 0), (-3, 1), (-3, 2)]

theorem shift_polyB_eq_polyP : samePoly (shift 1 3 polyB) polyP := by
  intro i j
  change xor (decide (1 = i ∧ 3 = j)) (xor (decide (2 = i ∧ 3 = j)) (xor (decide (0 = i ∧ 0 = j)) false)) =
         xor (decide (0 = i ∧ 0 = j)) (xor (decide (1 = i ∧ 3 = j)) (xor (decide (2 = i ∧ 3 = j)) false))
  have hx : ∀ (a b c : Bool), xor a (xor b c) = xor c (xor a b) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  rw [xor_false', xor_false']; exact hx _ _ _

theorem shift_polyA_eq_polyR : samePoly (shift (-3) 1 polyA) polyR := by
  intro i j
  change xor (decide (-3 = i ∧ 1 = j)) (xor (decide (-3 = i ∧ 2 = j)) (xor (decide (0 = i ∧ 0 = j)) false)) =
         xor (decide (0 = i ∧ 0 = j)) (xor (decide (-3 = i ∧ 1 = j)) (xor (decide (-3 = i ∧ 2 = j)) false))
  have hx : ∀ (a b c : Bool), xor a (xor b c) = xor c (xor a b) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  rw [xor_false', xor_false']; exact hx _ _ _

/-- Converting a normalized pair `(U, V)` to `(u, v) = (x*y^3*U, x^{-3}*y*V)` preserves syndrome. -/
theorem normalized_syndrome (U V : F2Poly) :
    samePoly (mul (shift 1 3 U) polyB ++ mul (shift (-3) 1 V) polyA)
             (mul U polyP ++ mul V polyR) := by
  apply samePoly_add_congr
  · exact samePoly_trans (mul_shift_left 1 3 U polyB)
      (samePoly_trans (samePoly_shift_congr 1 3 (mul_comm U polyB))
        (samePoly_trans (samePoly_symm (mul_shift_left 1 3 polyB U))
          (samePoly_trans (samePoly_mul_congr_left shift_polyB_eq_polyP U)
            (mul_comm polyP U))))
  · exact samePoly_trans (mul_shift_left (-3) 1 V polyA)
      (samePoly_trans (samePoly_shift_congr (-3) 1 (mul_comm V polyA))
        (samePoly_trans (samePoly_symm (mul_shift_left (-3) 1 polyA V))
          (samePoly_trans (samePoly_mul_congr_left shift_polyA_eq_polyR V)
            (mul_comm polyR V))))

/-- A normalized step of displacement `(dx, dy)` satisfies
    `U * P + V * R = (1 + x^dx * y^dy) * C`. -/
def isStep (dx dy : Int) (U V : F2Poly) : Prop :=
  samePoly (mul U polyP ++ mul V polyR) (mul [(0, 0), (dx, dy)] polyC)

/-- Concatenation of two steps adds displacements and sums the shifted pairs. -/
theorem isStep_concat {dx₁ dy₁ dx₂ dy₂ : Int} {U₁ V₁ U₂ V₂ : F2Poly}
    (h₁ : isStep dx₁ dy₁ U₁ V₁) (h₂ : isStep dx₂ dy₂ U₂ V₂) :
    isStep (dx₁ + dx₂) (dy₁ + dy₂)
      (U₁ ++ shift dx₁ dy₁ U₂) (V₁ ++ shift dx₁ dy₁ V₂) := by
  intro i j
  rw [mul_append_left, mul_append_left]
  have hr : samePoly
      ((mul U₁ polyP ++ mul (shift dx₁ dy₁ U₂) polyP) ++
       (mul V₁ polyR ++ mul (shift dx₁ dy₁ V₂) polyR))
      ((mul U₁ polyP ++ mul V₁ polyR) ++
       shift dx₁ dy₁ (mul U₂ polyP ++ mul V₂ polyR)) := by
    intro a b
    rw [coeff_append, coeff_append, coeff_append,
        coeff_append, coeff_append, shift_append, coeff_append,
        mul_shift_left dx₁ dy₁ U₂ polyP a b,
        mul_shift_left dx₁ dy₁ V₂ polyR a b]
    rw [xor_assoc', xor_assoc']
    congr 1
    rw [xor_left_comm']
  rw [hr i j, coeff_append, h₁ i j, samePoly_shift_congr dx₁ dy₁ h₂ i j]
  have hshiftC : samePoly
      (shift dx₁ dy₁ (mul [(0, 0), (dx₂, dy₂)] polyC))
      (mul [(dx₁, dy₁), (dx₁ + dx₂, dy₁ + dy₂)] polyC) := by
    intro a b
    rw [mul_cons_left, mul_cons_left, mul_nil_left,
        mul_cons_left, mul_cons_left, mul_nil_left,
        shift_append, shift_append, coeff_append, coeff_append, coeff_append, coeff_append]
    have s1 := shift_add dx₁ dy₁ 0 0 polyC a b
    have s2 := shift_add dx₁ dy₁ dx₂ dy₂ polyC a b
    rw [Int.add_zero, Int.add_zero] at s1
    have snil : coeff (shift dx₁ dy₁ []) a b = coeff [] a b := rfl
    rw [s1, s2, snil]
  rw [hshiftC i j]
  rw [mul_cons_left, mul_cons_left, mul_nil_left,
      mul_cons_left, mul_cons_left, mul_nil_left,
      mul_cons_left, mul_cons_left, mul_nil_left,
      coeff_append, coeff_append, coeff_append, coeff_append,
      coeff_append, coeff_append, coeff_nil, xor_false', xor_false']
  rw [shift_zero polyC i j]
  rw [xor_assoc', ← xor_assoc' (coeff (shift dx₁ dy₁ polyC) i j) _ _,
      xor_self', false_xor']

/-! ### Step `S`: displacement `(-2, 7)`, weight `8` -/

def US : F2Poly := [(0, 0), (0, 3), (1, 3), (2, 3)]
def VS : F2Poly := [(3, 0), (3, 1), (1, 6), (4, 6)]

theorem weight_US : weight US = 4 := by
  have hnd : US.Nodup := by decide
  rw [weight_eq_length_of_nodup hnd]; rfl

theorem weight_VS : weight VS = 4 := by
  have hnd : VS.Nodup := by decide
  rw [weight_eq_length_of_nodup hnd]; rfl

theorem step_S_valid : isStep (-2) 7 US VS := by
  intro i j
  let ep (a b : Int) : Bool := decide (a = i ∧ b = j)
  have hP_cancel : ∀ (a00 a13 a23 a03 a16 a26 a36 a46 : Bool),
      xor (xor a00 (xor a13 a23))
          (xor (xor a03 (xor a16 a26))
               (xor (xor a13 (xor a26 a36))
                    (xor a23 (xor a36 a46)))) =
      xor (xor a00 a03) (xor a16 a46) := by
    intro a00 a13 a23 a03 a16 a26 a36 a46
    cases a00 <;> cases a13 <;> cases a23 <;> cases a03 <;>
    cases a16 <;> cases a26 <;> cases a36 <;> cases a46 <;> rfl
  have hP : coeff (mul US polyP) i j =
      xor (xor (ep 0 0) (ep 0 3)) (xor (ep 1 6) (ep 4 6)) := by
    simp only [US, polyP, mul_cons_left, mul_nil_left, shift, List.map_cons, List.map_nil,
               coeff_append, coeff_cons, coeff_nil, xor_false',
               Int.reduceAdd, Int.add_zero, Int.zero_add]
    exact hP_cancel _ _ _ _ _ _ _ _
  have hR_cancel : ∀ (a30 a01 a02 a31 a03 a16 am27 am28 a46 a17 a18 : Bool),
      xor (xor a30 (xor a01 a02))
          (xor (xor a31 (xor a02 a03))
               (xor (xor a16 (xor am27 am28))
                    (xor a46 (xor a17 a18)))) =
      xor (xor a03 (xor a16 a46))
          (xor (xor a30 (xor a01 a31))
               (xor (xor am27 a17) (xor am28 a18))) := by
    intro a30 a01 a02 a31 a03 a16 am27 am28 a46 a17 a18
    -- Rewrite using commutativity/associativity so only a02 needs a case split
    have hx : ∀ (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool),
        xor (xor b1 (xor b2 a02))
            (xor (xor b3 (xor a02 b4))
                 (xor (xor b5 (xor b6 b7))
                      (xor b8 (xor b9 b10)))) =
        xor (xor b4 (xor b5 b8))
            (xor (xor b1 (xor b2 b3))
                 (xor (xor b6 b9) (xor b7 b10))) := by
      intro b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      have s1 : xor (xor b1 (xor b2 a02)) (xor b3 (xor a02 b4)) =
          xor b4 (xor b1 (xor b2 b3)) := by
        cases a02 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl
      have s2 : xor (xor b5 (xor b6 b7)) (xor b8 (xor b9 b10)) =
          xor (xor b5 b8) (xor (xor b6 b9) (xor b7 b10)) := by
        cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> cases b9 <;> cases b10 <;> rfl
      rw [← xor_assoc', s1, s2]
      cases b4 <;> cases xor b1 (xor b2 b3) <;> cases xor b5 b8 <;>
        cases xor (xor b6 b9) (xor b7 b10) <;> rfl
    exact hx _ _ _ _ _ _ _ _ _ _
  have hR : coeff (mul VS polyR) i j =
      xor (xor (ep 0 3) (xor (ep 1 6) (ep 4 6)))
          (xor (xor (ep 3 0) (xor (ep 0 1) (ep 3 1)))
               (xor (xor (ep (-2) 7) (ep 1 7)) (xor (ep (-2) 8) (ep 1 8)))) := by
    simp only [VS, polyR, mul_cons_left, mul_nil_left, shift, List.map_cons, List.map_nil,
               coeff_append, coeff_cons, coeff_nil, xor_false',
               Int.reduceAdd, Int.add_zero, Int.zero_add]
    exact hR_cancel _ _ _ _ _ _ _ _ _ _ _
  rw [coeff_append, hP, hR]
  simp only [polyC, mul_cons_left, mul_nil_left, shift, List.map_cons, List.map_nil,
             coeff_append, coeff_cons, coeff_nil, xor_false',
             Int.reduceAdd, Int.add_zero, Int.zero_add]
  simp only [ep]
  rw [xor_assoc' (decide (0 = i ∧ 0 = j)) (decide (0 = i ∧ 3 = j)) _,
      xor_assoc' (decide (0 = i ∧ 0 = j)) _ _,
      ← xor_assoc' (xor (decide (0 = i ∧ 3 = j)) (xor (decide (1 = i ∧ 6 = j)) (decide (4 = i ∧ 6 = j)))) _ _,
      xor_self', false_xor']
  rw [xor_assoc']
  simp only [xor_assoc']

/-! ### Step `K`: displacement `(35, 68)`, weight `130` -/

def UK : F2Poly :=
  [
   (0, 0), (0, 3), (1, 3), (1, 6), (2, 3), (2, 9), (3, 9), (3, 12),
   (4, 6), (4, 15), (5, 9), (5, 12), (5, 15), (5, 18), (6, 9), (6, 12),
   (6, 15), (6, 18), (8, 12), (8, 15), (8, 18), (8, 21), (9, 15), (9, 17),
   (9, 20), (9, 21), (9, 24), (10, 15), (10, 20), (10, 21), (10, 23), (10, 26),
   (11, 20), (11, 26), (12, 24), (12, 26), (13, 23), (13, 25), (13, 27), (14, 28),
   (15, 26), (15, 28), (15, 30), (15, 31), (16, 29), (17, 28), (17, 29), (17, 31),
   (17, 34), (18, 31), (18, 34), (18, 37), (19, 31), (19, 40), (20, 31), (20, 37),
   (20, 40), (20, 43), (21, 40), (21, 46), (22, 34), (22, 40), (23, 37), (23, 50),
   (24, 37), (24, 40), (24, 43), (24, 53), (25, 43), (25, 45), (25, 47), (25, 53),
   (25, 56), (26, 40), (26, 43), (26, 50), (26, 56), (27, 43), (27, 47), (27, 50),
   (27, 53), (27, 56), (28, 43), (28, 50), (28, 56), (29, 50), (29, 55), (29, 57),
   (30, 57), (31, 53), (31, 58), (32, 56), (32, 60), (32, 61), (33, 58), (33, 59),
   (33, 61), (34, 59), (34, 61), (35, 61), (37, 61), (37, 64), (38, 64), (39, 64)]

def VK : F2Poly :=
  [
   (3, 0), (3, 1), (9, 17), (9, 18), (9, 19), (12, 18), (13, 25), (14, 26),
   (14, 27), (17, 28), (19, 32), (20, 31), (25, 45), (25, 46), (25, 47), (26, 48),
   (29, 55), (29, 56), (29, 57), (30, 46), (33, 56), (33, 58), (36, 62), (37, 61),
   (38, 67), (41, 67)]

/-- Two polynomials agree when their sum normalizes to the empty list. -/
theorem samePoly_of_normalize_nil {p q : F2Poly} (h : normalize (p ++ q) = []) :
    samePoly p q := by
  intro i j
  have hc := coeff_normalize (p ++ q) i j
  rw [h, coeff_nil, coeff_append] at hc
  cases hp : coeff p i j <;> cases hq : coeff q i j <;> simp_all

theorem step_K_valid : isStep 35 68 UK VK :=
  samePoly_of_normalize_nil (by decide +kernel)

theorem weight_K_le : weight UK + weight VK ≤ 130 := by
  have h1 := weight_le_length UK
  have h2 := weight_le_length VK
  have h3 : UK.length = 104 := by decide
  have h4 : VK.length = 26 := by decide
  omega

/-! ## 6. General concatenation for arbitrary `t ≥ 1` -/

/-- Repeat a step `(dx, dy, U, V)` exactly `n` times. -/
def repeatStep (dx dy : Int) (U V : F2Poly) : Nat → F2Poly × F2Poly
  | 0 => ([], [])
  | n + 1 =>
    let (Ur, Vr) := repeatStep dx dy U V n
    (U ++ shift dx dy Ur, V ++ shift dx dy Vr)

theorem isStep_zero : isStep 0 0 [] [] := by
  intro i j
  rw [mul_nil_left, mul_nil_left, List.append_nil, coeff_nil,
      mul_cons_left, mul_cons_left, mul_nil_left,
      coeff_append, coeff_append, coeff_nil, xor_false',
      shift_zero polyC i j, xor_self']

theorem isStep_repeat {dx dy : Int} {U V : F2Poly} (h : isStep dx dy U V) (n : Nat) :
    let (Un, Vn) := repeatStep dx dy U V n
    isStep ((n : Int) * dx) ((n : Int) * dy) Un Vn := by
  induction n with
  | zero =>
    simpa [repeatStep] using isStep_zero
  | succ n ih =>
    simp only [repeatStep]
    have hcat := isStep_concat h ih
    have hdx : dx + (n : Int) * dx = ((n + 1 : Nat) : Int) * dx := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
    have hdy : dy + (n : Int) * dy = ((n + 1 : Nat) : Int) * dy := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
    rw [hdx, hdy] at hcat
    exact hcat

theorem weight_repeatStep_le (dx dy : Int) (U V : F2Poly) (n : Nat) :
    let (Un, Vn) := repeatStep dx dy U V n
    weight Un + weight Vn ≤ n * (weight U + weight V) := by
  induction n with
  | zero =>
    simp [repeatStep, weight, normalize]
  | succ n ih =>
    simp only [repeatStep]
    have hU := weight_append_le U (shift dx dy (repeatStep dx dy U V n).1)
    have hV := weight_append_le V (shift dx dy (repeatStep dx dy U V n).2)
    rw [weight_shift] at hU hV
    rw [Nat.succ_mul]
    omega

/-- Explicit family `(u_t, v_t)` constructed from `70 * t` copies of `S` and `4 * t` copies of `K`. -/
def familyNormalized (t : Nat) : F2Poly × F2Poly :=
  let (U₁, V₁) := repeatStep (-2) 7 US VS (70 * t)
  let (U₂, V₂) := repeatStep 35 68 UK VK (4 * t)
  (U₁ ++ shift ((70 * t : Nat) * (-2)) ((70 * t : Nat) * 7) U₂,
   V₁ ++ shift ((70 * t : Nat) * (-2)) ((70 * t : Nat) * 7) V₂)

def familyPair (t : Nat) : F2Poly × F2Poly :=
  let (Ut, Vt) := familyNormalized t
  (shift 1 3 Ut, shift (-3) 1 Vt)

theorem family_weight_le (t : Nat) :
    weight (familyPair t).1 + weight (familyPair t).2 ≤ 1080 * t := by
  simp only [familyPair, familyNormalized, weight_shift]
  have h1 := weight_repeatStep_le (-2) 7 US VS (70 * t)
  have h2 := weight_repeatStep_le 35 68 UK VK (4 * t)
  have hU1 := weight_append_le (repeatStep (-2) 7 US VS (70 * t)).1
    (shift ((70 * t : Nat) * (-2)) ((70 * t : Nat) * 7) (repeatStep 35 68 UK VK (4 * t)).1)
  have hV1 := weight_append_le (repeatStep (-2) 7 US VS (70 * t)).2
    (shift ((70 * t : Nat) * (-2)) ((70 * t : Nat) * 7) (repeatStep 35 68 UK VK (4 * t)).2)
  rw [weight_shift] at hU1 hV1
  have hS : weight US + weight VS = 8 := by rw [weight_US, weight_VS]
  have hK : weight UK + weight VK ≤ 130 := weight_K_le
  rw [hS] at h1
  have h2' : weight (repeatStep 35 68 UK VK (4 * t)).1 +
      weight (repeatStep 35 68 UK VK (4 * t)).2 ≤ 4 * t * 130 :=
    Nat.le_trans h2 (Nat.mul_le_mul_left (4 * t) hK)
  omega

theorem family_laurent_identity (t : Nat) :
    samePoly
      (mul (familyPair t).1 polyB ++ mul (familyPair t).2 polyA)
      (mul (oneAddYm (762 * t)) polyC) := by
  have h1 := isStep_repeat step_S_valid (70 * t)
  have h2 := isStep_repeat step_K_valid (4 * t)
  have hcat := isStep_concat h1 h2
  have hdx : ((70 * t : Nat) : Int) * (-2) + ((4 * t : Nat) : Int) * 35 = 0 := by omega
  have hdy : ((70 * t : Nat) : Int) * 7 + ((4 * t : Nat) : Int) * 68 = ((762 * t : Nat) : Int) := by
    omega
  rw [hdx, hdy] at hcat
  exact samePoly_trans (normalized_syndrome (familyNormalized t).1 (familyNormalized t).2) hcat

/-! ## 7. The 4-dimensional algebra `𝔽₄[ε]/(ε²)` and evaluation homomorphism -/

/-- Elements of `𝔽₄ = 𝔽₂[ω]/(ω² + ω + 1)` represented as `a + b * ω`. -/
structure F4 where
  a : Bool
  b : Bool
  deriving DecidableEq, Repr

namespace F4

def zero : F4 := ⟨false, false⟩
def one  : F4 := ⟨true, false⟩
def ω    : F4 := ⟨false, true⟩
def ω2   : F4 := ⟨true, true⟩

def add (x y : F4) : F4 := ⟨xor x.a y.a, xor x.b y.b⟩
def mul (x y : F4) : F4 :=
  ⟨xor (x.a && y.a) (x.b && y.b),
   xor (xor (x.a && y.b) (x.b && y.a)) (x.b && y.b)⟩

theorem add_zero (x : F4) : add x zero = x := by cases x; simp [add, zero]
theorem zero_add (x : F4) : add zero x = x := by cases x; simp [add, zero]
theorem add_comm (x y : F4) : add x y = add y x := by cases x; cases y; simp [add, xor_comm']
theorem add_assoc (x y z : F4) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp [add]
theorem add_self (x : F4) : add x x = zero := by cases x; simp [add, zero]
theorem mul_comm (x y : F4) : mul x y = mul y x := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl
theorem mul_assoc (x y z : F4) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases z with | mk a3 b3 =>
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl
theorem mul_one (x : F4) : mul x one = x := by
  cases x with | mk a b => cases a <;> cases b <;> rfl
theorem one_mul (x : F4) : mul one x = x := by
  cases x with | mk a b => cases a <;> cases b <;> rfl
theorem mul_zero (x : F4) : mul x zero = zero := by
  cases x with | mk a b => cases a <;> cases b <;> rfl
theorem zero_mul (x : F4) : mul zero x = zero := by
  cases x with | mk a b => cases a <;> cases b <;> rfl
theorem mul_add (x y z : F4) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases z with | mk a3 b3 =>
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl
theorem add_mul (x y z : F4) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

end F4

/-- The dual-number algebra `𝔽₄[ε]/(ε²)` represented as `lo + hi * ε`. -/
structure F4Eps where
  lo : F4
  hi : F4
  deriving DecidableEq, Repr

namespace F4Eps

def zero : F4Eps := ⟨F4.zero, F4.zero⟩
def one  : F4Eps := ⟨F4.one, F4.zero⟩
def add (x y : F4Eps) : F4Eps := ⟨F4.add x.lo y.lo, F4.add x.hi y.hi⟩
def mul (x y : F4Eps) : F4Eps :=
  ⟨F4.mul x.lo y.lo, F4.add (F4.mul x.lo y.hi) (F4.mul x.hi y.lo)⟩

theorem add_zero (x : F4Eps) : add x zero = x := by
  cases x; simp [add, zero, F4.add_zero]
theorem zero_add (x : F4Eps) : add zero x = x := by
  cases x; simp [add, zero, F4.zero_add]
theorem add_comm (x y : F4Eps) : add x y = add y x := by
  cases x; cases y; simp [add, F4.add_comm]
theorem add_assoc (x y z : F4Eps) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp [add, F4.add_assoc]
theorem add_self (x : F4Eps) : add x x = zero := by
  cases x; simp [add, zero, F4.add_self]
theorem mul_comm (x y : F4Eps) : mul x y = mul y x := by
  cases x; cases y; simp [mul, F4.mul_comm, F4.add_comm]
theorem mul_assoc (x y z : F4Eps) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk x0 x1 =>
  cases y with | mk y0 y1 =>
  cases z with | mk z0 z1 =>
  simp only [mul, F4.mul_assoc, F4.mul_add, F4.add_mul, F4.add_assoc]
theorem mul_one (x : F4Eps) : mul x one = x := by
  cases x with | mk lo hi =>
  simp only [mul, one, F4.mul_one, F4.mul_zero, F4.zero_add]
theorem one_mul (x : F4Eps) : mul one x = x := by
  cases x with | mk lo hi =>
  simp only [mul, one, F4.one_mul, F4.zero_mul, F4.add_zero]
theorem mul_zero (x : F4Eps) : mul x zero = zero := by
  cases x with | mk lo hi =>
  simp only [mul, zero, F4.mul_zero, F4.add_zero]
theorem mul_add (x y z : F4Eps) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk x0 x1 =>
  cases y with | mk y0 y1 =>
  cases z with | mk z0 z1 =>
  simp only [mul, add, F4.mul_add]
  congr 1
  simp only [F4.add_assoc]
  congr 1
  rw [← F4.add_assoc, F4.add_comm (F4.mul x0 z1) (F4.mul x1 y0), F4.add_assoc]
theorem add_mul (x y z : F4Eps) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

def powNat (x : F4Eps) : Nat → F4Eps
  | 0 => one
  | n + 1 => mul x (powNat x n)

theorem powNat_add (x : F4Eps) (a b : Nat) :
    powNat x (a + b) = mul (powNat x a) (powNat x b) := by
  induction a with
  | zero => simp [powNat, one_mul]
  | succ a ih =>
    simp only [Nat.succ_add, powNat, ih, mul_assoc]

theorem powNat_mul (x : F4Eps) (a b : Nat) :
    powNat x (a * b) = powNat (powNat x a) b := by
  induction b with
  | zero => simp [powNat]
  | succ b ih =>
    rw [Nat.mul_succ, powNat_add, ih, powNat, mul_comm]

/-- `x = ω * (1 + ε) = ω + ω*ε`. -/
def xVal : F4Eps := ⟨F4.ω, F4.ω⟩

/-- `y = ω² + ε`. -/
def yVal : F4Eps := ⟨F4.ω2, F4.one⟩

theorem xVal_pow6 : powNat xVal 6 = one := by rfl
theorem yVal_pow6 : powNat yVal 6 = one := by rfl

theorem powNat_mod6 {z : F4Eps} (h6 : powNat z 6 = one) (n : Nat) :
    powNat z (n % 6) = powNat z n := by
  have hdiv : 6 * (n / 6) + n % 6 = n := Nat.div_add_mod n 6
  have hone : ∀ k : Nat, powNat one k = one := by
    intro k; induction k with | zero => rfl | succ k ih => simp [powNat, one_mul, ih]
  rw [← hdiv, powNat_add, powNat_mul, h6, hone, one_mul]
  congr 1
  omega

/-- Integer power of an element of order dividing 6. -/
def zpow6 (z : F4Eps) (i : Int) : F4Eps :=
  powNat z (i % 6).toNat

theorem zpow6_add {z : F4Eps} (h6 : powNat z 6 = one) (i j : Int) :
    zpow6 z (i + j) = mul (zpow6 z i) (zpow6 z j) := by
  simp only [zpow6]
  rw [← powNat_add]
  have hmod : ((i + j) % 6).toNat = ((i % 6).toNat + (j % 6).toNat) % 6 := by omega
  rw [hmod, powNat_mod6 h6]

theorem zpow6_mod_of_dvd {z : F4Eps} {l : Nat} (hdvd : 6 ∣ l) (i : Int) :
    zpow6 z (i % (l : Int)) = zpow6 z i := by
  rcases hdvd with ⟨k, rfl⟩
  simp only [zpow6]
  have hmod : (i % ((6 * k : Nat) : Int)) % 6 = i % 6 := by
    rw [Int.natCast_mul]
    change (i % (6 * (k : Int))) % 6 = i % 6
    rw [Int.emod_emod_of_dvd i ⟨(k : Int), rfl⟩]
  rw [hmod]

/-- Ring homomorphism `eval : 𝔽₂[x^±1, y^±1] → 𝔽₄[ε]/(ε²)`. -/
def eval (p : F2Poly) : F4Eps :=
  p.foldr (fun (i, j) acc => add (mul (zpow6 xVal i) (zpow6 yVal j)) acc) zero

theorem eval_nil : eval [] = zero := rfl

theorem eval_cons (i j : Int) (p : F2Poly) :
    eval ((i, j) :: p) = add (mul (zpow6 xVal i) (zpow6 yVal j)) (eval p) := rfl

theorem eval_append (p q : F2Poly) : eval (p ++ q) = add (eval p) (eval q) := by
  induction p with
  | nil => simp [eval, zero_add]
  | cons hd tl ih =>
    cases hd; simp [eval_cons, ih, add_assoc]

theorem eval_shift (dx dy : Int) (p : F2Poly) :
    eval (shift dx dy p) = mul (mul (zpow6 xVal dx) (zpow6 yVal dy)) (eval p) := by
  induction p with
  | nil => simp only [shift, List.map_nil, eval_nil, mul_zero]
  | cons hd tl ih =>
    cases hd with | mk a b =>
    have hcons : shift dx dy ((a, b) :: tl) = (a + dx, b + dy) :: shift dx dy tl := rfl
    rw [hcons, eval_cons, eval_cons, mul_add, ih,
        zpow6_add xVal_pow6 a dx, zpow6_add yVal_pow6 b dy]
    congr 1
    have h4 : ∀ (u₁ u₂ v₁ v₂ : F4Eps),
        mul (mul u₁ u₂) (mul v₁ v₂) = mul (mul u₂ v₂) (mul u₁ v₁) := by
      intro u₁ u₂ v₁ v₂
      calc mul (mul u₁ u₂) (mul v₁ v₂)
          = mul u₁ (mul u₂ (mul v₁ v₂)) := mul_assoc _ _ _
        _ = mul u₁ (mul (mul v₁ v₂) u₂) := by rw [mul_comm u₂]
        _ = mul u₁ (mul v₁ (mul v₂ u₂)) := by rw [mul_assoc v₁]
        _ = mul u₁ (mul v₁ (mul u₂ v₂)) := by rw [mul_comm v₂ u₂]
        _ = mul (mul u₁ v₁) (mul u₂ v₂) := by rw [← mul_assoc u₁]
        _ = mul (mul u₂ v₂) (mul u₁ v₁) := mul_comm _ _
    exact h4 _ _ _ _

theorem eval_mul (p q : F2Poly) : eval (GrossDistance.mul p q) = mul (eval p) (eval q) := by
  induction p with
  | nil => rw [mul_nil_left, eval_nil, mul_comm, mul_zero]
  | cons hd tl ih =>
    cases hd with | mk a b =>
    rw [mul_cons_left, eval_append, eval_shift, eval_cons, add_mul, ih]

theorem eval_toggle (m : Int × Int) (p : F2Poly) :
    eval (toggle m p) = add (mul (zpow6 xVal m.1) (zpow6 yVal m.2)) (eval p) := by
  induction p with
  | nil => cases m; simp only [toggle, eval_cons, eval_nil, add_zero]
  | cons x xs ih =>
    cases x with | mk a b =>
    cases m with | mk c d =>
    simp only [toggle]
    split
    · rename_i heq; cases heq
      rw [eval_cons, ← add_assoc, add_self, zero_add]
    · rw [eval_cons, ih, eval_cons, ← add_assoc, ← add_assoc,
          add_comm (mul (zpow6 xVal a) (zpow6 yVal b)) (mul (zpow6 xVal c) (zpow6 yVal d))]

theorem eval_normalize (p : F2Poly) : eval (normalize p) = eval p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with | mk a b =>
    simp only [normalize, List.foldr_cons] at ih ⊢
    rw [eval_toggle, ih, eval_cons]

theorem eval_erase (x : Int × Int) {p : F2Poly} (hmem : x ∈ p) :
    eval p = add (mul (zpow6 xVal x.1) (zpow6 yVal x.2)) (eval (p.erase x)) := by
  induction p with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hyx : y = x
    · subst hyx
      rw [beq_self_eq_true]
      cases y; simp only [↓reduceIte, eval_cons]
    · have hmem' : x ∈ ys := by
        rcases List.mem_cons.mp hmem with heq | h'
        · exact absurd heq.symm hyx
        · exact h'
      have hbeq : (y == x) = false := beq_eq_false_iff_ne.mpr hyx
      cases y with | mk a b =>
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, eval_cons, ih hmem']
      rw [← add_assoc, ← add_assoc,
          add_comm (mul (zpow6 xVal a) (zpow6 yVal b)) (mul (zpow6 xVal x.1) (zpow6 yVal x.2))]

theorem eval_eq_of_nodup_iff {p q : F2Poly} (hp : p.Nodup) (hq : q.Nodup)
    (hiff : ∀ x, x ∈ p ↔ x ∈ q) : eval p = eval q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons y ys => exact absurd ((hiff y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hp
    have hx2 : x ∈ q := (hiff x).mp (by simp)
    have hrem : ∀ y, y ∈ xs ↔ y ∈ q.erase x := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun heq => hx (by rw [← heq]; exact hy)
        exact List.mem_erase_of_ne hne |>.mpr ((hiff y).mp (by simp [hy]))
      · intro hy
        have hne : y ≠ x := ne_of_mem_erase_of_nodup hq hy
        have hm : y ∈ q := List.mem_of_mem_erase hy
        have := (hiff y).mpr hm
        simp [hne] at this
        exact this
    cases x with | mk a b =>
    rw [eval_cons, eval_erase (a, b) hx2, ih hxs (hq.erase (a, b)) hrem]

theorem eval_congr {p q : F2Poly} (h : samePoly p q) : eval p = eval q := by
  rw [← eval_normalize p, ← eval_normalize q]
  exact eval_eq_of_nodup_iff (nodup_normalize p) (nodup_normalize q)
    fun ⟨i, j⟩ => by rw [mem_normalize_iff, mem_normalize_iff, h i j]

theorem eval_reduceX_of_dvd {l : Nat} (hdvd : 6 ∣ l) (p : F2Poly) :
    eval (reduceX l p) = eval p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with | mk a b =>
    rw [reduceX, List.map_cons, eval_cons, eval_cons, zpow6_mod_of_dvd hdvd a]
    exact congrArg (add _) ih

theorem eval_polyA : eval polyA = zero := by decide
theorem eval_polyB : eval polyB = zero := by decide
theorem eval_polyC : eval polyC = ⟨F4.zero, F4.ω⟩ := by decide
theorem eval_polyC_ne_zero : eval polyC ≠ zero := by
  rw [eval_polyC]
  intro h
  cases h

/-- No polynomials `p, q` in `K = (𝔽₂[x^±1]/(x^l - 1))[y^±1]` satisfy `C = p * B + q * A`
    whenever `6 ∣ l`. -/
theorem polyC_not_in_ideal {l : Nat} (hdvd : 6 ∣ l) (p q : F2Poly) :
    ¬ samePoly (reduceX l polyC)
               (reduceX l (GrossDistance.mul p polyB ++
                           GrossDistance.mul q polyA)) := by
  intro h
  have hev := eval_congr h
  rw [eval_reduceX_of_dvd hdvd, eval_reduceX_of_dvd hdvd, eval_append,
      eval_mul, eval_mul, eval_polyB, eval_polyA, mul_zero, mul_zero, add_zero] at hev
  exact eval_polyC_ne_zero hev

end F4Eps

/-! ## 8. The code on the torus and the main theorems -/

/-- `(u, v)` is a valid X-operator of the code on the `l × m` torus with zero Z-syndrome. -/
def isZeroSyndrome (l m : Nat) (u v : F2Poly) : Prop :=
  samePoly (reduceTorus l m (mul u polyB ++ mul v polyA)) []

/-- `(u, v)` is an X-stabilizer of the code on the `l × m` torus. -/
def isStabilizer (l m : Nat) (u v : F2Poly) : Prop :=
  ∃ s : F2Poly,
    samePoly (reduceTorus l m u) (reduceTorus l m (mul s polyA)) ∧
    samePoly (reduceTorus l m v) (reduceTorus l m (mul s polyB))

/-- Main algebraic obstruction: when `m = 762 * t` (`t ≥ 1`) and `6 ∣ l`,
    the constructed family operator is NOT a stabilizer on the `(l, m)` torus. -/
theorem family_not_stabilizer (t l : Nat) (ht : 1 ≤ t) (hdvd : 6 ∣ l) :
    ¬ isStabilizer l (762 * t) (familyPair t).1 (familyPair t).2 := by
  intro ⟨s, hu, hv⟩
  let m := 762 * t
  have hm : 0 < m := by omega
  let u := (familyPair t).1
  let v := (familyPair t).2
  let du := reduceX l (u ++ mul s polyA)
  let dv := reduceX l (v ++ mul s polyB)
  let p := quoY m du
  let q := quoY m dv
  have hduY : samePoly (reduceY m du) [] := by
    intro i j
    have : reduceY m du = reduceTorus l m (u ++ mul s polyA) :=
      (reduceTorus_eq_reduceY_reduceX l m _).symm
    rw [this, reduceTorus_append, coeff_append, hu i j, xor_self']
    rfl
  have hdvY : samePoly (reduceY m dv) [] := by
    intro i j
    have : reduceY m dv = reduceTorus l m (v ++ mul s polyB) :=
      (reduceTorus_eq_reduceY_reduceX l m _).symm
    rw [this, reduceTorus_append, coeff_append, hv i j, xor_self']
    rfl
  have hlift_u : samePoly du (mul (oneAddYm m) p) := by
    have hq := mul_oneAddYm_quoY m hm du
    intro i j
    rw [hq i j, coeff_append, hduY i j, coeff_nil, xor_false']
  have hlift_v : samePoly dv (mul (oneAddYm m) q) := by
    have hq := mul_oneAddYm_quoY m hm dv
    intro i j
    rw [hq i j, coeff_append, hdvY i j, coeff_nil, xor_false']
  have hprod : samePoly
      (mul (oneAddYm m) (reduceX l (polyC ++ mul p polyB ++ mul q polyA))) [] := by
    have hid := samePoly_reduceX_congr l (family_laurent_identity t)
    have hs_cancel : samePoly
        (reduceX l (mul (u ++ mul s polyA) polyB ++ mul (v ++ mul s polyB) polyA))
        (reduceX l (mul u polyB ++ mul v polyA)) := by
      apply samePoly_reduceX_congr l
      intro i j
      rw [mul_append_left, mul_append_left, coeff_append, coeff_append, coeff_append,
          coeff_append, mul_assoc s polyA polyB i j, mul_assoc s polyB polyA i j,
          samePoly_mul_congr_right s (mul_comm polyB polyA) i j]
      have hx : ∀ (a b c : Bool), xor (xor a b) (xor c b) = xor a c := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      exact hx _ _ _
    have h1 : samePoly
        (reduceX l (mul (oneAddYm m) (mul p polyB ++ mul q polyA)))
        (reduceX l (mul du polyB ++ mul dv polyA)) := by
      apply samePoly_reduceX_congr l
      intro i j
      rw [mul_append_right (oneAddYm m) (mul p polyB) (mul q polyA) i j,
          coeff_append, coeff_append]
      rw [samePoly_symm (mul_assoc (oneAddYm m) p polyB) i j,
          samePoly_mul_congr_left (samePoly_symm hlift_u) polyB i j,
          samePoly_symm (mul_assoc (oneAddYm m) q polyA) i j,
          samePoly_mul_congr_left (samePoly_symm hlift_v) polyA i j]
    have h2 : samePoly
        (reduceX l (mul du polyB ++ mul dv polyA))
        (reduceX l (mul (u ++ mul s polyA) polyB ++ mul (v ++ mul s polyB) polyA)) := by
      intro i j
      rw [reduceX_append, reduceX_append, coeff_append, coeff_append]
      rw [reduceX_mul_left l (u ++ mul s polyA) polyB i j,
          reduceX_mul_left l (v ++ mul s polyB) polyA i j]
    have hcomb : samePoly
        (reduceX l (mul (oneAddYm m) (mul p polyB ++ mul q polyA)))
        (reduceX l (mul (oneAddYm m) polyC)) :=
      samePoly_trans h1 (samePoly_trans h2 (samePoly_trans hs_cancel hid))
    have hcomm_one : ∀ r : F2Poly,
        samePoly (mul (oneAddYm m) (reduceX l r)) (reduceX l (mul (oneAddYm m) r)) := by
      intro r i j
      have hsh : ∀ k : Int,
          samePoly (shift 0 k (reduceX l r)) (reduceX l (shift 0 k r)) := by
        intro k a b
        induction r with
        | nil => rfl
        | cons hd tl ih =>
          cases hd with | mk x y =>
          change xor (decide (x % (l : Int) + 0 = a ∧ y + k = b)) (coeff (shift 0 k (reduceX l tl)) a b) =
                 xor (decide ((x + 0) % (l : Int) = a ∧ y + k = b)) (coeff (reduceX l (shift 0 k tl)) a b)
          rw [Int.add_zero, Int.add_zero, ih]
      rw [oneAddYm, mul_cons_left, mul_cons_left, mul_nil_left,
          mul_cons_left, mul_cons_left, mul_nil_left,
          coeff_append, coeff_append, coeff_nil, xor_false',
          reduceX_append, reduceX_append, coeff_append, coeff_append]
      rw [hsh 0 i j, hsh m i j]
      have hnil : coeff (reduceX l []) i j = false := rfl
      rw [hnil, xor_false']
    intro i j
    rw [hcomm_one (polyC ++ mul p polyB ++ mul q polyA) i j]
    have hdist : samePoly
        (mul (oneAddYm m) (polyC ++ mul p polyB ++ mul q polyA))
        (mul (oneAddYm m) polyC ++ mul (oneAddYm m) (mul p polyB ++ mul q polyA)) := by
      intro a b
      rw [mul_append_right (oneAddYm m) (polyC ++ mul p polyB) (mul q polyA) a b,
          coeff_append,
          mul_append_right (oneAddYm m) polyC (mul p polyB) a b,
          coeff_append, coeff_append,
          mul_append_right (oneAddYm m) (mul p polyB) (mul q polyA) a b,
          coeff_append, xor_assoc']
    rw [samePoly_reduceX_congr l hdist i j, reduceX_append, coeff_append,
        hcomb i j, xor_self']
    rfl
  have hzero := cancel_oneAddYm_F2Poly m hm _ hprod
  apply F4Eps.polyC_not_in_ideal hdvd p q
  intro i j
  have hz := hzero i j
  rw [reduceX_append, reduceX_append, coeff_append, coeff_append, coeff_nil] at hz
  rw [reduceX_append, coeff_append]
  cases hc : coeff (reduceX l polyC) i j <;>
    cases hp : coeff (reduceX l (mul p polyB)) i j <;>
    cases hq : coeff (reduceX l (mul q polyA)) i j <;>
    simp_all

/-- For every `t ≥ 1` and every positive `l` divisible by 6, the `l × 762t` torus has an
    X operator that commutes with every Z check, is not a product of X checks, and has
    weight at most `1080t`. -/
theorem distance_le (t l : Nat) (ht : 1 ≤ t) (_hl : 6 ≤ l) (hdvd : 6 ∣ l) :
    ∃ u v : F2Poly,
      isZeroSyndrome l (762 * t) u v ∧
      weight u + weight v ≤ 1080 * t ∧
      ¬ isStabilizer l (762 * t) u v := by
  let u := reduceTorus l (762 * t) (familyPair t).1
  let v := reduceTorus l (762 * t) (familyPair t).2
  refine ⟨u, v, ?_, ?_, ?_⟩
  · have hmul_red : ∀ (a b : F2Poly),
        samePoly (reduceTorus l (762 * t) (mul (reduceTorus l (762 * t) a) b))
                 (reduceTorus l (762 * t) (mul a b)) := by
      intro a b
      rw [reduceTorus_eq_reduceY_reduceX]
      have hcomm : ∀ (r : F2Poly),
          samePoly (reduceTorus l (762 * t) (mul (reduceY (762 * t) r) b))
                   (reduceTorus l (762 * t) (mul r b)) := by
        intro r
        induction r with
        | nil => intro i j; rfl
        | cons hd tl ih =>
          cases hd with | mk x y =>
          intro i j
          change coeff (reduceTorus l (762 * t) (shift x (y % (762 * t : Nat)) b ++ mul (reduceY (762 * t) tl) b)) i j =
                 coeff (reduceTorus l (762 * t) (shift x y b ++ mul tl b)) i j
          rw [reduceTorus_append, reduceTorus_append, coeff_append, coeff_append, ih i j]
          have hsh : ∀ (q : F2Poly),
              coeff (reduceTorus l (762 * t) (shift x (y % (762 * t : Nat)) q)) i j =
                coeff (reduceTorus l (762 * t) (shift x y q)) i j := by
            intro q
            induction q with
            | nil => rfl
            | cons qhd qtl qih =>
              cases qhd with | mk cx cy =>
              change xor (decide ((cx + x) % (l : Int) = i ∧ (cy + y % ((762 * t : Nat) : Int)) % ((762 * t : Nat) : Int) = j))
                         (coeff (reduceTorus l (762 * t) (shift x (y % (762 * t : Nat)) qtl)) i j) =
                     xor (decide ((cx + x) % (l : Int) = i ∧ (cy + y) % ((762 * t : Nat) : Int) = j))
                         (coeff (reduceTorus l (762 * t) (shift x y qtl)) i j)
              have hmod : (cy + y % ((762 * t : Nat) : Int)) % ((762 * t : Nat) : Int) =
                  (cy + y) % ((762 * t : Nat) : Int) := by
                rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
              rw [hmod, qih]
          rw [hsh b]
      have h1 := hcomm (reduceX l a)
      have h2 := samePoly_reduceTorus_of_reduceX_eq (m := 762 * t) (reduceX_mul_left l a b)
      rw [← reduceTorus_eq_reduceY_reduceX]
      rw [reduceTorus_eq_reduceY_reduceX l (762 * t) a]
      exact samePoly_trans h1 h2
    intro i j
    rw [reduceTorus_append, coeff_append, hmul_red (familyPair t).1 polyB i j,
        hmul_red (familyPair t).2 polyA i j, ← coeff_append, ← reduceTorus_append]
    rw [samePoly_reduceTorus_of_reduceX_eq (samePoly_reduceX_congr l (family_laurent_identity t)) i j]
    simp only [oneAddYm, polyC, mul_cons_left, mul_nil_left, shift, List.map_cons, List.map_nil,
               reduceTorus, List.append_nil, List.map_append, Int.add_zero, Int.zero_add,
               coeff_append, coeff_cons, coeff_nil, xor_false']
    have h0 : ((762 * t : Nat) : Int) % ((762 * t : Nat) : Int) = 0 % ((762 * t : Nat) : Int) := by
      simp [Int.emod_self]
    have h1 : ((1 : Int) + ((762 * t : Nat) : Int)) % ((762 * t : Nat) : Int) =
        (1 : Int) % ((762 * t : Nat) : Int) := by
      rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
    rw [h0, h1, xor_self']
  · have h1 : weight u ≤ weight (familyPair t).1 := weight_reduceTorus_le l (762 * t) (familyPair t).1
    have h2 : weight v ≤ weight (familyPair t).2 := weight_reduceTorus_le l (762 * t) (familyPair t).2
    have hf := family_weight_le t
    omega
  · intro ⟨s, hu, hv⟩
    apply family_not_stabilizer t l ht hdvd
    refine ⟨s, ?_, ?_⟩
    · have heq : reduceTorus l (762 * t) (familyPair t).1 = reduceTorus l (762 * t) u := by
        simp only [u, reduceTorus, List.map_map, Function.comp_def, Int.emod_emod]
      rw [heq]; exact hu
    · have heq : reduceTorus l (762 * t) (familyPair t).2 = reduceTorus l (762 * t) v := by
        simp only [v, reduceTorus, List.map_map, Function.comp_def, Int.emod_emod]
      rw [heq]; exact hv

/-- With `r = 127t` and `b = 1`, that weight is below the conjectured distance
    `6(2r + b - 1) = 1524t`. -/
theorem conjecture_false (t : Nat) (ht : 1 ≤ t) :
    let r := 127 * t
    let b := 1
    let l := 6 * (r + b)
    let m := 6 * r
    Nat.gcd (r + b) r = 1 ∧
    6 ∣ l ∧
    ∃ u v : F2Poly,
      isZeroSyndrome l m u v ∧
      ¬ isStabilizer l m u v ∧
      weight u + weight v ≤ 1080 * t ∧
      weight u + weight v < 6 * (2 * r + b - 1) := by
  intro r b l m
  have hgcd : Nat.gcd (r + b) r = 1 := by
    change Nat.gcd (r + 1) r = 1
    rw [Nat.gcd_comm, Nat.gcd_self_add_right]
    simp
  have hdvd : 6 ∣ l := ⟨r + b, rfl⟩
  have hl : 6 ≤ l := by omega
  have hm : m = 762 * t := by omega
  have hbound : 6 * (2 * r + b - 1) = 1524 * t := by omega
  refine ⟨hgcd, hdvd, ?_⟩
  rcases distance_le t l ht hl hdvd with ⟨u, v, hsyn, hwt, hns⟩
  rw [← hm] at hsyn hns
  exact ⟨u, v, hsyn, hns, hwt, by omega⟩

end GrossDistance

#print axioms GrossDistance.distance_le
#print axioms GrossDistance.conjecture_false
#print axioms GrossDistance.family_laurent_identity
#print axioms GrossDistance.family_not_stabilizer
#print axioms GrossDistance.ring_laurent_mul_one_add_ym_zero
