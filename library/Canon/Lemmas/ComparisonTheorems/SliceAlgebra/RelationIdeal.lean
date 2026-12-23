/-
Monomials in the ideal of relations of the algebra of a slice.
-/
import Canon.BorderedKnot.SliceAlgebra.PureBasis
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.Factorisations

/-!
# Monomials in the ideal of relations

The ideal `J` of `B_0(m, k)` contains every monomial between two states that are far, and every
monomial between close states that a generating interval divides: such a monomial factors through
two shifts of one element in the same direction, or through a variable `U_j` at a state that holds
neither of the intervals beside `j`.

## Main results

* `ComparisonTheorems.SliceAlgebra.phi_mul_phi`: the product of two monomials.
* `ComparisonTheorems.SliceAlgebra.phi_monomial_mem`: monomials whose weight vanishes lie in `J`.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot BorderedKnot.SliceState MvPolynomial

variable {m k : ℕ}

/-- Twice the exponents of `g^{x,y,z}` in terms of the counts. -/
theorem two_mul_productExponent (x y z : IdemState m k) (i : Finset.Icc 1 m) :
    2 * (productExponent x y z i : ℤ) = |countFrom x.1 i - countFrom y.1 i| +
      |countFrom y.1 i - countFrom z.1 i| - |countFrom x.1 i - countFrom z.1 i| := by
  have h : (2 * (productExponent x y z i : ℤ) : ℚ) = ((|countFrom x.1 i - countFrom y.1 i| +
      |countFrom y.1 i - countFrom z.1 i| - |countFrom x.1 i - countFrom z.1 i| : ℤ) : ℚ) := by
    simp only [countFrom_eq_weight]
    push_cast
    rw [productExponent_apply]
    unfold relativeWeight
    ring
  exact_mod_cast h

/-- The parts of an element of `B_0(m, k)` at one pair of states. -/
theorem phi_apply (x y x' y' : IdemState m k) (p : VarRing m) :
    phi x y p x' y' = if x' = x ∧ y' = y then p else 0 := rfl

/-- An element at `(x, y)` times an element whose row at `y` has one entry. -/
theorem phi_mul_of_row {y z : IdemState m k} {b : PairSum m k} {q : VarRing m}
    (h : ∀ w, b y w = if w = z then q else 0) (x : IdemState m k) (p : VarRing m) :
    phi x y p * b = phi x z (p * q * monomial (productExponent x y z) 1) := by
  refine PairSum.ext fun a c => ?_
  rw [PairSum.mul_apply, Finset.sum_eq_single y]
  · by_cases ha : a = x <;> by_cases hc : c = z <;> simp [phi_apply, ha, hc, h]
  · intro b _ hb
    simp [phi_apply, hb]
  · simp

/-- The product of two elements at consecutive pairs of states. -/
theorem phi_mul_phi (x y z : IdemState m k) (p q : VarRing m) :
    phi x y p * phi y z q = phi x z (p * q * monomial (productExponent x y z) 1) :=
  phi_mul_of_row (fun w => by simp [phi_apply]) x p

/-- The parts of the right shift. -/
theorem rightShift_apply (j : Finset.Icc 1 m) (x y : IdemState m k) :
    (rightShift j : PairSum m k) x y =
      if (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧ y.1 = insert (j : ℕ) (x.1.erase (j - 1)) then 1
      else 0 := by
  rw [rightShift, PairSum.sum_apply, Finset.sum_eq_single x]
  · rw [PairSum.sum_apply, Finset.sum_eq_single y]
    · split_ifs <;> simp [phi_apply, PairSum.zero_apply]
    · intro z _ hz
      split_ifs <;> simp [phi_apply, PairSum.zero_apply, hz.symm]
    · simp
  · intro z _ hz
    rw [PairSum.sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs <;> simp [phi_apply, PairSum.zero_apply, hz.symm]
  · simp

/-- The parts of the left shift. -/
theorem leftShift_apply (j : Finset.Icc 1 m) (x y : IdemState m k) :
    (leftShift j : PairSum m k) y x =
      if (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧ y.1 = insert (j : ℕ) (x.1.erase (j - 1)) then 1
      else 0 := by
  rw [leftShift, PairSum.sum_apply, Finset.sum_eq_single x]
  · rw [PairSum.sum_apply, Finset.sum_eq_single y]
    · split_ifs <;> simp [phi_apply, PairSum.zero_apply]
    · intro z _ hz
      split_ifs <;> simp [phi_apply, PairSum.zero_apply, hz.symm]
    · simp
  · intro z _ hz
    rw [PairSum.sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs <;> simp [phi_apply, PairSum.zero_apply, hz.symm]
  · simp

/-- The parts of the variable. -/
theorem varU_apply (j : Finset.Icc 1 m) (x y : IdemState m k) :
    (varU j : PairSum m k) x y = if x = y then X j else 0 := by
  rw [varU_eq_algebraMap, Algebra.algebraMap_eq_smul_one, PairSum.smul_apply, PairSum.one_apply]
  split_ifs <;> simp

/-- An element followed by a right shift. -/
theorem phi_mul_rightShift (x : IdemState m k) {u v : IdemState m k} {j : Finset.Icc 1 m}
    (h : (j : ℕ) - 1 ∈ u.1 ∧ (j : ℕ) ∉ u.1 ∧ v.1 = insert (j : ℕ) (u.1.erase (j - 1)))
    (p : VarRing m) :
    phi x u p * rightShift j = phi x v (p * monomial (productExponent x u v) 1) := by
  rw [phi_mul_of_row (z := v) (q := 1) (fun w => ?_), mul_one]
  rw [rightShift_apply]
  refine if_congr ⟨fun h' => Subtype.ext (h'.2.2.trans h.2.2.symm), ?_⟩ rfl rfl
  rintro rfl
  exact h

/-- An element followed by a left shift. -/
theorem phi_mul_leftShift (x : IdemState m k) {u v : IdemState m k} {j : Finset.Icc 1 m}
    (h : (j : ℕ) - 1 ∈ v.1 ∧ (j : ℕ) ∉ v.1 ∧ u.1 = insert (j : ℕ) (v.1.erase (j - 1)))
    (p : VarRing m) :
    phi x u p * leftShift j = phi x v (p * monomial (productExponent x u v) 1) := by
  rw [phi_mul_of_row (z := v) (q := 1) (fun w => ?_), mul_one]
  rw [leftShift_apply]
  refine if_congr ⟨fun h' => Subtype.ext ?_, ?_⟩ rfl rfl
  · rw [← move_move h'.1 h'.2.1, ← h'.2.2, h.2.2, move_move h.1 h.2.1]
  · rintro rfl
    exact h

/-- The variable at a state. -/
theorem phi_mul_varU (x : IdemState m k) (j : Finset.Icc 1 m) :
    phi x x 1 * varU j = phi x x (X j) := by
  rw [phi_mul_of_row (z := x) (q := X j) fun w => by rw [varU_apply]; simp [eq_comm],
    productExponent_left, one_mul]
  simp

/-- No variable appears along a way on which the minimal relative weights add up. -/
theorem monomial_productExponent_eq_one {x u v w y : IdemState m k}
    (h : ∀ t, |countFrom x.1 t - countFrom u.1 t| + |countFrom u.1 t - countFrom v.1 t| +
      |countFrom v.1 t - countFrom w.1 t| + |countFrom w.1 t - countFrom y.1 t| =
        |countFrom x.1 t - countFrom y.1 t|) :
    (monomial (productExponent x u v) 1 * monomial (productExponent x v w) 1 *
      monomial (productExponent x w y) 1 : VarRing m) = 1 := by
  rw [monomial_mul, monomial_mul, one_mul, one_mul]
  refine congrArg (fun e => monomial e (1 : ZMod 2)) (Finsupp.ext fun t => ?_)
  have e1 := two_mul_productExponent x u v t
  have e2 := two_mul_productExponent x v w t
  have e3 := two_mul_productExponent x w y t
  have := h t
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  omega

/-- The ideal of relations contains everything between two far states. -/
theorem phi_mem_of_not_close {x y : IdemState m k} (h : ¬ Close x.1 y.1) (p : VarRing m) :
    phi x y p ∈ relationIdeal m k := by
  obtain ⟨a, u, v, w, ha, ham, hwv, hvu, hsum⟩ := exists_double_shift x y h
  let i : Finset.Icc 1 m := ⟨a, Finset.mem_Icc.2 ⟨ha, by omega⟩⟩
  let j : Finset.Icc 1 m := ⟨a + 1, Finset.mem_Icc.2 ⟨by omega, ham⟩⟩
  have e1 : ∀ t, |countFrom v.1 t - countFrom w.1 t| = if t = a then 1 else 0 := fun t => by
    rw [hwv.2.2, countFrom_move hwv.1 hwv.2.1, abs_eq_max_neg]
    split_ifs <;> omega
  have e2 : ∀ t, |countFrom u.1 t - countFrom v.1 t| = if t = a + 1 then 1 else 0 := fun t => by
    rw [hvu.2.2, countFrom_move hvu.1 hvu.2.1, abs_eq_max_neg]
    split_ifs <;> omega
  rcases hsum with hsum | hsum
  · have : phi x y p = phi x u 1 * (leftShift j * leftShift i) * phi w y p := by
      rw [← mul_assoc, phi_mul_leftShift x (v := v) (by exact hvu),
        phi_mul_leftShift x (v := w) (by exact hwv), phi_mul_phi]
      have := monomial_productExponent_eq_one (x := x) (u := u) (v := v) (w := w) (y := y)
        fun t => by
          rw [← hsum, e1, e2]
          split_ifs <;> omega
      congr 1
      linear_combination (-p) * this
    rw [this]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
      (TwoSidedIdeal.subset_span (Or.inl ⟨i, j, rfl, Or.inl rfl⟩)))
  · have : phi x y p = phi x w 1 * (rightShift i * rightShift j) * phi u y p := by
      rw [← mul_assoc, phi_mul_rightShift x (v := v) (by exact hwv),
        phi_mul_rightShift x (v := u) (by exact hvu), phi_mul_phi]
      have := monomial_productExponent_eq_one (x := x) (u := w) (v := v) (w := u) (y := y)
        fun t => by
          rw [← hsum, abs_sub_comm (countFrom w.1 t) (countFrom v.1 t),
            abs_sub_comm (countFrom v.1 t) (countFrom u.1 t), e1, e2]
          split_ifs <;> omega
      congr 1
      linear_combination (-p) * this
    rw [this]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
      (TwoSidedIdeal.subset_span (Or.inl ⟨i, j, rfl, Or.inr rfl⟩)))

/-- The ideal of relations contains every monomial whose doubled weight vanishes. -/
theorem phi_monomial_mem {x y : IdemState m k} {e : Finset.Icc 1 m →₀ ℕ}
    (h : Vanishes m x.1 y.1 (doubledWeight x y e)) :
    phi x y (monomial e 1) ∈ relationIdeal m k := by
  rcases vanishes_iff_generating.1 h with h | ⟨i, j, hij, hjm, hi, hj, hin, hrun⟩
  · exact phi_mem_of_not_close h _
  obtain ⟨w, hw, hw', hsum⟩ := exists_state_missing x y hij hjm hi hj hin fun t h1 h2 =>
    (hrun t h1 h2).1
  let n : Finset.Icc 1 m := ⟨j, Finset.mem_Icc.2 ⟨by omega, hjm⟩⟩
  let f : Finset.Icc 1 m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t =>
    e t - if i < (t : ℕ) ∧ (t : ℕ) ≤ j then 1 else 0
  have : phi x y (monomial e 1) = phi x w 1 * (phi w w 1 * varU n) * phi w y (monomial f 1) := by
    have hX : (X n : VarRing m) = monomial (Finsupp.single n 1) 1 := rfl
    rw [phi_mul_varU, phi_mul_phi, phi_mul_phi, one_mul, productExponent_right, hX, monomial_mul,
      monomial_mul, monomial_mul, one_mul, one_mul, one_mul, add_zero]
    refine congrArg (fun g => phi x y (monomial g 1)) (Finsupp.ext fun t => ?_)
    have h1 := hsum t
    have h2 := two_mul_productExponent x w y t
    have h3 : i < (t : ℕ) ∧ (t : ℕ) ≤ j → 1 ≤ e t := fun h => by
      have := hrun t h.1 h.2
      simp only [countFrom_eq_weight] at this
      rw [doubledWeight, dif_pos t.2, Subtype.coe_eta] at this
      omega
    have h4 : f t = e t - if i < (t : ℕ) ∧ (t : ℕ) ≤ j then 1 else 0 := rfl
    have h6 : Finsupp.single n 1 t = if (t : ℕ) = j then 1 else 0 := by
      rw [Finsupp.single_apply]
      exact if_congr ⟨fun h => h ▸ rfl, fun h => Subtype.ext h.symm⟩ rfl rfl
    rw [Finsupp.add_apply, Finsupp.add_apply, h4, h6]
    split_ifs at h1 ⊢ <;> omega
  rw [this]
  exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
    (TwoSidedIdeal.subset_span (Or.inr ⟨w, n, hw, hw', rfl⟩)))

end ComparisonTheorems.SliceAlgebra
