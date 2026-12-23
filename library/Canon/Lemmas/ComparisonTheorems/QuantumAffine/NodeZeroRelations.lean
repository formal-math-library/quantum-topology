import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Halves
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.NodeZero

/-!
# The relations of the node zero in a quantum affine algebra

In the quantum affine algebra the elements `e₀` and `f₀` of a path to the highest root satisfy the
Drinfeld–Jimbo relations with the generators of the other nodes, whatever the central element is.

## Main statements

* `ComparisonTheorems.QuantumAffine.x_neg_mul_eZero`, `x_pos_mul_fZero`: the commutators.
* `ComparisonTheorems.QuantumAffine.qSerre_x_eZero`, `qSerre_eZero_x` and their `f` versions.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace ComparisonTheorems.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [DecidableEq I] in
/-- The monomials of opposite weights are inverse. -/
theorem kWeight_neg (μ : I → ℤ) : kWeight C q (-μ) = (kWeight C q μ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← kWeight_add, neg_add_cancel, kWeight_zero])

omit [Fintype I] [DecidableEq I] in
/-- The currents of degree zero of the two halves. -/
theorem halfX_zero (u s : ℤˣ) (i : I) : halfX C q u s i 0 = x C q (s * u) i 0 := by simp [halfX]

/-- The lowest vectors of the two halves. -/
theorem lowest_half (u : ℤˣ) (l : List I) (j : I) :
    HalfLoop.lowest (fun μ => kWeight C q ((u : ℤ) • μ)) (halfX C q u) l j =
      l.foldr (wOperator C q (-u)) (x C q (-u) j u) := by
  induction l with
  | nil => simp [HalfLoop.lowest, halfX]
  | cons i l ih =>
    have hk : ((kWeight C q ((u : ℤ) • Pi.single i 1))⁻¹ : (QuantumAffine C q)ˣ) =
        k C q (-u) i := by
      rw [k_eq_kWeight, Units.val_neg, neg_smul, kWeight_neg]
    rw [List.foldr_cons, ← ih, wOperator, neg_neg, k_eq_kWeight u, ← hk]
    simp only [HalfLoop.lowest, List.foldr_cons]
    rw [_root_.QuantumAffine.adLower_apply]
    simp [halfX, mul_assoc]

/-- The element `e₀` from the half of degrees `r ≥ 0`. -/
theorem eZero_eq (l : List I) (j : I) :
    eZero C q l j =
      HalfLoop.eZero (fun μ => kWeight C q (((1 : ℤˣ) : ℤ) • μ)) (halfX C q 1) l j := by
  rw [eZero, HalfLoop.eZero, kTheta_neg_one, lowest_half, kWeight_neg, Units.val_one, one_smul]

/-- The element `f₀` from the half of degrees `r ≤ 0`. -/
theorem fZero_eq (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (hind : C.IsIndecomposable) {l : List I} {j : I} (hpath : IsHighestRootPath C l j) :
    fZero C q l j = ((q ^ C.rootNorm C.highestRoot : ℂˣ) : ℂ) •
      HalfLoop.eZero (fun μ => kWeight C q (((-1 : ℤˣ) : ℤ) • μ)) (halfX C q (-1)) l j := by
  have H := halfLoop (C := C) hq (-1)
  have h := H.K_mul_of_mem (H.lowest_mem hC hq hind hpath).2.1 (-pathSum l j)
  rw [lowest_half, neg_neg, Units.val_neg, Units.val_one, hpath.2, C.toWeight_neg, C.form_neg_left,
    C.form_neg_right, neg_neg, neg_smul, one_smul, neg_neg] at h
  rw [fZero, HalfLoop.eZero, kTheta_one, lowest_half, neg_neg, Units.val_neg, Units.val_one,
    neg_smul, one_smul, kWeight_neg, inv_inv, hpath.2]
  exact h

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q) {l : List I}
  {j : I} (hpath : IsHighestRootPath C l j)
include hC hind hq hpath

/-- `x⁻_{i,0}` and `e₀` commute. -/
theorem x_neg_mul_eZero (i : I) :
    x C q (-1) i 0 * eZero C q l j = eZero C q l j * x C q (-1) i 0 := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have h := (halfLoop hqi 1).x_neg_mul_eZero hC hqi hind hpath i
  rw [← eZero_eq, halfX_zero, mul_one] at h
  exact h.eq

/-- `x⁺_{i,0}` and `f₀` commute. -/
theorem x_pos_mul_fZero (i : I) :
    x C q 1 i 0 * fZero C q l j = fZero C q l j * x C q 1 i 0 := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have h := (halfLoop hqi (-1)).x_neg_mul_eZero hC hqi hind hpath i
  rw [halfX_zero, neg_mul_neg, one_mul] at h
  rw [fZero_eq hC hqi hind hpath, mul_smul_comm, smul_mul_assoc, h.eq]

/-- The Serre relation of `x⁺_{i,0}` and `e₀`. -/
theorem qSerre_x_eZero (i : I) {n : ℕ} (hn : C.toWeight C.highestRoot i = n) :
    qSerre ℂ (qPow C q i) (n + 1) (x C q 1 i 0) (eZero C q l j) = 0 := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have h := (halfLoop hqi 1).qSerre_x_eZero hC hqi hind hpath i hn
  rwa [← eZero_eq, halfX_zero, mul_one] at h

/-- The Serre relation of `x⁻_{i,0}` and `f₀`. -/
theorem qSerre_x_fZero (i : I) {n : ℕ} (hn : C.toWeight C.highestRoot i = n) :
    qSerre ℂ (qPow C q i) (n + 1) (x C q (-1) i 0) (fZero C q l j) = 0 := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have h := (halfLoop hqi (-1)).qSerre_x_eZero hC hqi hind hpath i hn
  rw [halfX_zero, one_mul] at h
  rw [fZero_eq hC hqi hind hpath, ← one_smul ℂ (x C q (-1) i 0), qSerre_smul_smul_eq, h, smul_zero]

omit hpath hind [DecidableEq I] in
/-- The currents of degree one and their squares do not vanish. -/
theorem halfX_ne_zero (u : ℤˣ) : (∀ i, halfX C q u 1 i 1 ≠ 0) ∧
    ∀ i, halfX C q u (-1) i 1 * halfX C q u (-1) i 1 ≠ 0 := by
  have hne : ∀ (s : ℤˣ) i r n, x C q s i r ^ n ≠ 0 := fun s i r n h => by
    have h' := congrArg (toLoop C q) h
    rw [map_pow, map_zero] at h'
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact toLoop_x_pos_pow_ne_zero hC hq i r n h'
    · exact toLoop_x_neg_pow_ne_zero hC hq i r n h'
  refine ⟨fun i h => hne (1 * u) i u 1 ?_, fun i h => hne (-1 * u) i u 2 ?_⟩
  · rw [halfX, Units.mul_right_eq_zero] at h
    simpa using h
  · simpa [halfX, pow_two] using h

/-- **The Serre relation of `e₀` and `x⁺_{i,0}`**: `(θ,θ) = 2 d₀` and `(θ,α_i) = m d₀`. -/
theorem qSerre_eZero_x (i : I) {d₀ m : ℕ} (hd : C.rootNorm C.highestRoot = 2 * d₀)
    (hm : (C.d i : ℤ) * C.toWeight C.highestRoot i = m * d₀) :
    qSerre ℂ (q ^ d₀) (m + 1) (eZero C q l j) (x C q 1 i 0) = 0 := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  obtain ⟨h1, h2⟩ := halfX_ne_zero (C := C) hC hq 1
  have h := (halfLoop hqi 1).qSerre_eZero_x hC hind hpath hq h1 h2 i hd hm
  rwa [← eZero_eq, halfX_zero, mul_one] at h

/-- **The Serre relation of `f₀` and `x⁻_{i,0}`.** -/
theorem qSerre_fZero_x (i : I) {d₀ m : ℕ} (hd : C.rootNorm C.highestRoot = 2 * d₀)
    (hm : (C.d i : ℤ) * C.toWeight C.highestRoot i = m * d₀) :
    qSerre ℂ (q ^ d₀) (m + 1) (fZero C q l j) (x C q (-1) i 0) = 0 := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  obtain ⟨h1, h2⟩ := halfX_ne_zero (C := C) hC hq (-1)
  have h := (halfLoop hqi (-1)).qSerre_eZero_x hC hind hpath hq h1 h2 i hd hm
  rw [halfX_zero, one_mul] at h
  rw [fZero_eq hC hqi hind hpath, ← one_smul ℂ (x C q (-1) i 0), qSerre_smul_smul_eq, h, smul_zero]

end ComparisonTheorems.QuantumAffine
