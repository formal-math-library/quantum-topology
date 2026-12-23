/-
The degrees of the Segal-Sugawara elements and their image in the centre of U(g).
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.DegreeZero
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.KillingCasimir
import Canon.Lemmas.ComplementaryLemmas.Sugawara.Center

/-!
# The degrees of the Segal–Sugawara elements

At the critical level the Segal–Sugawara element of the vector field `t ^ j ∂ₜ` has degree `1 - j`
in the centre of the category of smooth modules.  The one of degree zero goes to the Casimir element
of the Killing form in the centre of `U(g)`.

## Main results

* `ComplementaryLemmas.KacMoodyModules.hasDegree_centralElement`: the degrees.
* `ComplementaryLemmas.KacMoodyModules.centralElement_X_app`: the element of degree zero acts by the
  Casimir element on the vectors that `t g[[t]]` kills.
-/

universe u v w

open scoped ModuleCat
open CategoryTheory LieAlgebra FormalAffineKacMoody LieModule.Cohomology ComplementaryLemmas.Sugawara
open PowerSeries

noncomputable section

namespace ComplementaryLemmas.KacMoodyModules

section Currents

open Currents

variable {k g M : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [AddCommGroup M]
  [Module k M] {κ : LinearMap.BilinForm k g} {ℓ : k} (J : Currents κ ℓ M)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (hκ : κ.Nondegenerate) (b : Module.Basis ι k g)
  (hs : κ.IsSymm) {D : Module.End k M}
  (hD : ∀ (m : ℤ) x v, D (J.mode m x v) = J.mode m x (D v) - (m : k) • J.mode m x v)

omit [CharZero k] in
include hD in
/-- An operator that shifts the modes of currents by their index shifts the products of two modes by
the sum of the indices. -/
theorem map_pairMode (p q : ℤ) (v : M) : D (J.pairMode hκ b p q v) =
    J.pairMode hκ b p q (D v) - ((p + q : ℤ) : k) • J.pairMode hκ b p q v := by
  simp only [pairMode, LinearMap.sum_apply, Module.End.mul_apply, map_sum, hD, map_sub, map_smul,
    Finset.sum_sub_distrib, Finset.smul_sum, sub_sub, ← add_smul]
  push_cast
  simp only [add_comm (q : k)]

include hD in
/-- Such an operator shifts the Segal–Sugawara operator `T n` by `n`. -/
theorem map_sugawaraSum_eq (n : ℤ) (v : M) : D (J.sugawaraSum hκ b hs n v) =
    J.sugawaraSum hκ b hs n (D v) - (n : k) • J.sugawaraSum hκ b hs n v := by
  obtain ⟨N, hN, hv⟩ := J.exists_bound v
  have hDv (m : ℤ) (hm : N ≤ m) (x : g) : J.mode m x (D v) = 0 := by
    have h := hD m x v
    rw [hv m hm, map_zero, smul_zero, sub_zero] at h
    exact h.symm
  rw [J.sugawaraSum_apply_eq_sum hκ b hs n hN hv (a := n - N) (c := N) le_rfl le_rfl,
    J.sugawaraSum_apply_eq_sum hκ b hs n hN hDv (a := n - N) (c := N) le_rfl le_rfl, map_sum,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hn : (n : k) • orderConstant ι ℓ n p • v = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Int.cast_zero, zero_smul]
    · rw [orderConstant, if_neg fun h ↦ hn h.1, zero_smul, smul_zero]
  simp only [orderedPair, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
    map_smul, map_pairMode J hκ b hD, smul_sub, hn, sub_zero, add_sub_cancel]
  abel

/-- The operator of the vector field `t ^ j ∂ₜ` is `-T (j - 1) / 2`. -/
theorem vectorFieldOperator_X_pow (j : ℕ) (v : M) : vectorFieldOperator J hκ b hs (X ^ j) v =
    (-(2 : k)⁻¹) • J.sugawaraSum hκ b hs (j - 1) v := by
  rw [vectorFieldOperator_apply, finsum_eq_single _ j fun i hi ↦ by
    rw [coeff_X_pow, if_neg hi, zero_smul], coeff_X_pow_self, one_smul]

/-- On a vector that the modes of positive index kill, the Segal–Sugawara operator `T 0` is the
Casimir operator of the modes of index zero. -/
theorem sugawaraSum_zero_apply {v : M} (hv : ∀ m, 1 ≤ m → ∀ x, J.mode m x v = 0) :
    J.sugawaraSum hκ b hs 0 v = J.pairMode hκ b 0 0 v := by
  rw [J.sugawaraSum_apply_eq_sum hκ b hs 0 zero_le_one hv (a := -1) (c := 1) le_rfl le_rfl,
    Finset.sum_eq_single_of_mem 0 (by simp) fun p hp hp0 ↦
      J.orderedPair_apply_eq_zero hκ b hs zero_le_one hv (by
        have := Finset.mem_Icc.1 hp
        omega)]
  rw [orderedPair, orderConstant, if_neg fun h ↦ lt_irrefl _ h.2, zero_smul, sub_zero, sub_zero]

end Currents

section Module

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {M : Type w}
  [AddCommGroup M] [Module k M] [Module (Enveloping k g κ hκ hκs) M]
  [IsScalarTower k (Enveloping k g κ hκ hκs) M] (hM : IsSmooth k g κ hκ hκs M) {D : M →+ M}
  (hD : ∀ (a : Enveloping k g κ hκ hκs) m, D (a • m) = energy κ hκ hκs a • m + a • D m)

include hD in
/-- An operator `L₀` on a smooth module is linear and shifts the modes by their index. -/
theorem exists_linearMap_energy : ∃ D' : Module.End k M, (∀ m, D' m = D m) ∧
    ∀ (m : ℤ) x v, D' ((currents hM).mode m x v) =
      (currents hM).mode m x (D' v) - (m : k) • (currents hM).mode m x v := by
  have h (c : k) (m : M) : D (c • m) = c • D m := by
    have h0 : energy κ hκ hκs (algebraMap k _ c) = 0 :=
      derivation_algebraMap (A := Enveloping k g κ hκ hκs) energy_mul c
    rw [← algebraMap_smul (Enveloping k g κ hκ hκs) c m, hD, h0, zero_smul, zero_add,
      algebraMap_smul]
  refine ⟨{ D with map_smul' := h }, fun _ ↦ rfl, fun m x v ↦ ?_⟩
  change D _ = (currents hM).mode m x (D v) - _
  rw [currents_mode_apply, currents_mode_apply, hD, energy_mode, smul_assoc, neg_smul,
    neg_add_eq_sub]

end Module

/-- The dual bases for two proportional bilinear forms. -/
theorem dualBasis_eq_smul {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite ι]
    [DecidableEq ι] {B B' : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hB' : B'.Nondegenerate)
    {c : K} (h : B' = c • B) (b : Module.Basis ι K V) (i : ι) :
    B.dualBasis hB b i = c • B'.dualBasis hB' b i := by
  refine LinearMap.ker_eq_bot.1 hB.ker_eq_bot (b.ext fun j ↦ ?_)
  have h' (x y : V) : c • B x y = B' x y := by rw [h]; rfl
  rw [LinearMap.BilinForm.apply_dualBasis_left, map_smul, LinearMap.smul_apply, h',
    LinearMap.BilinForm.apply_dualBasis_left]

section Critical

open Currents

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsKilling k g] {hκ : (kacMoodyForm k g).lieInvariant g}
  {hκs : (kacMoodyForm k g).IsSymm} {M : Type w} [AddCommGroup M] [Module k M]
  [Module (Enveloping k g (kacMoodyForm k g) hκ hκs) M]
  [IsScalarTower k (Enveloping k g (kacMoodyForm k g) hκ hκs) M]
  (hM : IsSmooth k g (kacMoodyForm k g) hκ hκs M)

/-- The commutator of an operator `L₀` with the operator of the vector field `t ^ j ∂ₜ`. -/
theorem map_criticalOperator {D : M →+ M}
    (hD : ∀ (a : Enveloping k g (kacMoodyForm k g) hκ hκs) m,
      D (a • m) = energy (kacMoodyForm k g) hκ hκs a • m + a • D m) (j : ℕ) (m : M) :
    D (criticalOperator hM (X ^ j) m) =
      criticalOperator hM (X ^ j) (D m) + (1 - j : ℤ) • criticalOperator hM (X ^ j) m := by
  obtain ⟨D', h, hD'⟩ := exists_linearMap_energy hM hD
  rw [← h, ← h, criticalOperator_apply, criticalOperator_apply, vectorFieldOperator_X_pow,
    vectorFieldOperator_X_pow, map_smul, map_sugawaraSum_eq _ _ _ _ hD', smul_sub,
    smul_comm _ (_ : k), ← Int.cast_smul_eq_zsmul k, sub_eq_add_neg, ← neg_smul]
  push_cast
  rw [neg_sub]

/-- On a vector that `t g[[t]]` kills the operator of the vector field `t ∂ₜ` is the Casimir
element. -/
theorem criticalOperator_X_apply {m : M} (hm : ∀ u ∈ FormalLoopAlgebra.congruence k g 1,
    loop k g (kacMoodyForm k g) hκ hκs u • m = 0) : criticalOperator hM X m =
      constantLoops (kacMoodyForm k g) hκ hκs (killingCasimir k g) • m := by
  have h := sugawaraSum_zero_apply (currents hM) kacMoodyForm_nondegenerate
    (Module.finBasis k g) hκs (v := m) fun n hn x ↦
      hm _ (mode_mem_congruence x (by exact_mod_cast hn))
  have h' (x y : g) : (currents hM).mode 0 x ((currents hM).mode 0 y m) =
      constantLoops (kacMoodyForm k g) hκ hκs
        (UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y) • m := by
    rw [currents_mode_apply, currents_mode_apply, map_mul, constantLoops_ι, constantLoops_ι,
      mul_smul]
  rw [criticalOperator_apply, ← pow_one X, vectorFieldOperator_X_pow, Nat.cast_one, sub_self, h,
    killingCasimir, map_sum, Finset.sum_smul, pairMode, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.End.mul_apply, dualBasis_eq_smul kacMoodyForm_nondegenerate
    (IsKilling.killingForm_nondegenerate k g) killingForm_eq, map_smul, LinearMap.smul_apply,
    map_smul, h', smul_smul]
  norm_num

/-- **The degrees of the Segal–Sugawara elements**: the vector field `t ^ j ∂ₜ` gives an element of
the centre of degree `1 - j`. -/
theorem hasDegree_centralElement (j : ℕ) :
    HasDegree (1 - j) (centralElement k g hκ hκs (X ^ j)) := fun M _ hD ↦
  map_criticalOperator M.property hD j

/-- **The Segal–Sugawara element of degree zero** goes to the Casimir element of the Killing
form. -/
theorem centralElement_X_app (M : SmoothModule k g (kacMoodyForm k g) hκ hκs) {m : M.obj}
    (hm : ∀ u ∈ FormalLoopAlgebra.congruence k g 1, loop k g (kacMoodyForm k g) hκ hκs u • m = 0) :
    ((centralElement k g hκ hκs X).app M).hom m =
      constantLoops (kacMoodyForm k g) hκ hκs (killingCasimir k g) • m :=
  criticalOperator_X_apply M.property hm

end Critical

end ComplementaryLemmas.KacMoodyModules
