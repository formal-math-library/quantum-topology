import Canon.Lemmas.ComplementaryLemmas.OneParameter.Smooth
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Smooth functions on the general linear group

The topology of the real general linear group is that of the matrices, entry by entry.  A function
on the group depends smoothly on the entries if and only if it is smooth along all products of
one-parameter subgroups.

## Main results

* `ComplementaryLemmas.generalLinear_oneParameter_iff`: smooth functions on the general linear group.
* `ComplementaryLemmas.generalLinear_exists_nhds_forall_subgroup`: the general linear group has no small
  subgroups.
-/

open Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace ComplementaryLemmas

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **Smooth functions on the general linear group.**  A function `f` on the invertible real
matrices is given by a smooth function `F` of the entries if and only if it is smooth along all
products of one-parameter subgroups. -/
theorem generalLinear_oneParameter_iff {f : GL n ℝ → V} {F : (n → n → ℝ) → V}
    (hF : ∀ g : GL n ℝ, F (fun i j => g i j) = f g) :
    (∀ (k : ℕ) (X : Fin k → Multiplicative ℝ →ₜ* GL n ℝ) (g : GL n ℝ), ContDiff ℝ ∞
      fun t : Fin k → ℝ => f (g * (List.ofFn fun i => X i (.ofAdd (t i))).prod)) ↔
      ContDiffOn ℝ ∞ F {M | (Matrix.of M).det ≠ 0} := by
  let : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  let L : (n → n → ℝ) ≃L[ℝ] Matrix n n ℝ := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h1 : L ⁻¹' {a | IsUnit a} = {M | (Matrix.of M).det ≠ 0} := by
    ext M
    exact (Matrix.isUnit_iff_isUnit_det (Matrix.of M)).trans isUnit_iff_ne_zero
  have h2 : ContDiffOn ℝ ∞ F (L ⁻¹' {a | IsUnit a}) ↔
      ContDiffOn ℝ ∞ (fun M : Matrix n n ℝ => F (Matrix.of.symm M)) {a | IsUnit a} :=
    L.contDiffOn_comp_iff (f := fun M : Matrix n n ℝ => F (Matrix.of.symm M))
  rw [← h1, h2]
  exact contMDiff_iff_oneParameter.trans (contMDiff_units_iff hF)

/-- **The general linear group has no small subgroups.** -/
theorem generalLinear_exists_nhds_forall_subgroup :
    ∃ U ∈ 𝓝 (1 : GL n ℝ), ∀ K : Subgroup (GL n ℝ), (K : Set (GL n ℝ)) ⊆ U → K = ⊥ := by
  let : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  exact exists_nhds_forall_subgroup_eq_bot (A := Matrix n n ℝ)

end ComplementaryLemmas
