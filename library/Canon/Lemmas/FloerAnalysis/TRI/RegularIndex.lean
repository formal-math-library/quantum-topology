/-
The dimension of the solutions at a regular zero with finitely many parameters.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Canon.Lemmas.FloerAnalysis.TR.SectionChart
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The dimension of a regular moduli space

Let `A` be the derivative of an equation in finitely many parameters and in the sections together
and let its part in the sections be Fredholm of index `μ`.  If `A` is onto, its kernel has the
dimension `dim P + μ`; in particular nothing is regular when `μ + dim P < 0`.  So a space of
regular solutions read as such zeros is a manifold of that dimension.

## Main results

* `FloerAnalysis.finrank_ker_of_surjective`: the dimension of the kernel.
* `FloerAnalysis.index_nonneg_of_surjective`: without parameters the index is not negative.
* `FloerAnalysis.exists_chart_of_regular_sections`: the chart of that dimension.
-/

open Set Filter Topology Function

namespace FloerAnalysis

variable {P W L : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- A map onto `L` whose part in `W` is Fredholm has a kernel of the dimension of `P` plus the
index of that part. -/
theorem finrank_ker_of_surjective (A : P × W →L[ℝ] L) (hA : Surjective A)
    (hF : (A.comp (ContinuousLinearMap.inr ℝ P W)).IsFredholm) :
    FiniteDimensional ℝ A.ker ∧ (Module.finrank ℝ A.ker : ℤ) =
      (A.comp (ContinuousLinearMap.inr ℝ P W)).toLinearMap.index + Module.finrank ℝ P := by
  have := hF.finite_ker
  have hAk : FiniteDimensional ℝ A.ker := finiteDimensional_ker_of_comp_inr A
  refine ⟨hAk, ?_⟩
  set i : W →ₗ[ℝ] P × W := LinearMap.inr ℝ P W with hi
  have hinj : Injective i := LinearMap.inr_injective
  let e : ((P × W) ⧸ i.range) ≃ₗ[ℝ] P :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_inr ℝ P W)).trans
      (LinearMap.quotKerEquivOfSurjective _ LinearMap.fst_surjective)
  have : FiniteDimensional ℝ i.ker := by
    rw [LinearMap.ker_eq_bot.2 hinj]; infer_instance
  have : FiniteDimensional ℝ ((P × W) ⧸ i.range) := Module.Finite.equiv e.symm
  have : Subsingleton (L ⧸ A.toLinearMap.range) :=
    Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hA)
  rw [show (A.comp (ContinuousLinearMap.inr ℝ P W)).toLinearMap = A.toLinearMap ∘ₗ i from rfl,
    LinearMap.index_comp, LinearMap.index_of_surjective (f := A.toLinearMap) hA,
    LinearMap.index_of_injective hinj, e.finrank_eq]
  simp

omit [FiniteDimensional ℝ P] in
/-- A linear map onto its target has index at least zero. -/
theorem index_nonneg_of_surjective {T : W →L[ℝ] L} (hT : Surjective T) :
    0 ≤ T.toLinearMap.index := by
  rw [LinearMap.index_of_surjective (f := T.toLinearMap) hT]
  exact Int.natCast_nonneg _

/-- **Charts of regular solutions.**  Solutions read as zeros in parameters and sections of a
smooth map, at one of which the derivative is onto with part in the sections Fredholm of index
`μ`, have a chart in `ℝ ^ n` for `n = μ + dim P`. -/
theorem exists_chart_of_regular_sections [CompleteSpace W] [CompleteSpace L]
    {M : Type*} [TopologicalSpace M] {r : WithTop ℕ∞} (hr : r ≠ 0) {U : Set (P × W)}
    (hU : IsOpen U) {F : P × W → L} (hF : ContDiffOn ℝ r F U) (Sec : M → P × W → Prop) {u : M}
    {z₀ : P × W} (hu : Sec u z₀) (hzero : ∀ v z, Sec v z → z ∈ U ∧ F z = 0)
    (huniq : ∀ v z z', Sec v z → Sec v z' → z = z')
    (huniq' : ∀ v w z, Sec v z → Sec w z → v = w) {N : Set (P × W)} (hN : IsOpen N)
    (hz₀ : z₀ ∈ N) (hsol : ∀ z ∈ N, z ∈ U → F z = 0 → ∃ v, Sec v z)
    (hto : ∀ v z, Sec v z → z ∈ N → ∀ O ∈ 𝓝 z, ∀ᶠ w in 𝓝 v, ∃ z' ∈ O, Sec w z')
    (hfrom : ∀ v z, Sec v z → z ∈ N → ∀ O ∈ 𝓝 v, ∀ᶠ z' in 𝓝 z, ∀ w, Sec w z' → w ∈ O)
    (hsurj : Surjective (fderiv ℝ F z₀))
    (hFred : ((fderiv ℝ F z₀).comp (ContinuousLinearMap.inr ℝ P W)).IsFredholm) {n : ℕ}
    (hn : ((fderiv ℝ F z₀).comp (ContinuousLinearMap.inr ℝ P W)).toLinearMap.index +
      Module.finrank ℝ P = n) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), u ∈ e.source := by
  obtain ⟨hfin, hdim⟩ := finrank_ker_of_surjective _ hsurj hFred
  exact exists_chart_of_sections hr hU hF Sec hu hzero huniq huniq' hN hz₀ hsol hto hfrom hsurj
    (Int.ofNat.inj (hdim.trans hn))

end FloerAnalysis
