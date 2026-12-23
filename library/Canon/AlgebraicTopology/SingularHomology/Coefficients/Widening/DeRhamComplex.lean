import Canon.AlgebraicTopology.SingularHomology.Coefficients

noncomputable section

namespace DeRham.ComplexLaw

open scoped ContDiff

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  (M : Type*) [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

omit [FiniteDimensional ℝ E'] in
/-- `(Ω^*(M), d)` is a cochain complex: the composite
`Ω^q(M) → Ω^{q+1}(M) → Ω^{q+2}(M)` of `DeRham.exteriorDerivative` with itself is the zero
linear map. In each chart it is Mathlib's `extDerivWithin_extDerivWithin_apply` (symmetry of
second derivatives), carried to the manifold by the chart independence of `d`
(`DeRham.formInChartFin_extDerivForm`).
Wider than the usual statement: boundary and corners allowed; Hausdorff and second countable not asked.
The manifold `M` is any `IsManifold I' ∞ M` modelled on a real normed space
(finite dimension not used here):
no `T2Space M` and no `SecondCountableTopology M` is assumed, here or in the module.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 17.
See more: Friedl, Algebraic topology I-VI, Proposition 78.2(3); the proof here is ours.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exteriorDerivative_comp_exteriorDerivative (q : ℕ) :
    DeRham.exteriorDerivative I' M (q + 1) ∘ₗ DeRham.exteriorDerivative I' M q = 0 := by
  have hdd : ∀ {p : ℕ} {σ : M → E' [⋀^Fin p]→L[ℝ] ℝ}, LieGroup.IsSmoothForm I' σ →
      LieGroup.extDerivForm I' (LieGroup.extDerivForm I' σ) = 0 := by
    intro p σ hσ
    funext x
    have hx : extChartAt I' x x ∈ (extChartAt I' x).target := mem_extChartAt_target x
    have hr : extChartAt I' x x ∈ Set.range I' := extChartAt_target_subset_range x hx
    have hev : LieGroup.formInChartFin I' (LieGroup.extDerivForm I' σ) x
        =ᶠ[nhdsWithin (extChartAt I' x x) (Set.range I')]
        extDerivWithin (LieGroup.formInChartFin I' σ x) (Set.range I') := by
      filter_upwards [extChartAt_target_mem_nhdsWithin x] with y hy
      exact DeRham.formInChartFin_extDerivForm hσ hy
    rw [Pi.zero_apply, LieGroup.extDerivForm,
      hev.extDerivWithin_eq (DeRham.formInChartFin_extDerivForm hσ hx)]
    exact extDerivWithin_extDerivWithin_apply
      (((hσ x).contDiffWithinAt hx).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x))
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) I'.uniqueDiffOn
      (I'.range_subset_closure_interior hr) hr
  exact LinearMap.ext fun σ ↦ Subtype.ext (hdd σ.2)

end DeRham.ComplexLaw
