import Canon.Geometry.Manifold.GenericMap.DoubleFoldLines

open scoped Manifold ContDiff

noncomputable section
namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- `C` is read off the `2`-jet: `v ∈ C ↔ D²σ(v, u) ∈ im dσ` for all `u ∈ K`.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.4, (1.6) and the passage after it (p. 51).
Catalogue: qt-con-tangent-line-stratification-of-the-double-fold-multijet-stra. -/
theorem mem_tangentLine_iff (σ : JetSpace I I' M N 2) (v : E) :
    v ∈ JetSpace.tangentLine σ ↔ ∀ u ∈ JetSpace.kernel one_le_two σ,
      JetSpace.iteratedDerivative 2 le_rfl σ ![v, u] ∈
        LinearMap.range (JetSpace.differential one_le_two σ : E →ₗ[ℝ] E') := by
  simp only [JetSpace.tangentLine, JetSpace.normalMap, LinearMap.mem_ker, LinearMap.ext_iff,
    LinearMap.mk₂_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Subtype.forall]

end Manifold
