import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal

noncomputable section

namespace LieGroup.invariantForms

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The dictionary from the carrier to invariant polynomials: the real-linear map sending a
degree-`k` invariant form `P` (a symmetric `k`-linear form on `Lie(G)` fixed by every `Ad g`) to
the function `x ↦ P(x, …, x)` on `Lie(G)`. Its values are invariant under every `Ad g`, and it
is injective in every degree; for finite-dimensional `Lie(G)` its range is the `Ad`-invariant
homogeneous polynomials of degree `k`.

See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, p. 184. -/
def diag [LieGroup I ∞ G] (k : ℕ) : invariantForms I G k →ₗ[ℝ] (GroupLieAlgebra I G → ℝ) where
  toFun P x := (P : MultilinearMap ℝ (fun _ : Fin k => GroupLieAlgebra I G) ℝ) fun _ => x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end LieGroup.invariantForms
