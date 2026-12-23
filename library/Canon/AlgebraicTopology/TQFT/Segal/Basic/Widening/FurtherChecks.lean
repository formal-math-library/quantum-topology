import Canon.AlgebraicTopology.TQFT.Segal.Basic

universe u w uE uH

variable {E : Type uE} {H : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

namespace SegalStateSpaces

/-- In Segal's state spaces (`SegalStateSpaces` of `Canon.AlgebraicTopology.TQFT.Segal.Basic`),
equivalent closed `*`-manifolds have isometrically isomorphic state spaces: if a diffeomorphism
`Σ → Σ'` preserves `*`, then `H_Σ` and `H_Σ'` are isometrically isomorphic complex Hilbert spaces.
Catalogue: qt-def-segal-s-hilbert-space-axiom-for-qft. -/
theorem nonempty_linearIsometryEquiv_of_equivalent {S : ExtraStructure.{u} I}
    (A : SegalStateSpaces.{u, w} S) {X Y : ClosedStarManifold S}
    (h : X.toStarManifold.Equivalent Y.toStarManifold) :
    Nonempty (A.hilbertSpace X ≃ₗᵢ[ℂ] A.hilbertSpace Y) :=
  h.map A.transport

end SegalStateSpaces
