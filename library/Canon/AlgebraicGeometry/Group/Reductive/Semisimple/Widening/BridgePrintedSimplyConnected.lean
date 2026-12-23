import Canon.AlgebraicGeometry.Group.Reductive.Semisimple

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGroup

namespace SimplyConnectedPrinted

variable {K : Type u} [Field K]

/-- Let `G` be a semisimple, connected affine group over a field `K`. If every central isogeny
`φ : H → G` from a connected affine group `H`, with no smoothness asked of `H`, is an isomorphism,
then `G` is simply connected: the smooth covers that `IsSimplyConnected` tests are among the
covers of the hypothesis.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.6.17.
See more: Conrad, Reductive group schemes; Česnavičius, Problems about torsors over regular rings,
arXiv:2201.06424.
Catalogue: nt-def-simply-connected-semisimple-algebraic-group. -/
theorem isSimplyConnected_of_forall_isIso
    (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (hss : IsSemisimple G) (hc : AffineGroupScheme.IsConnected G)
    (hcov : ∀ (H : CommAlgCat.{u} K ⥤ GrpCat.{u}) (_ : (H ⋙ forget GrpCat).IsCorepresentable)
      (φ : H ⟶ G), AffineGroupScheme.IsConnected H → AffineGroupScheme.IsCentralIsogeny φ →
        IsIso φ) :
    IsSimplyConnected G :=
  ⟨hss, hc, fun H hH φ _ => hcov H hH φ⟩

end SimplyConnectedPrinted

end AlgebraicGroup

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
