import Canon.AlgebraicTopology.Spectrum.Diagram.GammaSpace
import Canon.AlgebraicTopology.Spectrum.GammaSpace.KSpace

namespace GammaSpaceRealizationKSpace

open CategoryTheory Limits

/-- The topological simplex `|Δⁿ|` (a subspace of `ℝⁿ⁺¹`, lifted) is a k-space. -/
theorem simplex_kSpace (n : SimplexCategory) :
    CompactlyGeneratedSpace (SimplexCategory.toTop.{0}.obj n) :=
  uCompactlyGeneratedSpace_of_coinduced (X := stdSimplex ℝ (Fin (n.len + 1)))
    Homeomorph.ulift.symm.continuous Homeomorph.ulift.symm.isQuotientMap.eq_coinduced

/-- Isomorphic spaces are k-spaces together. -/
theorem kSpace_of_iso {A B : TopCat.{0}} (e : A ≅ B) [CompactlyGeneratedSpace A] :
    CompactlyGeneratedSpace B :=
  uCompactlyGeneratedSpace_of_coinduced (TopCat.homeoOfIso e).continuous
    (TopCat.homeoOfIso e).isQuotientMap.eq_coinduced

/-- The geometric realization `|K|` of every simplicial set is a k-space: it is the colimit in
`TopCat` of the simplices `|Δⁿ|` over the simplices of `K`, and each of them is a k-space. -/
theorem toTop_kSpace (K : SSet.{0}) : CompactlyGeneratedSpace (SSet.toTop.obj K) := by
  let _ : PreservesColimitsOfSize.{0, 0} SSet.toTop.{0} := sSetTopAdj.leftAdjoint_preservesColimits
  have hc := isColimitOfPreserves SSet.toTop.{0} (Presheaf.colimitOfRepresentable K)
  have hpiece : ∀ j, CompactlyGeneratedSpace
      ((Presheaf.functorToRepresentables K ⋙ SSet.toTop.{0}).obj j) := fun j => by
    have := simplex_kSpace j.unop.1.unop
    exact kSpace_of_iso (SSet.toTopSimplex.app j.unop.1.unop).symm
  refine uCompactlyGeneratedSpace_of_isClosed fun s h => ?_
  refine (TopCat.isClosed_iff_of_isColimit _ hc s).2 fun j => ?_
  have := hpiece j
  exact UCompactlyGeneratedSpace.isClosed fun S g =>
    h S ((SSet.toTop.map ((Presheaf.coconeOfRepresentable K).ι.app j)).hom.comp g)

/-- Give-back: the realization `T` of every F-sset is a Γ-k-space: `(TY)(A) = |Y(A)|` is a
k-space at every finite based set `A`. -/
theorem realization_isGammaKSpace (Y : GammaSSet) :
    ∃ X : GammaKSpace.{0}, X.obj = GammaSSet.realization.obj Y :=
  ⟨⟨GammaSSet.realization.obj Y, fun A => toTop_kSpace (Y.obj.obj A).right⟩, rfl⟩

/-- Give-back: the source `TSX` of the counit `ρ : TSX → X` is a Γ-k-space for every F-space `X`,
whatever the spaces `X(A)` are. -/
theorem realizationCounit_source_isGammaKSpace (X : GammaSpace.{0}) :
    ∃ Z : GammaKSpace.{0}, Z.obj = (GammaSpace.singular ⋙ GammaSSet.realization).obj X :=
  realization_isGammaKSpace (GammaSpace.singular.obj X)

/-- The source `TCSX` of `ξ = ρ ∘ Tγ` is a Γ-k-space, for
every functor `C : GammaSSet ⥤ GammaSSet` and every `X`. -/
theorem cofibrantApproxOfSingular_source_isGammaKSpace (C : GammaSSet ⥤ GammaSSet)
    (X : GammaSpace.{0}) :
    ∃ Z : GammaKSpace.{0}, Z.obj = (GammaSpace.singular ⋙ C ⋙ GammaSSet.realization).obj X :=
  realization_isGammaKSpace (C.obj (GammaSpace.singular.obj X))

end GammaSpaceRealizationKSpace
