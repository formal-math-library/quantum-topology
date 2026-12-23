import Canon.AlgebraicGeometry.IndCoh.Functoriality

noncomputable section

namespace ComplementaryLemmas.SpectralLocalization

universe w v u u'

open AlgebraicGeometry CategoryTheory SheafCategories.SpectralLocalization

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  (S : SheafCategories.{w} C V μ) {LSreg LS : Cᵒᵖ} (ev : LSreg ⟶ LS)
  [Bicategory.IsLeftAdjoint (S.pullbackQCat ev)]

/-- The functor `Γ^{spec,IndCoh}` is right adjoint to spectral localization, the pullback
`ev^* : Rep(Ǧ)_x → QC(LS_Ǧ)` followed by `Ξ : QC(LS_Ǧ) → IndCoh(LS_Ǧ)`. -/
theorem nonempty_gammaIndCoh_adjunction : Nonempty (Bicategory.Adjunction
    (S.pullbackQCat ev ≫ (ObjectProperty.homMk (S.xi LS) : S.qcQCat LS ⟶ S.indCohQCat LS))
    (gammaIndCoh S ev)) :=
  ⟨(Bicategory.Adjunction.ofIsLeftAdjoint (S.pullbackQCat ev)).comp (S.adj LS)⟩

/-- On quasi-coherent sheaves `Γ^{spec,IndCoh}` is the direct image `ev_*`. -/
theorem nonempty_xi_gammaIndCoh :
    Nonempty ((ObjectProperty.homMk (S.xi LS) : S.qcQCat LS ⟶ S.indCohQCat LS) ≫ gammaIndCoh S ev ≅
      Bicategory.rightAdjoint (S.pullbackQCat ev)) := by
  have := S.isIso_unit LS
  exact ⟨(Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (asIso (S.adj LS).unit).symm _ ≪≫ Bicategory.leftUnitor _⟩

end ComplementaryLemmas.SpectralLocalization

end
