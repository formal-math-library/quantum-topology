import Canon.Lemmas.Algebra.Homology.MapTotal

/-!
# Exchanging functors with totalisations

An additive functor `G'` maps the totalisation of `Φ'` to that of `Φ' ⋙ G'`, whether or not it
preserves coproducts, so an exchange `F ⋙ Φ ⟶ Φ' ⋙ G'` of complex-valued functors extends to
totalisations. If it lies over an exchange of functors through augmentations, so do the
totalisations.

## Main results

* `HomologicalComplex₂.totalisationExchange`, `HomologicalComplex₂.totalisationExchangeIso`
* `HomologicalComplex₂.totalisationExchange_augmentation`,
  `HomologicalComplex₂.totalisationExchange_whiskerRight_augmentation`
-/

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex₂

variable {B B' : Type*} [Category* B] [Preadditive B] [Category* B'] [Preadditive B']
  (G' : B' ⥤ B) [G'.Additive]

section Row

variable [HasZeroObject B] [HasZeroObject B'] (L : CochainComplex B' ℤ)
  [((ofRow B').obj L).HasTotal (ComplexShape.up ℤ)]
  [(mapEntries G' ((ofRow B').obj L)).HasTotal (ComplexShape.up ℤ)]
  [((ofRow B).obj ((G'.mapHomologicalComplex _).obj L)).HasTotal (ComplexShape.up ℤ)]

/-- Applying a functor to a one-row bicomplex gives the one-row bicomplex of the image. -/
def mapRowIso : mapEntries G' ((ofRow B').obj L) ≅
    (ofRow B).obj ((G'.mapHomologicalComplex _).obj L) :=
  (NatIso.mapHomologicalComplex
    (HomologicalComplex.singleMapHomologicalComplex G' (ComplexShape.up ℤ) 0)
    (ComplexShape.up ℤ)).app L

set_option backward.isDefEq.respectTransparency false in
lemma totalMapComparison_totalOfRowIso :
    totalMapComparison G' ((ofRow B').obj L) ≫
        (G'.mapHomologicalComplex _).map (totalOfRowIso L).hom =
      total.map (mapRowIso G' L).hom (ComplexShape.up ℤ) ≫
        (totalOfRowIso ((G'.mapHomologicalComplex _).obj L)).hom := by
  ext n : 1
  refine total.hom_ext _ fun p q h => ?_
  change p + q = n at h
  by_cases hq : q = 0
  · subst hq
    obtain rfl : p = n := by omega
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_totalMapComparison_f_assoc,
      ιTotal_map_assoc, Functor.mapHomologicalComplex_map_f]
    simp [totalOfRowIso, totalOfRowIsoX, ofRowDesc_zero, mapRowIso, ← G'.map_comp]
    exact ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _)).symm
  · exact (G'.map_isZero (isZero_ofRow_X_X L p q hq)).eq_of_src _ _

variable {P : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  {K' : HomologicalComplex₂ B' (ComplexShape.up ℤ) (ComplexShape.up ℤ)} {R : CochainComplex B ℤ}
  [P.HasTotal (ComplexShape.up ℤ)] [K'.HasTotal (ComplexShape.up ℤ)]
  [(mapEntries G' K').HasTotal (ComplexShape.up ℤ)]
  [((ofRow B).obj R).HasTotal (ComplexShape.up ℤ)]

/-- An exchange of bicomplexes over an exchange of rows totalises to one over that of rows. -/
lemma total_map_exchange_row (τ₂ : P ⟶ mapEntries G' K') (α' : K' ⟶ (ofRow B').obj L)
    (α : P ⟶ (ofRow B).obj R) (ν₁ : R ⟶ (G'.mapHomologicalComplex _).obj L)
    (e : τ₂ ≫ ((G'.mapHomologicalComplex _).mapHomologicalComplex _).map α' ≫
      (mapRowIso G' L).hom = α ≫ (ofRow B).map ν₁) :
    (total.map τ₂ (ComplexShape.up ℤ) ≫ totalMapComparison G' K') ≫
        (G'.mapHomologicalComplex _).map
          (total.map α' (ComplexShape.up ℤ) ≫ (totalOfRowIso L).hom) =
      (total.map α (ComplexShape.up ℤ) ≫ (totalOfRowIso R).hom) ≫ ν₁ := by
  have h₁ := totalMapComparison_naturality G' K' α'
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (totalMapComparison G' K'), ← h₁,
    Category.assoc, totalMapComparison_totalOfRowIso G' L, ← Category.assoc, ← total.map_comp,
    ← Category.assoc, ← total.map_comp, Category.assoc, e, total.map_comp, Category.assoc,
    Category.assoc, totalOfRowIso_hom_naturality ν₁]

end Row

variable {A A' : Type*} [Category* A] [Preadditive A] [Category* A'] [Preadditive A']
  [∀ K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]
  [∀ K : HomologicalComplex₂ B' (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]
  {F : A' ⥤ A} [F.Additive] {Φ : A ⥤ CochainComplex B ℤ} [Φ.PreservesZeroMorphisms]
  {Φ' : A' ⥤ CochainComplex B' ℤ} [Φ'.PreservesZeroMorphisms]
  (τ : F ⋙ Φ ⟶ Φ' ⋙ G'.mapHomologicalComplex (ComplexShape.up ℤ))

/-- The extension of an exchange of complex-valued functors to totalisations. -/
def totalisationExchange :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ totalisation Φ ⟶
      totalisation Φ' ⋙ G'.mapHomologicalComplex (ComplexShape.up ℤ) where
  app K := (totalisationMap τ).app K ≫
    totalMapComparison G' ((Φ'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  naturality K L a := by
    have h₁ := (totalisationMap τ).naturality a
    have h₂ := totalMapComparison_naturality G'
      ((Φ'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((Φ'.mapHomologicalComplex (ComplexShape.up ℤ)).map a)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- An invertible exchange of complex-valued functors with a functor preserving coproducts
extends to an invertible exchange of totalisations. -/
def totalisationExchangeIso [∀ J : Type, PreservesColimitsOfShape (Discrete J) G']
    (e : F ⋙ Φ ≅ Φ' ⋙ G'.mapHomologicalComplex (ComplexShape.up ℤ)) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ totalisation Φ ≅
      totalisation Φ' ⋙ G'.mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents
    (fun K => @asIso _ _ _ _ ((totalisationExchange G' e.hom).app K)
      (@IsIso.comp_isIso _ _ _ _ _ _ _ ((totalisationIso e).app K).isIso_hom
        (isIso_totalMapComparison G' _)))
    fun f => (totalisationExchange G' e.hom).naturality f

variable [HasZeroObject B] [HasZeroObject B'] {E : A ⥤ B} [E.PreservesZeroMorphisms]
  {E' : A' ⥤ B'} [E'.PreservesZeroMorphisms] [E'.Additive] (ν : F ⋙ E ⟶ E' ⋙ G')
  (a : Φ ⟶ E ⋙ HomologicalComplex.single B (ComplexShape.up ℤ) 0)
  (a' : Φ' ⟶ E' ⋙ HomologicalComplex.single B' (ComplexShape.up ℤ) 0)
  (h : ∀ M, τ.app M ≫ (G'.mapHomologicalComplex _).map (a'.app M) ≫
      (HomologicalComplex.singleMapHomologicalComplex G' (ComplexShape.up ℤ) 0).hom.app (E'.obj M) =
    a.app (F.obj M) ≫ (HomologicalComplex.single B (ComplexShape.up ℤ) 0).map (ν.app M))

include h

/-- The exchange of totalisations lies over the exchange of functors through the
augmentations. -/
theorem totalisationExchange_augmentation (K : CochainComplex A' ℤ) :
    (totalisationExchange G' τ).app K ≫
        (G'.mapHomologicalComplex _).map
          ((totalisationMap a' ≫ (totalisationSingleIso E').hom).app K) =
      (totalisationMap a ≫ (totalisationSingleIso E).hom).app
          ((F.mapHomologicalComplex _).obj K) ≫
        (NatTrans.mapHomologicalComplex ν (ComplexShape.up ℤ)).app K := by
  refine total_map_exchange_row G' ((E'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K)
    ((NatTrans.mapHomologicalComplex a' (ComplexShape.up ℤ)).app K)
    ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app
      ((F.mapHomologicalComplex _).obj K))
    ((NatTrans.mapHomologicalComplex ν (ComplexShape.up ℤ)).app K) ?_
  ext p : 1
  exact h (K.X p)

omit [HasZeroObject B] [HasZeroObject B'] [E'.Additive] h in
/-- An exchange of functors, applied termwise to complexes, as an exchange of the termwise
functors. -/
def termwiseExchange :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ E.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      E'.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        G'.mapHomologicalComplex (ComplexShape.up ℤ) where
  app K := (NatTrans.mapHomologicalComplex ν (ComplexShape.up ℤ)).app K
  naturality _ _ φ := (NatTrans.mapHomologicalComplex ν (ComplexShape.up ℤ)).naturality φ

/-- The compatibility with the augmentations, as an equation of natural transformations. -/
theorem totalisationExchange_whiskerRight_augmentation :
    totalisationExchange G' τ ≫
        Functor.whiskerRight (totalisationMap a' ≫ (totalisationSingleIso E').hom)
          (G'.mapHomologicalComplex (ComplexShape.up ℤ)) =
      Functor.whiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
          (totalisationMap a ≫ (totalisationSingleIso E).hom) ≫ termwiseExchange G' ν :=
  NatTrans.ext (funext fun K => totalisationExchange_augmentation G' τ ν a a' h K)

end HomologicalComplex₂
