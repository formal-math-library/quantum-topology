/-
Modifications between transformations in normal form, followed by a homomorphism.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Postcomposition.Components
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalComposition

/-!
# Modifications between transformations in normal form, followed by a homomorphism

A modification between transformations of evaluations in normal form, from one to an identity, or
from one to a composite, followed by a homomorphism `W` is a modification: its components are
those of the given one under `W`, followed by the comparisons of `W` at identities and composites.

## Main definitions

* `Canon.SymmetricMonoidalPresentation.Free.postNormalModification`,
  `Canon.SymmetricMonoidalPresentation.Free.postNormalToId`,
  `Canon.SymmetricMonoidalPresentation.Free.postNormalToComp`: the three modifications.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

noncomputable section

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalComputad SymmetricMonoidalHomomorphismData Components ArrowPair
  SymmetricMonoidalTransformation

/-- The square of a pseudofunctor at an identity is natural to its composite with itself. -/
theorem isNatural_unitorSquare_comp {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C) {x : C} {a : B} (v : x ⟶ F.obj a) :
    BicatSquare.IsNatural (unitorSquare F v)
      (BicatSquare.changeSides (λ_ (𝟙 x)) (Iso.refl _)
        (BicatSquare.comp (unitorSquare F v) (unitorSquare F v)))
      (𝟙 (𝟙 x)) (F.map₂ (λ_ (𝟙 a)).inv ≫ (F.mapComp (𝟙 a) (𝟙 a)).hom) := by
  simp only [BicatSquare.IsNatural, BicatSquare.map₂_leftUnitor_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, id_whiskerRight, Category.id_comp]
  dsimp [unitorSquare, whiskerLeftIso, whiskerRightIso, BicatSquare.comp]
  bicategory

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type u₁} [Bicategory.{w₁, v₁} M]
  [SymmetricMonoidalBicategory M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  [SymmetricMonoidalBicategory N] (W : SymmetricMonoidalHomomorphism M N) {I J L : P.Model M}

section

variable {φ φ' : ∀ x : P.Obj, I.obj x ⟶ J.obj x}
  {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f)}
  {σ' : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ').SquareAt (ofHom f)}
  {h : (evalComponents φ).IsNaturalAtGenerators σ}
  {h' : (evalComponents φ').IsNaturalAtGenerators σ'}
  (μ : SymmetricMonoidalModification ((evalComponents φ).transformation σ h)
    ((evalComponents φ').transformation σ' h'))

/-- The images of the components are compatible with the cells `Π` and `M`. -/
theorem isStructureCompatible_postModification :
    IsStructureCompatible (postNormal W h) (postNormal W h') fun a => W.map₂ (μ.app a) where
  tensor a b := by
    have e : μ.app (tensorObj a b) = tensorHom₂ (μ.app a) (μ.app b) := by
      rw [modification_app_eq h h' μ]; rfl
    rw [e]
    exact W.tensorComparisonNat_natural (μ.app a) (μ.app b)
  unit := by
    have e : μ.app SymmetricMonoidalBicategoryData.unit = 𝟙 _ := by
      rw [modification_app_eq h h' μ]; rfl
    erw [e, PrelaxFunctor.map₂_id]
    rw [postNormal_unitSquare, postNormal_unitSquare]
    exact BicatSquare.isNatural_refl _

/-- A modification in normal form followed by `W`. -/
def postNormalModification :
    SymmetricMonoidalModification (postNormal W h) (postNormal W h') :=
  modificationOfFamily (isStructureCompatible_postModification W μ) fun {x y} f => by
    change BicatSquare.IsNatural _ _ _ _
    rw [postNormal_square, postNormal_square]
    exact isNatural_mapPseudofunctor W.toPseudofunctor ((isNaturalAt_iff _).2 (μ.naturality _))

end

section

variable {φ : ∀ x : P.Obj, I.obj x ⟶ I.obj x}
  {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f)}
  {h : (evalComponents φ).IsNaturalAtGenerators σ}
  (μ : SymmetricMonoidalModification ((evalComponents φ).transformation σ h)
    (SymmetricMonoidalTransformation.id (evalHomomorphism I)))

/-- The components of a modification to an identity are tensor products along words. -/
theorem app_eq_wordTensorId :
    μ.app = fun a : P.Free => wordTensorId (fun x => μ.app ⟨.of x⟩) a.word :=
  eq_of_isStructureCompatible (isStructureCompatible_app μ)
    (isStructureCompatible_wordTensorId h _) fun _ => rfl

/-- The images followed by the comparisons at identities are compatible with `Π` and `M`. -/
theorem isStructureCompatible_postToId :
    IsStructureCompatible (postNormal W h)
      (SymmetricMonoidalTransformation.id (restrict I W))
      fun a => W.map₂ (μ.app a) ≫ (W.mapId _).hom where
  tensor a b := by
    have e : μ.app (tensorObj a b) = tensorHom₂ (μ.app a) (μ.app b) ≫ (tensorId _ _).hom := by
      rw [app_eq_wordTensorId μ]; rfl
    have h₁ := W.tensorComparisonNat_natural (μ.app a) (μ.app b)
    have h₂ := (BicatSquare.isNatural_changeSides
      (BicatSquare.idSides (W.tensorComparison (I.evalObj a.word) (I.evalObj b.word)).hom)
      (tensorIso (W.mapId (I.evalObj a.word)) (W.mapId (I.evalObj b.word)) ≪≫
        tensorId _ _).symm
      (W.toPseudofunctor.map₂Iso (tensorId (I.evalObj a.word) (I.evalObj b.word)) ≪≫
        W.mapId _).symm).inv_cells
    rw [← tensorComparisonNat_id_eq] at h₂
    have h₃ := BicatSquare.isNatural_changeSides
      (BicatSquare.idSides (W.tensorComparison (I.evalObj a.word) (I.evalObj b.word)).hom)
      (tensorId (W.obj (I.evalObj a.word)) (W.obj (I.evalObj b.word))).symm (Iso.refl _)
    have h₄ := (BicatSquare.IsNatural.trans h₁ h₂).trans h₃
    simp only [Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      Iso.refl_hom, Category.comp_id] at h₄
    erw [e, PrelaxFunctor.map₂_comp, Category.assoc]
    refine Eq.mp (congrArg (fun t => BicatSquare.IsNatural _ _ t _) ?_) h₄
    erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    erw [← tensor.map₂_comp]
    rfl
  unit := by
    have e : μ.app SymmetricMonoidalBicategoryData.unit = 𝟙 _ := by
      rw [app_eq_wordTensorId μ]; rfl
    erw [e, PrelaxFunctor.map₂_id, Category.id_comp]
    rw [postNormal_unitSquare]
    have hu : (SymmetricMonoidalTransformation.id (restrict I W)).unitSquare =
        BicatSquare.idSides W.unitComparison.hom := by
      ext
      simp [SymmetricMonoidalTransformationData.unitSquare, SymmetricMonoidalTransformation.id,
        SymmetricMonoidalTransformationData.id]
    rw [hu]
    change _ ▷ _ ≫ _ = _ ≫ W.unitComparison.hom ◁
      (W.mapId (SymmetricMonoidalBicategoryData.unit : M)).hom
    simp

/-- A modification to an identity followed by `W`. -/
def postNormalToId :
    SymmetricMonoidalModification (postNormal W h)
      (SymmetricMonoidalTransformation.id (restrict I W)) :=
  modificationOfFamily (isStructureCompatible_postToId W μ) fun {x y} f => by
    change BicatSquare.IsNatural _ _ _ _
    rw [postNormal_square]
    have e : ∀ (H : SymmetricMonoidalHomomorphism P.Free M) {a b : P.Free} (g : a ⟶ b),
        (SymmetricMonoidalTransformation.id H).square g = BicatSquare.idSides (H.map g) :=
      fun H _ _ g => Iso.ext (by simp [SymmetricMonoidalTransformation.id,
        SymmetricMonoidalTransformationData.id])
    have h₁ : BicatSquare.IsNatural _ _ _ _ := (isNaturalAt_iff _).2 (μ.naturality (ofHom f))
    rw [e] at h₁
    have h₂ := isNatural_mapPseudofunctor W.toPseudofunctor h₁
    erw [BicatSquare.mapPseudofunctor_idSides] at h₂
    have h₃ := h₂.trans (BicatSquare.isNatural_changeSides _ _ _).inv_cells
    have e' : (SymmetricMonoidalTransformation.id (restrict I W)).square (ofHom f) =
        BicatSquare.idSides (W.map (I.evalHom (ofHom f))) :=
      Iso.ext (by simp [SymmetricMonoidalTransformation.id,
        SymmetricMonoidalTransformationData.id])
    rw [e']
    exact h₃

end

section

variable {φ : ∀ x : P.Obj, I.obj x ⟶ J.obj x} {φ' : ∀ x : P.Obj, J.obj x ⟶ L.obj x}
  {φ'' : ∀ x : P.Obj, I.obj x ⟶ L.obj x}
  {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f)}
  {σ' : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ').SquareAt (ofHom f)}
  {σ'' : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ'').SquareAt (ofHom f)}
  {h : (evalComponents φ).IsNaturalAtGenerators σ}
  {h' : (evalComponents φ').IsNaturalAtGenerators σ'}
  {h'' : (evalComponents φ'').IsNaturalAtGenerators σ''}
  (μ : SymmetricMonoidalModification ((evalComponents φ'').transformation σ'' h'')
    (((evalComponents φ).transformation σ h).comp ((evalComponents φ').transformation σ' h')))

/-- The components of a modification to a composite are tensor products along words. -/
theorem app_eq_wordTensorComp :
    μ.app = fun a : P.Free => wordTensorComp (fun x => μ.app ⟨.of x⟩) a.word :=
  eq_of_isStructureCompatible (isStructureCompatible_app μ)
    (isStructureCompatible_wordTensorComp h h' h'' _) fun _ => rfl

/-- The images followed by the comparisons at composites are compatible with `Π` and `M`. -/
theorem isStructureCompatible_postToComp :
    IsStructureCompatible (postNormal W h'') ((postNormal W h).comp (postNormal W h'))
      fun a => W.map₂ (μ.app a) ≫ (W.mapComp _ _).hom where
  tensor a b := by
    have e : μ.app (tensorObj a b) = tensorHom₂ (μ.app a) (μ.app b) ≫ (tensorComp _ _ _ _).inv := by
      rw [app_eq_wordTensorComp μ]; rfl
    have h₁ := W.tensorComparisonNat_natural (μ.app a) (μ.app b)
    have h₂ := (BicatSquare.isNatural_changeSides
      (BicatSquare.comp (W.tensorComparisonNat (wordTensor φ a.word) (wordTensor φ b.word))
        (W.tensorComparisonNat (wordTensor φ' a.word) (wordTensor φ' b.word)))
      (tensorComp (W.map (wordTensor φ a.word)) (W.map (wordTensor φ b.word))
          (W.map (wordTensor φ' a.word)) (W.map (wordTensor φ' b.word)) ≪≫
        tensorIso (W.mapComp _ _).symm (W.mapComp _ _).symm)
      ((W.mapComp _ _).symm ≪≫ W.toPseudofunctor.map₂Iso (tensorComp (wordTensor φ a.word)
        (wordTensor φ b.word) (wordTensor φ' a.word) (wordTensor φ' b.word)))).inv_cells
    rw [← tensorComparisonNat_comp_eq] at h₂
    have h₃ := BicatSquare.isNatural_changeSides
      (BicatSquare.comp (W.tensorComparisonNat (wordTensor φ a.word) (wordTensor φ b.word))
        (W.tensorComparisonNat (wordTensor φ' a.word) (wordTensor φ' b.word)))
      (tensorComp (W.map (wordTensor φ a.word)) (W.map (wordTensor φ b.word))
          (W.map (wordTensor φ' a.word)) (W.map (wordTensor φ' b.word))) (Iso.refl _)
    have h₄ := (BicatSquare.IsNatural.trans h₁ h₂).trans h₃
    simp only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.refl_hom,
      Category.comp_id] at h₄
    erw [e, PrelaxFunctor.map₂_comp, Category.assoc]
    refine Eq.mp (congrArg (fun t => BicatSquare.IsNatural _ _ t _) ?_) h₄
    erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    erw [← tensor.map₂_comp]
    rfl
  unit := by
    have e : μ.app SymmetricMonoidalBicategoryData.unit = (λ_ (𝟙 _)).inv := by
      rw [app_eq_wordTensorComp μ]; rfl
    rw [e]
    change BicatSquare.IsNatural (postNormal W h'').unitSquare
      ((postNormalData W h).comp (postNormalData W h')).unitSquare _ _
    rw [SymmetricMonoidalTransformationData.comp_unitSquare]
    erw [postNormal_unitSquare]
    exact isNatural_unitorSquare_comp W.toPseudofunctor W.unitComparison.hom

/-- A modification to a composite followed by `W`. -/
def postNormalToComp :
    SymmetricMonoidalModification (postNormal W h'') ((postNormal W h).comp (postNormal W h')) :=
  modificationOfFamily (isStructureCompatible_postToComp W μ) fun {x y} f => by
    change BicatSquare.IsNatural _ _ _ _
    rw [postNormal_square]
    have e : ∀ {K : Type u₂} [Bicategory.{w₂, v₂} K] [SymmetricMonoidalBicategory K]
        {H H' H'' : SymmetricMonoidalHomomorphism P.Free K}
        (θ : SymmetricMonoidalTransformation H H') (θ' : SymmetricMonoidalTransformation H' H'')
        {a b : P.Free} (g : a ⟶ b),
        (θ.comp θ').square g = BicatSquare.comp (θ.square g) (θ'.square g) :=
      fun θ θ' _ _ g => BicatSquare.paste_symm (θ.naturality g) (θ'.naturality g)
    have e₁ : (((evalComponents φ).transformation σ h).comp
        ((evalComponents φ').transformation σ' h')).square (ofHom f) = BicatSquare.comp
          ((evalComponents φ).sentenceSquare σ (ofHom f))
          ((evalComponents φ').sentenceSquare σ' (ofHom f)) :=
      BicatSquare.paste_symm _ _
    have h₁ : BicatSquare.IsNatural _ _ _ _ := (isNaturalAt_iff _).2 (μ.naturality (ofHom f))
    rw [e₁] at h₁
    have h₂ := isNatural_mapPseudofunctor W.toPseudofunctor h₁
    erw [BicatSquare.mapPseudofunctor_comp] at h₂
    rw [e, postNormal_square, postNormal_square]
    exact h₂.trans (BicatSquare.isNatural_changeSides _ _ _).inv_cells

end

end Canon.SymmetricMonoidalPresentation.Free
