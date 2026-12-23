import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.HigherFusion.FusionTwo.ModuleWhiskering
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Tensor
import Canon.Lemmas.HigherFusion.FusionTwo.Module.InterchangeModification
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerModifications

/-!
# Composition of module 2-functors as a pseudofunctor

The horizontal composites of module transformations and of module modifications make the
composition of linear module 2-functors a pseudofunctor `End_C(M) × End_C(M) ⥤ᵖ End_C(M)`.

## Main definitions

* `HigherFusion.ModuleTwoFunctor.hcompTransformation`,
  `HigherFusion.ModuleTwoFunctor.hcompModification`: horizontal composites.
* `HigherFusion.LinearModuleEnd.tensor`: composition as a pseudofunctor.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]

namespace ModuleTwoFunctor

variable {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {F F' F'' : ModuleTwoFunctor A B} {G G' G'' : ModuleTwoFunctor B D}

/-- The comparison of a composite module transformation, as a pasting. -/
theorem comp_comparison_hom (θ : F ⟶ F') (φ : F' ⟶ F'') (c : C) (m : M) :
    ((θ ≫ φ).comparison c m).hom =
      (pasteNat (θ.comparison c m) (φ.comparison c m)).hom ≫
        (B.mergeRight c (θ.trans.app m) (φ.trans.app m)).hom ▷ F''.χApp c m := by
  simp [comp_comparison, Transformation.compComparison, pasteNat, ActionData.mergeRight]
  rfl

/-- The image of a module transformation, as a 1-morphism of module 2-functors. -/
abbrev postTransformation (θ : F ⟶ F') (G : ModuleTwoFunctor B D) : F.comp G ⟶ F'.comp G :=
  θ.postWhisker G

/-- The restriction of a module transformation, as a 1-morphism of module 2-functors. -/
abbrev preTransformation (F : ModuleTwoFunctor A B) (φ : G ⟶ G') : F.comp G ⟶ F.comp G' :=
  Transformation.preWhisker F φ

/-- The image of a module modification under a module 2-functor. -/
def postModification {θ θ' : F ⟶ F'} (Γ : θ ⟶ θ') (G : ModuleTwoFunctor B D) :
    postTransformation θ G ⟶ postTransformation θ' G :=
  ⟨postHom₂ Γ.1 G.toPseudofunctor, postWhisker_mem Γ.2 G⟩

/-- The restriction of a module modification along a module 2-functor. -/
def preModification (F : ModuleTwoFunctor A B) {θ θ' : G ⟶ G'} (Δ : θ ⟶ θ') :
    preTransformation F θ ⟶ preTransformation F θ' :=
  ⟨preHom₂ F.toPseudofunctor Δ.1, preWhisker_mem F Δ.2⟩

/-- The horizontal composite `θG ≫ F'φ` of two module transformations. -/
def hcompTransformation (θ : F ⟶ F') (φ : G ⟶ G') : F.comp G ⟶ F'.comp G' :=
  postTransformation θ G ≫ preTransformation F' φ

/-- The horizontal composite of two module modifications. -/
def hcompModification {θ θ' : F ⟶ F'} {φ φ' : G ⟶ G'} (Γ : θ ⟶ θ') (Δ : φ ⟶ φ') :
    hcompTransformation θ φ ⟶ hcompTransformation θ' φ' :=
  postModification Γ G ▷ _ ≫ _ ◁ preModification F' Δ

/-- Restricting an identity transformation gives an identity transformation. -/
def preWhiskerIdIso (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) :
    preTransformation F (𝟙 G) ≅ 𝟙 (F.comp G) :=
  isoMk (preWhiskerId F.toPseudofunctor G.toPseudofunctor) fun c m => by
    change compχApp F G c m ◁ 𝟙 (𝟙 _) ≫ (idComparison (F.comp G) c m).hom =
      (preComparison F (𝟙 G : G ⟶ G) c m).hom ≫
        D.act.map₂ (𝟙 (𝟙 c ×ₘ 𝟙 (G.obj (F.obj m)))) ▷ compχApp F G c m
    rw [preWhiskerId_mem, D.act.map₂_id, id_whiskerRight, whiskerLeft_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The image of an identity transformation is an identity transformation. -/
def postWhiskerIdIso (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) :
    postTransformation (𝟙 F) G ≅ 𝟙 (F.comp G) :=
  isoMk (postWhiskerId F.toPseudofunctor G.toPseudofunctor) fun c m =>
    (postWhiskerId_mem F G c m).trans rfl

/-- Restriction respects composites of module transformations. -/
def preWhiskerCompIso (F : ModuleTwoFunctor A B) (φ : G ⟶ G') (φ' : G' ⟶ G'') :
    preTransformation F (φ ≫ φ') ≅ preTransformation F φ ≫ preTransformation F φ' :=
  isoMk (preWhiskerComp F.toPseudofunctor φ.trans φ'.trans) fun c m => by
    change compχApp F G c m ◁ 𝟙 _ ≫ _ =
      (preComparison F (φ ≫ φ') c m).hom ≫
        D.act.map₂ (𝟙 (𝟙 c ×ₘ (φ.trans.app (F.obj m) ≫ φ'.trans.app (F.obj m)))) ▷
          compχApp F G'' c m
    rw [preWhiskerComp_mem, D.act.map₂_id, id_whiskerRight, whiskerLeft_id, comp_comparison_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Images respect composites of module transformations. -/
def postWhiskerCompIso (θ : F ⟶ F') (θ' : F' ⟶ F'') (G : ModuleTwoFunctor B D) :
    postTransformation (θ ≫ θ') G ≅ postTransformation θ G ≫ postTransformation θ' G :=
  isoMk (postWhiskerComp θ.trans θ'.trans G.toPseudofunctor) fun c m => by
    rw [comp_comparison_hom]
    exact postWhiskerComp_mem θ θ' G c m

/-- The two horizontal composites of module transformations are isomorphic. -/
def interchangeIso (θ : F ⟶ F') (φ : G ⟶ G') :
    postTransformation θ G ≫ preTransformation F' φ ≅
      preTransformation F φ ≫ postTransformation θ G' :=
  isoMk (interchange θ.trans φ.trans) fun c m => by
    rw [comp_comparison_hom, comp_comparison_hom]
    exact interchange_mem θ φ c m

/-- The horizontal composite of identity transformations is the identity. -/
def hcompIdIso (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) :
    hcompTransformation (𝟙 F) (𝟙 G) ≅ 𝟙 (F.comp G) :=
  whiskerLeftIso _ (preWhiskerIdIso F G) ≪≫ ρ_ _ ≪≫ postWhiskerIdIso F G

/-- Horizontal composition respects composites of module transformations. -/
def hcompCompIso (θ : F ⟶ F') (θ' : F' ⟶ F'') (φ : G ⟶ G') (φ' : G' ⟶ G'') :
    hcompTransformation (θ ≫ θ') (φ ≫ φ') ≅
      hcompTransformation θ φ ≫ hcompTransformation θ' φ' :=
  whiskerRightIso (postWhiskerCompIso θ θ' G) _ ≪≫
    whiskerLeftIso _ (preWhiskerCompIso F'' φ φ') ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (interchangeIso θ' φ) _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm

end ModuleTwoFunctor

namespace LinearModuleEnd

open ModuleTwoFunctor

variable (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- Composition of linear module 2-functors, in diagrammatic order, as a pseudofunctor
`End_C(M) × End_C(M) ⥤ᵖ End_C(M)`: on a pair of transformations and of modifications it is the
horizontal composite.

Convention: `(F, G)` goes to `F` followed by `G`, so `(θ, φ) : (F, G) → (F', G')` goes to `θG` followed by `F'φ`.
See more: Décoppet, Finite semisimple module 2-categories, §2.1 (composition of module 2-functors)
Original citation: Gurski, Coherence in three-dimensional category theory.
See more: Johnson and Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 11.3.2 and Proposition
11.4.9 (composition pseudofunctor) -/
def tensor : LinearModuleEnd k A × LinearModuleEnd k A ⥤ᵖ LinearModuleEnd k A where
  obj X := ⟨X.1.1.comp X.2.1, isLinear_comp k X.1.2 X.2.2⟩
  map f := InducedBicategory.mkHom (hcompTransformation f.1.hom f.2.hom)
  map₂ η := InducedBicategory.mkHom₂ (hcompModification η.1.hom η.2.hom)
  map₂_id f := InducedBicategory.hom₂_ext
    (Subtype.ext (hcompHom₂_id f.1.hom.trans f.2.hom.trans))
  map₂_comp η θ := InducedBicategory.hom₂_ext
    (Subtype.ext (hcompHom₂_comp η.1.hom.1 θ.1.hom.1 η.2.hom.1 θ.2.hom.1))
  mapId X := InducedBicategory.isoMk (hcompIdIso X.1.1 X.2.1)
  mapComp f g := InducedBicategory.isoMk (hcompCompIso f.1.hom g.1.hom f.2.hom g.2.hom)
  map₂_whisker_left f _ _ η := by
    refine InducedBicategory.hom₂_ext (Subtype.ext ?_)
    have h := hcompHom₂_whisker_left f.1.hom.trans f.2.hom.trans η.1.hom.1 η.2.hom.1
    rw [← Iso.eq_comp_inv, Category.assoc] at h
    exact h
  map₂_whisker_right η h := by
    refine InducedBicategory.hom₂_ext (Subtype.ext ?_)
    have h' := hcompHom₂_whisker_right η.1.hom.1 η.2.hom.1 h.1.hom.trans h.2.hom.trans
    rw [← Iso.eq_comp_inv, Category.assoc] at h'
    exact h'
  map₂_associator f g h := by
    refine InducedBicategory.hom₂_ext (Subtype.ext ?_)
    exact (compBifunctor M M M).map₂_associator (f.1.hom.trans ×ₘ f.2.hom.trans)
      (g.1.hom.trans ×ₘ g.2.hom.trans) (h.1.hom.trans ×ₘ h.2.hom.trans)
  map₂_left_unitor f := InducedBicategory.hom₂_ext
    (Subtype.ext (hcompHom₂_leftUnitor f.1.hom.trans f.2.hom.trans))
  map₂_right_unitor f := InducedBicategory.hom₂_ext
    (Subtype.ext (hcompHom₂_rightUnitor f.1.hom.trans f.2.hom.trans))

end LinearModuleEnd

end HigherFusion
