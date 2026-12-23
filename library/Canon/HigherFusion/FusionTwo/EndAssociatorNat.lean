import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.HigherFusion.FusionTwo.ModuleAssociator
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.AssociatorSingle

/-!
# Naturality of the associativity of composition of module 2-functors

The module transformations `(EF)G → E(FG)` with identity components are natural in `E`, `F` and
`G` up to invertible module modifications.

## Main definitions

* `HigherFusion.ModuleTwoFunctor.postPostIso`, `HigherFusion.ModuleTwoFunctor.postPreIso`,
  `HigherFusion.ModuleTwoFunctor.prePreIso`: naturality in one of the three functors.
* `HigherFusion.ModuleTwoFunctor.assocNatIso`: naturality in all three.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q}

/-- The associativity transformations are natural in the first functor. -/
def postPostIso {E E' : ModuleTwoFunctor A B} (σ : E ⟶ E') (F : ModuleTwoFunctor B D)
    (G : ModuleTwoFunctor D R) :
    postTransformation (postTransformation σ F) G ≫
        (assocTransformation E' F G : (E'.comp F).comp G ⟶ E'.comp (F.comp G)) ≅
      (assocTransformation E F G : (E.comp F).comp G ⟶ E.comp (F.comp G)) ≫
        postTransformation σ (F.comp G) :=
  isoMk (assocTransPostPost σ.trans F.toPseudofunctor G.toPseudofunctor)
    fun c m => by
      rw [comp_comparison_hom, comp_comparison_hom]
      exact ChangeComparison.core_natural (postComparison (σ.postWhisker F) G c m)
        (postComparison σ (F.comp G) c m) (assocχIso E F G c m) (assocχIso E' F G c m)
        (R.actIdIso c _) (R.actIdIso c _) _ _ (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)) _ _
        (R.toActionData.mergeRight_id_left c _) (R.toActionData.mergeRight_id_right c _)
        (R.toActionData.map₂_comp_inv_actHomIso c (ρ_ _).hom (λ_ _))
        (postComparison_bracketing σ F G c m)

/-- The associativity transformations are natural in the middle functor. -/
def postPreIso (E : ModuleTwoFunctor A B) {F F' : ModuleTwoFunctor B D} (τ : F ⟶ F')
    (G : ModuleTwoFunctor D R) :
    postTransformation (preTransformation E τ) G ≫
        (assocTransformation E F' G : (E.comp F').comp G ⟶ E.comp (F'.comp G)) ≅
      (assocTransformation E F G : (E.comp F).comp G ⟶ E.comp (F.comp G)) ≫
        preTransformation E (postTransformation τ G) :=
  isoMk (assocTransPostPre E.toPseudofunctor τ.trans G.toPseudofunctor) fun c m => by
    rw [comp_comparison_hom, comp_comparison_hom]
    exact ChangeComparison.core_natural
      (postComparison (Transformation.preWhisker E τ) G c m)
      (preComparison E (τ.postWhisker G) c m) (assocχIso E F G c m) (assocχIso E F' G c m)
      (R.actIdIso c _) (R.actIdIso c _) _ _ (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)) _ _
      (R.toActionData.mergeRight_id_left c _) (R.toActionData.mergeRight_id_right c _)
      (R.toActionData.map₂_comp_inv_actHomIso c (ρ_ _).hom (λ_ _))
      (prePostComparison_bracketing E τ G c m)

/-- The associativity transformations are natural in the last functor. -/
def prePreIso (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D)
    {G G' : ModuleTwoFunctor D R} (υ : G ⟶ G') :
    preTransformation (E.comp F) υ ≫
        (assocTransformation E F G' : (E.comp F).comp G' ⟶ E.comp (F.comp G')) ≅
      (assocTransformation E F G : (E.comp F).comp G ⟶ E.comp (F.comp G)) ≫
        preTransformation E (preTransformation F υ) :=
  isoMk (assocTransPrePre E.toPseudofunctor F.toPseudofunctor υ.trans) fun c m => by
    rw [comp_comparison_hom, comp_comparison_hom]
    exact ChangeComparison.core_natural (preComparison (E.comp F) υ c m)
      (preComparison E (Transformation.preWhisker F υ) c m) (assocχIso E F G c m)
      (assocχIso E F G' c m) (R.actIdIso c _) (R.actIdIso c _) _ _
      (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)) _ _
      (R.toActionData.mergeRight_id_left c _) (R.toActionData.mergeRight_id_right c _)
      (R.toActionData.map₂_comp_inv_actHomIso c (ρ_ _).hom (λ_ _))
      (preComparison_bracketing E F υ c m)

variable {E E' : ModuleTwoFunctor A B} {F F' : ModuleTwoFunctor B D} {G G' : ModuleTwoFunctor D R}

/-- The naturality in all three functors, assembled from the naturality in each. -/
def assocNatComposite (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') :
    hcompTransformation (hcompTransformation σ τ) υ ≫
        (assocTransformation E' F' G' : (E'.comp F').comp G' ⟶ E'.comp (F'.comp G')) ≅
      (assocTransformation E F G : (E.comp F).comp G ⟶ E.comp (F.comp G)) ≫
        hcompTransformation σ (hcompTransformation τ υ) :=
  whiskerRightIso (whiskerRightIso (postWhiskerCompIso _ _ G) _ ≪≫ α_ _ _ _) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (prePreIso E' F' υ) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (postPreIso E' τ G) _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (postPostIso σ F G) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (preWhiskerCompIso E' _ _).symm)

/-- The component of the assembled naturality is that of the naturality of the transformations
`(EF)G ⟶ E(FG)` of pseudofunctors. -/
theorem assocNatComposite_app (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') (m : M) :
    (assocNatComposite σ τ υ).hom.1.as.app m =
      (assocTransNatApp σ.trans τ.trans υ.trans m).hom := by
  let a := G.map (F.map (σ.trans.app m))
  let b := G.map (τ.trans.app (E'.obj m))
  let d := υ.trans.app (F'.obj (E'.obj m))
  change ((G.mapComp (F.map (σ.trans.app m)) (τ.trans.app (E'.obj m))).hom ▷ d ≫
        (α_ a b d).hom) ▷ 𝟙 _ ≫ (α_ a (b ≫ d) (𝟙 _)).hom ≫
      a ◁ ((α_ b d (𝟙 _)).hom ≫ b ◁ ((ρ_ d).hom ≫ (λ_ d).inv) ≫ (α_ b (𝟙 _) d).inv ≫
        ((ρ_ b).hom ≫ (λ_ b).inv) ▷ d ≫ (α_ (𝟙 _) b d).hom) ≫
      (α_ a (𝟙 _) (b ≫ d)).inv ≫ ((ρ_ a).hom ≫ (λ_ a).inv) ▷ (b ≫ d) ≫
      (α_ (𝟙 _) a (b ≫ d)).hom ≫ 𝟙 _ ◁ a ◁ 𝟙 (b ≫ d) =
    (ρ_ (G.map (F.map (σ.trans.app m) ≫ τ.trans.app (E'.obj m)) ≫ d)).hom ≫
      (G.mapComp (F.map (σ.trans.app m)) (τ.trans.app (E'.obj m))).hom ▷ d ≫
      (α_ a b d).hom ≫ (λ_ (a ≫ b ≫ d)).inv
  bicategory

/-- The associativity transformations are natural in the three module 2-functors. -/
def assocNatIso (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') :
    hcompTransformation (hcompTransformation σ τ) υ ≫
        (assocTransformation E' F' G' : (E'.comp F').comp G' ⟶ E'.comp (F'.comp G')) ≅
      (assocTransformation E F G : (E.comp F).comp G ⟶ E.comp (F.comp G)) ≫
        hcompTransformation σ (hcompTransformation τ υ) :=
  isoMk (assocTransNat σ.trans τ.trans υ.trans) (by
    have e : (assocNatComposite σ τ υ).hom.1 = (assocTransNat σ.trans τ.trans υ.trans).hom :=
      Pseudofunctor.StrongTrans.homCategory.ext fun m => assocNatComposite_app σ τ υ m
    intro c m
    exact e ▸ (assocNatComposite σ τ υ).hom.2 c m)

end HigherFusion.ModuleTwoFunctor
