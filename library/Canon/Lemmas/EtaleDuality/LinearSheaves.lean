import Canon.Lemmas.EtaleDuality.Tensor.Basic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.InverseImage

/-!
# Étale sheaves of linear combinations of maps

For an affine étale scheme `W` over a scheme `X`, the linear combinations of the maps to `W` form an
étale sheaf on `X`. The maps from this sheaf to an étale sheaf are the sections over `W`. Its tensor
product with an étale sheaf is the restriction of the sheaf to `W`, extended by zero.

## Main definitions and results

* `EtaleDuality.linearSheaf κ X`: the sheaves of linear combinations.
* `EtaleDuality.bijective_linearSection`: the maps from these sheaves.
* `EtaleDuality.linearTensorIso`: the tensor products with these sheaves.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open WebsterWilliamson

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory

variable (κ : Type) (X : Scheme.{0}) [CommRing κ]

/-- The restriction of étale sheaves to the affine étale schemes. -/
abbrev toAffine : EtaleSheaf κ X ⥤ Sheaf (AffineEtale.topology X) (ModuleCat.{0} κ) :=
  (AffineEtale.Spec X).sheafPushforwardContinuous (ModuleCat.{0} κ) (AffineEtale.topology X)
    X.smallEtaleTopology

/-- The presheaves of the linear combinations of the maps to affine étale schemes. -/
abbrev linearPresheaf : X.AffineEtale ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{0} κ :=
  AffineEtale.Spec X ⋙ yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free κ)

/-- The étale sheaves of the linear combinations of the maps to affine étale schemes. -/
abbrev linearSheaf : X.AffineEtale ⥤ EtaleSheaf κ X :=
  linearPresheaf κ X ⋙ presheafToSheaf _ _

/-- The restriction to the affine étale schemes commutes with sheafification. -/
def sheafifyAffineIso : (Functor.whiskeringLeft _ _ _).obj (AffineEtale.Spec X).op ⋙
      presheafToSheaf (AffineEtale.topology X) (ModuleCat.{0} κ) ≅
    presheafToSheaf X.smallEtaleTopology _ ⋙ toAffine κ X :=
  have (P : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} κ) :
      (AffineEtale.Spec X).op.HasPointwiseRightKanExtension P := fun Y ↦
    have : HasLimitsOfShape (StructuredArrow Y (AffineEtale.Spec X).op) (ModuleCat.{0} κ) :=
      hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
    inferInstance
  (AffineEtale.Spec X).pushforwardContinuousSheafificationCompatibility _ _ _

variable {X}

/-- The section of the sheaf of the linear combinations of the maps to `W` given by the identity. -/
def linearSection (W : X.AffineEtale) :
    ((toAffine κ X).obj ((linearSheaf κ X).obj W)).obj.obj (op W) :=
  (toSheafify X.smallEtaleTopology ((linearPresheaf κ X).obj W)).app
    (op ((AffineEtale.Spec X).obj W)) (ModuleCat.freeMk (𝟙 ((AffineEtale.Spec X).obj W)))

variable {κ}

/-- The maps from the sheaf of the linear combinations of the maps to `W` are the sections over
`W`. -/
theorem bijective_linearSection (W : X.AffineEtale) (F : EtaleSheaf κ X) :
    Function.Bijective fun f : (linearSheaf κ X).obj W ⟶ F ↦
      ((toAffine κ X).map f).hom.app (op W) (linearSection κ W) :=
  (bijective_freeYoneda F.obj).comp ((X.smallEtaleTopology.W_toSheafify _ F.obj F.property).comp
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology _).homEquiv.bijective)

theorem map_linearSection {W W' : X.AffineEtale} (a : W ⟶ W') :
    ((toAffine κ X).obj ((linearSheaf κ X).obj W')).obj.map a.op (linearSection κ W') =
      ((toAffine κ X).map ((linearSheaf κ X).map a)).hom.app (op W) (linearSection κ W) := by
  let b := (AffineEtale.Spec X).map a
  let t (W) := toSheafify X.smallEtaleTopology ((linearPresheaf κ X).obj W)
  exact congr($((t W').naturality b.op) (ModuleCat.freeMk (𝟙 _))).symm.trans
    ((congrArg ((t W').app _) (map_freeMk_id b)).trans
      congr(($(toSheafify_naturality X.smallEtaleTopology ((linearPresheaf κ X).map a))).app _
        (ModuleCat.freeMk (𝟙 _))))

/-- The tensor products of the sheaves of presheaves with a sheaf. -/
def sheafifyTensorIso (F : EtaleSheaf κ X) : presheafToSheaf _ _ ⋙ tensorRight F ≅
    tensorRight F.obj ⋙ presheafToSheaf _ _ :=
  Functor.isoWhiskerLeft (presheafToSheaf _ _) ((tensoringRight _).mapIso
      ((asIso (sheafificationAdjunction X.smallEtaleTopology _).counit).app F).symm) ≪≫
    Functor.Monoidal.commTensorRight (presheafToSheaf _ _) F.obj

instance linear_tensorRight (F : EtaleSheaf κ X) : (tensorRight F).Linear κ := by
  have : (tensorRight F.obj).Linear κ := ⟨fun f r ↦ by
    ext Y : 2
    exact MonoidalLinear.smul_whiskerRight _ _ _⟩
  let J := X.smallEtaleTopology
  have : (sheafToPresheaf J (ModuleCat.{0} κ)).Linear κ := ⟨fun _ _ ↦ rfl⟩
  have : (presheafToSheaf J (ModuleCat.{0} κ)).Linear κ :=
    linear_leftAdjoint (sheafificationAdjunction J _)
  exact Functor.linear_of_iso (F := sheafToPresheaf _ _ ⋙ tensorRight F.obj ⋙ presheafToSheaf _ _) κ
    (Functor.isoWhiskerLeft (sheafToPresheaf _ _) (sheafifyTensorIso F).symm ≪≫
      Functor.isoWhiskerRight (asIso (sheafificationAdjunction _ _).counit) (tensorRight F))

/-- The tensor product of a sheaf with the linear combinations of the maps to `W` is the restriction
of the sheaf to `W`, extended by zero. -/
def linearTensorIso (F : EtaleSheaf κ X) : linearSheaf κ X ⋙ tensorRight F ⋙ toAffine κ X ≅
    (extendedRestriction (AffineEtale.topology X) κ).flip.obj ((toAffine κ X).obj F) :=
  let U := AffineEtale.Spec X
  let F' := U.op ⋙ F.obj
  Functor.isoWhiskerLeft (linearPresheaf κ X)
      (Functor.isoWhiskerRight (sheafifyTensorIso F) (toAffine κ X)) ≪≫
    Functor.isoWhiskerLeft (linearPresheaf κ X ⋙ tensorRight F.obj) (sheafifyAffineIso κ X).symm ≪≫
    NatIso.ofComponents
      (fun W ↦ (presheafToSheaf _ _).mapIso (whiskerRightIso (freeMapsIso κ U W).symm F'))
      fun f ↦ ((presheafToSheaf _ _).map_comp _ _).symm.trans ((congrArg (presheafToSheaf _ _).map
        (((comp_whiskerRight _ _ F').symm.trans (congrArg (· ▷ F') ((Iso.comp_inv_eq _).2
          ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2
            (map_comp_freeMapsIso κ U f))).symm))).trans (comp_whiskerRight _ _ _))).trans
              ((presheafToSheaf _ _).map_comp _ _))

end EtaleDuality
