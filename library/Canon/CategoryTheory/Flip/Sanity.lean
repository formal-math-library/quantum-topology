import Canon.CategoryTheory.Flip
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.PUnit
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Eq

open CategoryTheory

namespace FlipSanity

universe v u v₁ u₁ v₂ u₂ v₃ u₃

/-- The sign character of the group of order 2: the generator goes to `-1`. -/
def signChar : Multiplicative (ZMod 2) →* ℂ where
  toFun g := (-1 : ℂ) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul]
    rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem signChar_gen : signChar (Multiplicative.ofAdd 1) = -1 := by
  show (-1 : ℂ) ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val = -1
  rw [toAdd_ofAdd, show (1 : ZMod 2).val = 1 from rfl, pow_one]

/-- Scalar multiplication as a monoid map from `ℂ` to the endomorphisms of a module. -/
def scalarEnd (V : ModuleCat.{u} ℂ) : ℂ →* End V where
  toFun c := ModuleCat.ofHom (c • LinearMap.id)
  map_one' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show (1 : ℂ) • x = x
    exact one_smul _ _
  map_mul' c d := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show (c * d) • x = c • d • x
    exact mul_smul c d x

/-- The ground field with the trivial involution: the monoidal unit `I` of super vector spaces. -/
def unitObj : Action (ModuleCat.{u} ℂ) (Multiplicative (ZMod 2)) :=
  Action.trivial (Multiplicative (ZMod 2)) (ModuleCat.of ℂ (ULift.{u} ℂ))

/-- The automorphism `g = ofAdd 1` of the one object of `SingleObj (Multiplicative (ZMod 3))`. -/
def rotIso (x : SingleObj (Multiplicative (ZMod 3))) : x ≅ x where
  hom := (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3))
  inv := (Multiplicative.ofAdd (-1) : Multiplicative (ZMod 3))
  hom_inv_id := by
    show (Multiplicative.ofAdd (-1) * Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) = 1
    decide
  inv_hom_id := by
    show (Multiplicative.ofAdd 1 * Multiplicative.ofAdd (-1) : Multiplicative (ZMod 3)) = 1
    decide

/-- Super vector spaces: a complex vector space with a grading involution is a representation of
the group of order 2. A `Type (u + 1)` with hom-types in `Type u`: not a small category. -/
abbrev SVect : Type (u + 1) := Action (ModuleCat.{u} ℂ) (Multiplicative (ZMod 2))

/-- The odd line: `ℂ` with the generator acting by `-1`. -/
def sign : SVect.{u} where
  V := ModuleCat.of ℂ (ULift.{u} ℂ)
  ρ := (scalarEnd _).comp signChar

/-- The grading involution of a super vector space `X`, as an automorphism of `X` in `SVect`
(a morphism of representations because the group is commutative). -/
def svectTheta (X : SVect.{u}) : X ≅ X :=
  Action.mkIso (X.ρAut (Multiplicative.ofAdd 1)) fun h => by
    have e := congrArg X.ρ (mul_comm (Multiplicative.ofAdd (1 : ZMod 2)) h)
    rw [map_mul, map_mul] at e
    exact e

/-- The flip of super vector spaces (Example 2.38): the grading involution, natural by the
compatibility of morphisms of representations with the action. -/
def svectFlip : Flip SVect.{u} where
  θ := NatIso.ofComponents svectTheta fun φ => by
    apply Action.Hom.ext
    exact (φ.comm (Multiplicative.ofAdd 1)).symm

/-- The trivial flip `θ_Y = 𝟙 Y` (Example 2.39, on `Man`): a plain term, never an instance. -/
def trivialFlip (C : Type u) [Category.{v} C] : Flip C := ⟨Iso.refl (𝟭 C)⟩

/-- A small concrete category: the cyclic group of order 3 as a one-object category. -/
abbrev C3 : Type := SingleObj (Multiplicative (ZMod 3))

/-- A flip of order 3 on `C3`: the generator, natural because the group is commutative. -/
def rotFlip : Flip C3 where
  θ := NatIso.ofComponents rotIso fun f =>
    mul_comm (Multiplicative.ofAdd (1 : ZMod 3)) (f : Multiplicative (ZMod 3))

/-- The one-object category at the universes of `SVect`: a `Type (u + 1)` with hom-types in
`Type u`. -/
def Pt : Type (u + 1) := ULift.{u + 1} (Discrete PUnit.{u + 1})

instance : Category.{u} Pt.{u} := uliftCategory (Discrete PUnit.{u + 1})

/-- The unit functor `u` of Example 2.38, constant at the monoidal unit `I`. -/
def unitFunctor : Pt.{u} ⥤ SVect.{u} where
  obj _ := unitObj
  map _ := 𝟙 _

/-- Super vector spaces as a category with flip. -/
def svectCatFl : CatFl.{u, u + 1} := ⟨Cat.of SVect.{u}, svectFlip⟩

/-- The one-object category with its trivial flip. -/
def ptCatFl : CatFl.{u, u + 1} := ⟨Cat.of Pt.{u}, trivialFlip _⟩

/-- Complex vector spaces with the trivial flip. -/
def vectCatFl : CatFl.{u, u + 1} := ⟨Cat.of (ModuleCat.{u} ℂ), trivialFlip _⟩

theorem svectFlip_sign_apply (x : ULift.{u} ℂ) :
    (svectFlip.θ.hom.app sign.{u}).hom.hom x = -x := by
  show signChar (Multiplicative.ofAdd 1) • x = -x
  rw [signChar_gen, neg_smul, one_smul]

theorem svectFlip_sign_hom_ne : (svectFlip.θ.hom.app sign.{u}).hom ≠ 𝟙 sign.V := by
  intro h
  have e1 := svectFlip_sign_apply.{u} (ULift.up.{u} (1 : ℂ))
  have e2 : (svectFlip.θ.hom.app sign.{u}).hom.hom (ULift.up.{u} (1 : ℂ)) = ULift.up.{u} 1 :=
    (congrArg (fun f : sign.{u}.V ⟶ sign.V => f.hom (ULift.up.{u} (1 : ℂ))) h).trans rfl
  have h3 : (-1 : ℂ) = 1 := congrArg ULift.down (e1.symm.trans e2)
  norm_num at h3

/-- Example 2.38: on the sign line the flip of `SVect` is minus the identity, hence
not the identity. -/
theorem svectFlip_sign :
    (svectFlip.θ.hom.app sign.{u}).hom = -𝟙 sign.V ∧ svectFlip.θ.hom.app sign.{u} ≠ 𝟙 sign := by
  refine ⟨ModuleCat.hom_ext (LinearMap.ext fun x => ?_), fun h => ?_⟩
  · exact (svectFlip_sign_apply x).trans rfl
  · exact svectFlip_sign_hom_ne ((congrArg Action.Hom.hom h).trans rfl)

/-- T2: the flip `rotFlip` is not an involution: `θ ≫ θ ≠ 𝟙`. -/
theorem rotFlip_sq_ne :
    rotFlip.θ.hom.app (SingleObj.star _) ≫ rotFlip.θ.hom.app (SingleObj.star _) ≠
      𝟙 (SingleObj.star (Multiplicative (ZMod 3))) := by
  show (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) ≠ 1
  decide

/-- The flip `rotFlip` has order 3. -/
theorem rotFlip_cube :
    rotFlip.θ.hom.app (SingleObj.star _) ≫ rotFlip.θ.hom.app (SingleObj.star _) ≫
      rotFlip.θ.hom.app (SingleObj.star _) = 𝟙 (SingleObj.star (Multiplicative (ZMod 3))) := by
  show (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 :
    Multiplicative (ZMod 3)) = 1
  decide

/-- Over Mathlib's objects only: the one-object category of `ZMod 3` carries a flip of order
3 (its square is not the identity, its cube is), so a flip need not be an involution. -/
theorem exists_flip_order_three :
    ∃ θ : Flip (SingleObj (Multiplicative (ZMod 3))),
      θ.θ.hom.app (SingleObj.star _) ≫ θ.θ.hom.app (SingleObj.star _) ≠
          𝟙 (SingleObj.star (Multiplicative (ZMod 3))) ∧
        θ.θ.hom.app (SingleObj.star _) ≫ θ.θ.hom.app (SingleObj.star _) ≫
          θ.θ.hom.app (SingleObj.star _) = 𝟙 (SingleObj.star (Multiplicative (ZMod 3))) :=
  ⟨rotFlip, rotFlip_sq_ne, rotFlip_cube⟩

/-- Flips on `C` are the units of Mathlib's centre `CatCenter C = End (𝟭 C)`. -/
def flipEquivUnits (C : Type u) [Category.{v} C] : Flip C ≃ (CatCenter C)ˣ where
  toFun θ := (Aut.unitsEndEquivAut (𝟭 C)).symm θ.θ
  invFun a := ⟨Aut.unitsEndEquivAut (𝟭 C) a⟩
  left_inv := fun ⟨θ⟩ => congrArg Flip.mk ((Aut.unitsEndEquivAut (𝟭 C)).apply_symm_apply θ)
  right_inv a := (Aut.unitsEndEquivAut (𝟭 C)).symm_apply_apply a

/-- `flipEquivUnits` sends a flip to the unit whose value is `θ.hom`. -/
theorem flipEquivUnits_val (C : Type u) [Category.{v} C] (θ : Flip C) :
    ((flipEquivUnits C θ : (CatCenter C)ˣ) : CatCenter C) = θ.θ.hom := rfl

/-- A flip is natural. -/
theorem flip_naturality {C : Type u} [Category.{v} C] (θ : Flip C) {X Y : C} (f : X ⟶ Y) :
    f ≫ θ.θ.hom.app Y = θ.θ.hom.app X ≫ f :=
  θ.θ.hom.naturality f

/-- Each component of a flip is an isomorphism. -/
theorem flip_hom_inv {C : Type u} [Category.{v} C] (θ : Flip C) (Y : C) :
    θ.θ.hom.app Y ≫ θ.θ.inv.app Y = 𝟙 Y :=
  θ.θ.hom_inv_id_app Y

/-- The trivial flip is the identity at every object. -/
theorem trivialFlip_app (C : Type u) [Category.{v} C] (Y : C) :
    (trivialFlip C).θ.hom.app Y = 𝟙 Y := rfl

/-- Example 2.39, over Mathlib's objects only: every category carries a flip whose
component is the identity at every object. -/
theorem exists_trivial_flip (C : Type u) [Category.{v} C] :
    ∃ θ : Flip C, ∀ Y : C, θ.θ.hom.app Y = 𝟙 Y :=
  ⟨trivialFlip C, trivialFlip_app C⟩

/-- (Example 2.38) The unit functor preserves the flip, that is `θ_I = id_I`. -/
theorem unitFunctor_isFlipPreserving :
    unitFunctor.{u}.IsFlipPreserving (trivialFlip Pt.{u}) svectFlip := fun _ => by
  apply Action.Hom.ext
  rfl

/-- the forgetful functor from `SVect` to complex vector spaces with the trivial flip is not
flip-preserving (witness: the sign line, where `-1 ≠ 1`). -/
theorem forget_not_isFlipPreserving :
    ¬ (Action.forget (ModuleCat.{u} ℂ) (Multiplicative (ZMod 2))).IsFlipPreserving
      svectFlip (trivialFlip _) := fun h =>
  svectFlip_sign_hom_ne (h sign)

/-- Example 2.38, over Mathlib's objects only: super vector spaces carry an involutive flip
(the grading involution) that the forgetful functor to complex vector spaces with the identity
flip does not preserve, although both squares are the identity. -/
theorem exists_involutive_flip_forget_not_isFlipPreserving :
    ∃ θ : Flip (Action (ModuleCat.{u} ℂ) (Multiplicative (ZMod 2))),
      (∀ X, θ.θ.hom.app X ≫ θ.θ.hom.app X = 𝟙 X) ∧
        ¬ (Action.forget (ModuleCat.{u} ℂ) (Multiplicative (ZMod 2))).IsFlipPreserving θ
          ⟨Iso.refl _⟩ := by
  refine ⟨svectFlip, fun X => Action.Hom.ext ?_, forget_not_isFlipPreserving⟩
  show X.ρ (Multiplicative.ofAdd 1) ≫ X.ρ (Multiplicative.ofAdd 1) = 𝟙 X.V
  rw [← End.mul_def, ← map_mul]
  exact X.ρ.map_one

/-- The pointwise condition agrees with the whiskered one. -/
theorem isFlipPreserving_iff_whisker {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) (θC : Flip C) (θD : Flip D) :
    F.IsFlipPreserving θC θD ↔
      F.leftUnitor.inv ≫ Functor.whiskerRight θC.θ.hom F ≫ F.leftUnitor.hom =
        F.rightUnitor.inv ≫ Functor.whiskerLeft F θD.θ.hom ≫ F.rightUnitor.hom := by
  constructor
  · intro h
    ext Y
    simpa using h Y
  · intro h Y
    simpa using NatTrans.congr_app h Y

/-- Identity functors are flip-preserving. -/
theorem id_isFlipPreserving {C : Type u} [Category.{v} C] (θ : Flip C) :
    (𝟭 C).IsFlipPreserving θ θ := fun _ => rfl

/-- Composites of flip-preserving functors are flip-preserving. -/
theorem comp_isFlipPreserving {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ E} {θC : Flip C} {θD : Flip D}
    {θE : Flip E} (hF : F.IsFlipPreserving θC θD) (hG : G.IsFlipPreserving θD θE) :
    (F ⋙ G).IsFlipPreserving θC θE := fun Y => by
  simp only [Functor.comp_map, Functor.comp_obj]
  rw [hF Y, hG (F.obj Y)]

/-- The identity of `C3` preserves the order-3 flip. -/
theorem id_isFlipPreserving_rot : (𝟭 C3).IsFlipPreserving rotFlip rotFlip :=
  id_isFlipPreserving rotFlip

/-- The identity of `C3` does not carry the order-3 flip to the trivial flip. -/
theorem id_not_isFlipPreserving_rot : ¬ (𝟭 C3).IsFlipPreserving rotFlip (trivialFlip _) := by
  intro h
  have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) = 1 := h (SingleObj.star _)
  exact absurd h1 (by decide)

/-- Over Mathlib's objects only: the one-object category of `ZMod 3` carries a flip whose
cube is the identity, and its identity functor does not carry that flip to the identity flip. -/
theorem exists_flip_cube_id_not_isFlipPreserving :
    ∃ θ : Flip (SingleObj (Multiplicative (ZMod 3))),
      (∀ Y, θ.θ.hom.app Y ≫ θ.θ.hom.app Y ≫ θ.θ.hom.app Y = 𝟙 Y) ∧
        ¬ (𝟭 (SingleObj (Multiplicative (ZMod 3)))).IsFlipPreserving θ ⟨Iso.refl _⟩ :=
  ⟨rotFlip, fun _ => rotFlip_cube, id_not_isFlipPreserving_rot⟩

/-- Printed as automatic: the square of a 2-morphism commutes, by naturality of `N`
at `θ_y` and the two flip-preserving properties, as printed. -/
theorem catFl_square {X Y : CatFl.{v, u}} {F G : X ⟶ Y} (N : F ⟶ G) (y : X.cat) :
    N.hom.app y ≫ Y.flip.θ.hom.app (G.obj.obj y) =
      Y.flip.θ.hom.app (F.obj.obj y) ≫ N.hom.app y := by
  have hF : F.obj.map (X.flip.θ.hom.app y) = Y.flip.θ.hom.app (F.obj.obj y) := F.property y
  have hG : G.obj.map (X.flip.θ.hom.app y) = Y.flip.θ.hom.app (G.obj.obj y) := G.property y
  rw [← hF, ← hG]
  exact (N.hom.naturality (X.flip.θ.hom.app y)).symm

/-- The same square, by naturality of the flip of the target at `N_y`. -/
theorem catFl_square' {X Y : CatFl.{v, u}} {F G : X ⟶ Y} (N : F ⟶ G) (y : X.cat) :
    N.hom.app y ≫ Y.flip.θ.hom.app (G.obj.obj y) =
      Y.flip.θ.hom.app (F.obj.obj y) ≫ N.hom.app y :=
  Y.flip.θ.hom.naturality (N.hom.app y)

/-- Example 2.38: the flip of `svectCatFl` is not the trivial flip. -/
theorem svectCatFl_flip_ne : svectCatFl.{u}.flip ≠ trivialFlip _ := by
  intro h
  have h1 : svectFlip.θ.hom.app sign.{u} = 𝟙 sign :=
    congrArg (fun θ : Flip SVect.{u} => θ.θ.hom.app sign) h
  exact svectFlip_sign.2 h1

/-- Two flips on one category give two distinct objects of `CatFl`. -/
theorem two_flips :
    (⟨Cat.of C3, rotFlip⟩ : CatFl.{0, 0}) ≠ ⟨Cat.of C3, trivialFlip _⟩ := by
  intro h
  have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) = 1 :=
    congrArg (fun θ : Flip C3 => θ.θ.hom.app (SingleObj.star _)) (eq_of_heq (CatFl.mk.inj h).2)
  exact absurd h1 (by decide)

/-- The unit functor is a 1-morphism of `CatFl`. -/
theorem unit_oneCell : ∃ f : ptCatFl.{u} ⟶ svectCatFl.{u}, f.obj = unitFunctor :=
  ⟨⟨unitFunctor, unitFunctor_isFlipPreserving⟩, rfl⟩

/-- The forgetful functor from `SVect` to vector spaces with the trivial flip is no
1-morphism of `CatFl`. -/
theorem forget_not_oneCell :
    ¬ ∃ f : svectCatFl.{u} ⟶ vectCatFl.{u}, f.obj = Action.forget _ _ := by
  rintro ⟨⟨F, hF⟩, hF'⟩
  change F = _ at hF'
  subst hF'
  exact forget_not_isFlipPreserving hF

/-- `CatFl` is a strict bicategory. -/
example : Bicategory.Strict CatFl.{v, u} := inferInstance

end FlipSanity
