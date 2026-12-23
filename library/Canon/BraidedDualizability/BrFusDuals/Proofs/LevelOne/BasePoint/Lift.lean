/-
Linearity over a monoidal equivalence gives linearity over its target.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso

/-!
# Linear functors along a monoidal equivalence

A functor between two categories acted on by `W` that is linear over a monoidal equivalence
`U : X ⥤ W`, for the action of `X` restricted along `U`, is linear over `W`.

* `BraidedDualizability.LevelOne.nonempty_rightLinear_of_over`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] {M : Type u₄} [Category.{v₄} M]
  (U : X ⥤ W) [U.Monoidal] {V : Y ⥤ M}

/-- A tensor product of morphisms moved across the associator of a right action. -/
theorem tensorHom_actionAssoc {Z : Type*} [Category Z] [MonoidalRightAction W Z] (z : Z)
    {a a' b b' : W} (f : a ⟶ b) (f' : a' ⟶ b') :
    z ⊴ᵣ (f ⊗ₘ f') ≫ (αᵣ z b b').hom =
      (αᵣ z a a').hom ≫ (z ⊴ᵣ f) ⊵ᵣ a' ≫ (z ⊙ᵣ b) ⊴ᵣ f' := by
  have h := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 z) f f'
  simpa [MonoidalRightAction.actionHom_def] using h

section Right

variable [MonoidalRightAction W Y] [MonoidalRightAction W M]

variable (r : letI := Canon.restrictRightAction U Y; TensorCat.RightLinearOver U V)

/-- The given lineator at an image. -/
def overRightIso (y : Y) (x : X) : V.obj (y ⊙ᵣ U.obj x) ≅ V.obj y ⊙ᵣ U.obj x :=
  letI := Canon.restrictRightAction U Y
  r.iso y x

/-- The given lineator commutes with images of morphisms. -/
theorem overRightIso_naturality (y : Y) {x x' : X} (f : x ⟶ x') :
    (overRightIso U r y x).inv ≫ V.map (y ⊴ᵣ U.map f) =
      V.obj y ⊴ᵣ U.map f ≫ (overRightIso U r y x').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  let := Canon.restrictRightAction U Y
  exact r.naturality_right y f

/-- The given lineator is natural in the object acted on. -/
theorem overRightIso_naturality_left {y y' : Y} (g : y ⟶ y') (x : X) :
    (overRightIso U r y x).inv ≫ V.map (g ⊵ᵣ U.obj x) =
      V.map g ⊵ᵣ U.obj x ≫ (overRightIso U r y' x).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  let := Canon.restrictRightAction U Y
  exact r.naturality_left g x

/-- The given lineators of a tensor product are those of the factors. -/
theorem overRightIso_tensor (y : Y) (x x' : X) :
    (overRightIso U r y (x ⊗ x')).inv ≫
        V.map (y ⊴ᵣ δ U x x' ≫ (αᵣ y (U.obj x) (U.obj x')).hom) =
      V.obj y ⊴ᵣ δ U x x' ≫ (αᵣ (V.obj y) (U.obj x) (U.obj x')).hom ≫
        (overRightIso U r y x).inv ⊵ᵣ U.obj x' ≫
          (overRightIso U r (y ⊙ᵣ U.obj x) x').inv := by
  have h : (overRightIso U r y (x ⊗ x')).hom ≫ V.obj y ⊴ᵣ δ U x x' ≫
        (αᵣ (V.obj y) (U.obj x) (U.obj x')).hom =
      V.map (y ⊴ᵣ δ U x x' ≫ (αᵣ y (U.obj x) (U.obj x')).hom) ≫
        (overRightIso U r (y ⊙ᵣ U.obj x) x').hom ≫
          (overRightIso U r y x).hom ⊵ᵣ U.obj x' := by
    let := Canon.restrictRightAction U Y
    exact r.associativity y x x'
  rw [Iso.inv_comp_eq, reassoc_of% h]
  simp

variable [U.IsEquivalence]

/-- The lineator at `w` through a preimage of `w`. -/
noncomputable def liftRightIso (y : Y) (w : W) : V.obj y ⊙ᵣ w ≅ V.obj (y ⊙ᵣ w) :=
  (MonoidalRightAction.actionLeft W (V.obj y)).mapIso (U.objObjPreimageIso w).symm ≪≫
    (overRightIso U r y (U.objPreimage w)).symm ≪≫
      V.mapIso ((MonoidalRightAction.actionLeft W y).mapIso (U.objObjPreimageIso w))

/-- The lineator at `w`, spelt out. -/
theorem liftRightIso_hom (y : Y) (w : W) : (liftRightIso U r y w).hom =
    V.obj y ⊴ᵣ (U.objObjPreimageIso w).inv ≫ (overRightIso U r y (U.objPreimage w)).inv ≫
      V.map (y ⊴ᵣ (U.objObjPreimageIso w).hom) :=
  rfl

/-- The lineator is natural in the acting object. -/
theorem liftRightIso_naturality (y : Y) {w w' : W} (f : w ⟶ w') :
    V.obj y ⊴ᵣ f ≫ (liftRightIso U r y w').hom =
      (liftRightIso U r y w).hom ≫ V.map (y ⊴ᵣ f) := by
  let g := U.preimage ((U.objObjPreimageIso w).hom ≫ f ≫ (U.objObjPreimageIso w').inv)
  have hg : f ≫ (U.objObjPreimageIso w').inv = (U.objObjPreimageIso w).inv ≫ U.map g := by
    simp [g]
  have hg' : U.map g ≫ (U.objObjPreimageIso w').hom = (U.objObjPreimageIso w).hom ≫ f := by
    simp [g]
  have hr := (overRightIso_naturality U r y g).symm
  rw [liftRightIso_hom, liftRightIso_hom]
  simp only [Category.assoc]
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, hg,
    MonoidalRightAction.actionHomRight_comp_assoc, reassoc_of% hr, ← V.map_comp, ← V.map_comp,
    ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp, hg']

/-- The lineator at an image is the given one. -/
theorem liftRightIso_obj (y : Y) (x : X) :
    (liftRightIso U r y (U.obj x)).hom = (overRightIso U r y x).inv := by
  let g := U.preimageIso (U.objObjPreimageIso (U.obj x))
  have hg : (U.objObjPreimageIso (U.obj x)).hom = U.map g.hom := by simp [g]
  rw [liftRightIso_hom]
  rw [hg, overRightIso_naturality]
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, ← hg, Iso.inv_hom_id,
    MonoidalRightAction.actionHomRight_id, Category.id_comp]

/-- The lineators of a tensor product are those of the factors. -/
theorem liftRightIso_tensor (y : Y) (w w' : W) :
    (liftRightIso U r y (w ⊗ w')).hom ≫ V.map (αᵣ y w w').hom =
      (αᵣ (V.obj y) w w').hom ≫ (liftRightIso U r y w).hom ⊵ᵣ w' ≫
        (liftRightIso U r (y ⊙ᵣ w) w').hom := by
  let i := U.objObjPreimageIso w
  let i' := U.objObjPreimageIso w'
  let J : U.obj (U.objPreimage w ⊗ U.objPreimage w') ⟶ w ⊗ w' :=
    δ U (U.objPreimage w) (U.objPreimage w') ≫ (i.hom ⊗ₘ i'.hom)
  have h₁ := liftRightIso_naturality U r y J
  rw [liftRightIso_obj] at h₁
  have : IsIso J := inferInstance
  rw [← cancel_epi (V.obj y ⊴ᵣ J), reassoc_of% h₁]
  have hi : (V.obj y ⊴ᵣ i.hom) ≫ (liftRightIso U r y w).hom =
      (overRightIso U r y (U.objPreimage w)).inv ≫ V.map (y ⊴ᵣ i.hom) := by
    rw [liftRightIso_naturality, liftRightIso_obj]
  have hi' : V.obj (y ⊙ᵣ w) ⊴ᵣ i'.hom ≫ (liftRightIso U r (y ⊙ᵣ w) w').hom =
      (overRightIso U r (y ⊙ᵣ w) (U.objPreimage w')).inv ≫ V.map ((y ⊙ᵣ w) ⊴ᵣ i'.hom) := by
    rw [liftRightIso_naturality, liftRightIso_obj]
  simp only [J, MonoidalRightAction.actionHomRight_comp, Functor.map_comp, Category.assoc]
  rw [reassoc_of% (tensorHom_actionAssoc (V.obj y) i.hom i'.hom)]
  rw [← Functor.map_comp (f := y ⊴ᵣ (i.hom ⊗ₘ i'.hom)), tensorHom_actionAssoc y i.hom i'.hom]
  simp only [Functor.map_comp]
  have h := overRightIso_tensor U r y (U.objPreimage w) (U.objPreimage w')
  rw [Functor.map_comp] at h
  rw [reassoc_of% h, MonoidalRightAction.action_exchange_assoc, hi',
    ← MonoidalRightAction.comp_actionHomLeft_assoc, hi,
    MonoidalRightAction.comp_actionHomLeft_assoc,
    ← reassoc_of% (overRightIso_naturality_left U r (y ⊴ᵣ i.hom) (U.objPreimage w'))]

/-- The lineator at the unit is given by the unitors. -/
theorem liftRightIso_unit (y : Y) :
    (ρᵣ (V.obj y)).hom = (liftRightIso U r y (𝟙_ W)).hom ≫ V.map (ρᵣ y).hom := by
  have h₁ := liftRightIso_naturality U r y (η U)
  rw [liftRightIso_obj] at h₁
  rw [← cancel_epi (V.obj y ⊴ᵣ η U), reassoc_of% h₁]
  have h : (overRightIso U r y (𝟙_ X)).hom ≫ V.obj y ⊴ᵣ η U ≫ (ρᵣ (V.obj y)).hom =
      V.map (y ⊴ᵣ η U ≫ (ρᵣ y).hom) := by
    let := Canon.restrictRightAction U Y
    exact r.unitality y
  rw [← Functor.map_comp, ← h, Iso.inv_hom_id_assoc]

variable {U} in
include r in
/-- A functor linear over a monoidal equivalence is linear. -/
theorem nonempty_rightLinear_of_over : Nonempty (V.RightLinear W) := by
  refine ⟨Canon.rightLinearOfIso (liftRightIso U r)
    (fun y _ _ f => liftRightIso_naturality U r y f) (fun {y y'} g w => ?_)
    (liftRightIso_tensor U r) (liftRightIso_unit U r)⟩
  rw [liftRightIso_hom, liftRightIso_hom, ← MonoidalRightAction.action_exchange_assoc,
    ← reassoc_of% (overRightIso_naturality_left U r g (U.objPreimage w))]
  simp only [Category.assoc]
  rw [← V.map_comp, ← V.map_comp, MonoidalRightAction.action_exchange]

end Right

end BraidedDualizability.LevelOne
