/-
The bimodule of two local modules and its half-braiding.
-/
import Canon.Lemmas.DefectTQFT.Walls.CentralLift
import Canon.TensorCat.LocalModule.Braided

/-!
# The dolphin half-braiding of two local modules

A local module `N` over `A` and a local module `K` over `B` give an `A`–`B`-bimodule `N ⊗ K`;
the braiding on `N` and the inverse braiding on `K` give it a half-braiding in the ambient
category, which commutes with the two actions and is local for both algebras.

* `DefectTQFT.Walls.dolBimod`, `DefectTQFT.Walls.dolObj`: the bimodule and the central object.
* `DefectTQFT.Walls.isCentralAction_dol`: the conditions of `DefectTQFT.Walls.IsCentralAction`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- The comparison of the inverse liftings of two objects with that of their product. -/
def revLiftμ (X Y : E) : revLift X ⊗ revLift Y ⟶ revLift (X ⊗ Y) where
  f := 𝟙 (X ⊗ Y)
  comm U := by
    have hl : 𝟙 (X ⊗ Y) ▷ U ≫ (β_ U (X ⊗ Y)).inv = (β_ U (X ⊗ Y)).inv := by simp
    have hr : (X ⊗ Y) ◁ 𝟙 U = 𝟙 _ := whiskerLeft_id _ _
    change 𝟙 (X ⊗ Y) ▷ U ≫ (β_ U (X ⊗ Y)).inv =
      ((α_ X Y U).hom ≫ X ◁ (β_ U Y).inv ≫ (α_ X U Y).inv ≫ (β_ U X).inv ▷ Y ≫
        (α_ U X Y).hom) ≫ U ◁ 𝟙 (X ⊗ Y)
    rw [hl, braiding_tensor_right_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The inverse lifting of a morphism. -/
def revLiftMap {X Y : E} (f : X ⟶ Y) : revLift X ⟶ revLift Y where
  f := f
  comm U := BraidedCategory.braiding_inv_naturality_left f U

variable {A B : E} [MonObj A] [MonObj B]

/-- The action on a local module as a morphism of the centre, with the braiding. -/
def actPos (N : LocalMod A) :
    (Center.ofBraided E).obj N.X ⊗ (Center.ofBraided E).obj A ⟶ (Center.ofBraided E).obj N.X :=
  Functor.LaxMonoidal.μ (Center.ofBraided E) N.X A ≫ (Center.ofBraided E).map N.act

/-- The underlying morphism of the action in the centre is the action. -/
theorem actPos_f (N : LocalMod A) : (actPos N).f = N.act := Category.id_comp _

/-- The action on a local module as a morphism of the centre, with the inverse braiding. -/
def actNeg (K : LocalMod B) : revLift K.X ⊗ revLift B ⟶ revLift K.X :=
  revLiftμ K.X B ≫ revLiftMap K.act

/-- The underlying morphism of the action in the centre is the action. -/
theorem actNeg_f (K : LocalMod B) : (actNeg K).f = K.act := Category.id_comp _

/-- The central object of two local modules. -/
def dolObj (N : LocalMod A) (K : LocalMod B) : Center E :=
  (Center.ofBraided E).obj N.X ⊗ revLift K.X

/-- The left action of `A` on the product of two local modules. -/
abbrev dolL (N : LocalMod A) (K : LocalMod B) : A ⊗ (N.X ⊗ K.X) ⟶ N.X ⊗ K.X :=
  (α_ A N.X K.X).inv ≫ ((β_ A N.X).hom ≫ N.act) ▷ K.X

/-- The right action of `B` on the product of two local modules. -/
abbrev dolR (N : LocalMod A) (K : LocalMod B) : (N.X ⊗ K.X) ⊗ B ⟶ N.X ⊗ K.X :=
  (α_ N.X K.X B).hom ≫ N.X ◁ K.act

/-- The half-braiding of the product of two local modules. -/
abbrev dolHB (N : LocalMod A) (K : LocalMod B) : HalfBraiding (N.X ⊗ K.X) :=
  (dolObj N K).2

/-- The half-braiding of the product of two local modules commutes with the two actions and is
local for both algebras. -/
theorem isCentralAction_dol (N : LocalMod A) (K : LocalMod B) :
    IsCentralAction (dolL N K) (dolR N K) (dolHB N K) where
  actL_comm U := by
    let l := (α_ ((Center.ofBraided E).obj A) ((Center.ofBraided E).obj N.X) (revLift K.X)).inv ≫
      ((β_ ((Center.ofBraided E).obj A) ((Center.ofBraided E).obj N.X)).hom ≫ actPos N) ▷
        revLift K.X
    have hl : l.f = dolL N K := by
      have e : ((α_ ((Center.ofBraided E).obj A) ((Center.ofBraided E).obj N.X)
          (revLift K.X)).inv).f = (α_ A N.X K.X).inv :=
        Center.associator_inv_f ..
      refine (congrArg₂ (· ≫ ·) e rfl).trans ?_
      change (α_ A N.X K.X).inv ≫ ((β_ A N.X).hom ≫ (actPos N).f) ▷ K.X = _
      rw [actPos_f]
      rfl
    rw [← hl]
    refine (l.comm U).trans ?_
    change ((α_ A _ U).hom ≫ A ◁ ((dolHB N K).β U).hom ≫ (α_ A U _).inv ≫
      (β_ A U).hom ▷ (N.X ⊗ K.X) ≫ (α_ U A _).hom) ≫ U ◁ l.f = _
    simp only [Category.assoc]
    rfl
  actR_comm U := by
    let r := (α_ ((Center.ofBraided E).obj N.X) (revLift K.X) (revLift B)).hom ≫
      (Center.ofBraided E).obj N.X ◁ actNeg K
    have hr : r.f = dolR N K := by
      change (α_ N.X K.X B).hom ≫ N.X ◁ (actNeg K).f = _
      rw [actNeg_f]
      rfl
    rw [← hr]
    refine (r.comm U).trans ?_
    change ((α_ _ B U).hom ≫ (N.X ⊗ K.X) ◁ (β_ U B).inv ≫ (α_ _ U B).inv ≫
      ((dolHB N K).β U).hom ▷ B ≫ (α_ U _ B).hom) ≫ U ◁ r.f = _
    simp only [Category.assoc]
    rfl
  actL_local := by
    change (β_ A (N.X ⊗ K.X)).hom ≫ ((α_ N.X K.X A).hom ≫ N.X ◁ (β_ A K.X).inv ≫
        (α_ N.X A K.X).inv ≫ (β_ N.X A).hom ▷ K.X ≫ (α_ A N.X K.X).hom) ≫
        (α_ A N.X K.X).inv ≫ ((β_ A N.X).hom ≫ N.act) ▷ K.X = _
    simp only [braiding_tensor_right_hom, Category.assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight, ← comp_whiskerRight, N.act_local]
  actR_local := by
    have hK : (β_ B K.X).inv ≫ (β_ K.X B).inv ≫ K.act = K.act := by
      rw [Iso.inv_comp_eq, Iso.inv_comp_eq, K.act_local]
    change ((α_ N.X K.X B).hom ≫ N.X ◁ (β_ B K.X).inv ≫
        (α_ N.X B K.X).inv ≫ (β_ N.X B).hom ▷ K.X ≫ (α_ B N.X K.X).hom) ≫
        (β_ (N.X ⊗ K.X) B).inv ≫ (α_ N.X K.X B).hom ≫ N.X ◁ K.act = _
    simp only [braiding_tensor_left_inv, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hK]

variable [IsCommMonObj A] [IsCommMonObj B]

/-- The bimodule of two local modules. -/
abbrev dolBimod (N : LocalMod A) (K : LocalMod B) : Bimod (Mon.mk A) (Mon.mk B) where
  X := N.X ⊗ K.X
  actLeft := dolL N K
  one_actLeft := by
    change η[A] ▷ (N.X ⊗ K.X) ≫ (α_ A N.X K.X).inv ≫ ((β_ A N.X).hom ≫ N.act) ▷ K.X = _
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, LocalMod.lact_one]
    monoidal
  left_assoc := by
    change μ[A] ▷ (N.X ⊗ K.X) ≫ (α_ A N.X K.X).inv ≫ ((β_ A N.X).hom ≫ N.act) ▷ K.X =
      (α_ A A _).hom ≫ A ◁ dolL N K ≫ dolL N K
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, LocalMod.lact_mul]
    simp only [dolL, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal
  actRight := dolR N K
  actRight_one := by
    change (N.X ⊗ K.X) ◁ η[B] ≫ (α_ N.X K.X B).hom ≫ N.X ◁ K.act = _
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, K.act_one]
    monoidal
  right_assoc := by
    change (N.X ⊗ K.X) ◁ μ[B] ≫ (α_ N.X K.X B).hom ≫ N.X ◁ K.act = _
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, K.act_mul]
    simp only [dolR, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal
  middle_assoc := by
    change dolL N K ▷ B ≫ dolR N K = (α_ A _ B).hom ≫ A ◁ dolR N K ≫ dolL N K
    simp only [dolL, dolR]
    generalize (β_ A N.X).hom ≫ N.act = f
    calc
      _ = 𝟙 _ ⊗≫ (f ▷ (K.X ⊗ B) ≫ N.X ◁ K.act) := by monoidal
      _ = 𝟙 _ ⊗≫ ((A ⊗ N.X) ◁ K.act ≫ f ▷ K.X) := by rw [whisker_exchange]
      _ = _ := by monoidal

end DefectTQFT.Walls
