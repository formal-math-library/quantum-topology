/-
The action given by attaching a disc, when the value beside a disc is the product.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachData
import Mathlib.CategoryTheory.Products.Basic

/-!
# The action given by attaching a disc

When the two morphisms that keep the object and the disc identify the value beside a disc with the
product of the two values, every morphism that attaches the disc gives a functor of two variables,
and the object beside the disc stands for pairs.  No equality of functors is asked.

## Main definitions

* `FactorizationHomology.Bridge.pairObject`: the object of a pair.
* `FactorizationHomology.Bridge.attachedAction`: the functor of two variables of a morphism out of
  the object beside a disc.
* `FactorizationHomology.Bridge.attachedElements`: the data of an object beside a disc.
-/

universe vA uA v u w vM uM

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A}
  {X₀ Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {M : Type uM} [Category.{vM} M] (e : M ≌ F.obj X₀)
  (fstBase : Xd.1 ⟶ X₀.1) (sndBase : Xd.1 ⟶ planes 1)

variable (K) in
/-- Keeping the object and keeping the disc, together. -/
abbrev pairingFunctor : F.obj Xd ⥤ F.obj X₀ × F.obj (K.planesObj 1) :=
  (F.app fstBase).prod' (F.app (Y := K.planesObj 1) sndBase)

variable [(pairingFunctor K fstBase sndBase).IsEquivalence]

variable (K) in
/-- The object of a pair. -/
def pairObject : M × A ⥤ F.obj Xd :=
  e.functor.prod K.one ⋙ (pairingFunctor K fstBase sndBase).inv

variable (K) in
/-- The two parts of the object of a pair. -/
def pairObjectIso : pairObject K e fstBase sndBase ⋙ pairingFunctor K fstBase sndBase ≅
    e.functor.prod K.one :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (pairingFunctor K fstBase sndBase).asEquivalence.counitIso ≪≫ Functor.rightUnitor _

variable (K) in
/-- Making a pair, attaching and reading in the category of the object. -/
def attachedAction (attachBase : Xd.1 ⟶ X₀.1) : A ⥤ M ⥤ M :=
  (Functor.curry.obj (pairObject K e fstBase sndBase ⋙ F.app attachBase ⋙ e.inverse) :
    M ⥤ A ⥤ M).flip

variable (K) in
/-- Attaching acts, before reading. -/
def attachedActionIso (attachBase : Xd.1 ⟶ X₀.1) :
    pairObject K e fstBase sndBase ⋙ F.app attachBase ≅
      Functor.uncurry.obj (attachedAction K e fstBase sndBase attachBase).flip ⋙ e.functor :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ e.counitIso.symm ≪≫
      Functor.isoWhiskerRight (Functor.currying.counitIso.symm.app
        (pairObject K e fstBase sndBase ⋙ F.app attachBase ⋙ e.inverse)) e.functor

/-- The object beside a disc stands for pairs, with any morphism attaching the disc. -/
def attachedElements (attachBase : Xd.1 ⟶ X₀.1)
    (hext : ∀ {X} (f g : X ⟶ Xd.1), f ≫ fstBase = g ≫ fstBase →
      f ≫ sndBase = g ≫ sndBase → f = g) :
    DiscElements K e (attachedAction K e fstBase sndBase attachBase) Xd where
  fstBase := fstBase
  sndBase := sndBase
  attachBase := attachBase
  value := pairObject K e fstBase sndBase
  fstIso := Functor.isoWhiskerRight (pairObjectIso K e fstBase sndBase)
    (CategoryTheory.Prod.fst (F.obj X₀) (F.obj (K.planesObj 1)))
  sndIso := Functor.isoWhiskerRight (pairObjectIso K e fstBase sndBase)
    (CategoryTheory.Prod.snd (F.obj X₀) (F.obj (K.planesObj 1)))
  attachIso := attachedActionIso K e fstBase sndBase attachBase
  base_ext := hext
  exists_map a b :=
    ⟨(pairingFunctor K fstBase sndBase).preimage (a, b),
      congrArg Prod.fst ((pairingFunctor K fstBase sndBase).map_preimage (a, b)),
      congrArg Prod.snd ((pairingFunctor K fstBase sndBase).map_preimage (a, b))⟩
  map_ext _ _ h₁ h₂ := (pairingFunctor K fstBase sndBase).map_injective (Prod.ext h₁ h₂)

end FactorizationHomology.Bridge

end
