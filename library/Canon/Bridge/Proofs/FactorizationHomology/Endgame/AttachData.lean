/-
An object of pairs: an object beside a disc.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachElements
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachPairing
import Mathlib.CategoryTheory.Functor.Currying

/-!
# An object beside a disc

For an object `X₀` with value `M` and an action `Φ` of the category of the planes on `M`, an object
`Xd` stands for `X₀` beside a disc when its value is given by pairs, read by two morphisms, and a
third morphism takes a pair to the action.

## Main definitions

* `FactorizationHomology.Bridge.DiscElements`: the data.
* `DiscElements.pt`, `DiscElements.fst`, `DiscElements.snd`, `DiscElements.attach`: the elements of
  pairs and their three morphisms.

## Main results

* `DiscElements.isPairing`: pairs are given by their two parts.
-/

universe vA uA v u w vM uM

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] (K : PlaneCoordinates F A)
  {X₀ : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {M : Type uM} [Category.{vM} M] (e : M ≌ F.obj X₀) (Φ : A ⥤ M ⥤ M)

/-- An object beside a disc, on pairs, with the morphism that attaches the disc. -/
structure DiscElements
    (Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
      P D}) where
  /-- The morphism keeping the object. -/
  fstBase : Xd.1 ⟶ X₀.1
  /-- The morphism keeping the disc. -/
  sndBase : Xd.1 ⟶ planes 1
  /-- The morphism attaching the disc. -/
  attachBase : Xd.1 ⟶ X₀.1
  /-- The object of a pair. -/
  value : M × A ⥤ F.obj Xd
  /-- The first part of a pair. -/
  fstIso : value ⋙ F.app fstBase ≅ CategoryTheory.Prod.fst M A ⋙ e.functor
  /-- The second part of a pair. -/
  sndIso : value ⋙ F.app (Y := K.planesObj 1) sndBase ≅ CategoryTheory.Prod.snd M A ⋙ K.one
  /-- Attaching acts. -/
  attachIso : value ⋙ F.app attachBase ≅ Functor.uncurry.obj Φ.flip ⋙ e.functor
  base_ext : ∀ {X} (f g : X ⟶ Xd.1), f ≫ fstBase = g ≫ fstBase →
    f ≫ sndBase = g ≫ sndBase → f = g
  exists_map : ∀ {p q : F.obj Xd} (a : (F.app fstBase).obj p ⟶ (F.app fstBase).obj q)
    (b : (F.app (Y := K.planesObj 1) sndBase).obj p ⟶ (F.app (Y := K.planesObj 1) sndBase).obj q),
    ∃ φ : p ⟶ q, (F.app fstBase).map φ = a ∧ (F.app (Y := K.planesObj 1) sndBase).map φ = b
  map_ext : ∀ {p q : F.obj Xd} (φ ψ : p ⟶ q), (F.app fstBase).map φ = (F.app fstBase).map ψ →
    (F.app (Y := K.planesObj 1) sndBase).map φ = (F.app (Y := K.planesObj 1) sndBase).map ψ →
    φ = ψ

namespace DiscElements

variable {K e Φ}
  {Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}} (D : DiscElements K e Φ Xd) (m : M) (a : A)

/-- The element of a pair. -/
abbrev pt : F.Elements :=
  ⟨Xd, D.value.obj (m, a)⟩

/-- The first part. -/
def fst : D.pt m a ⟶ PlaneMultiplication.surfacePt e m :=
  ⟨D.fstBase, D.fstIso.hom.app (m, a)⟩

/-- The second part. -/
def snd : D.pt m a ⟶ K.val a :=
  ⟨D.sndBase, D.sndIso.hom.app (m, a)⟩

/-- The disc attached. -/
def attach : D.pt m a ⟶ PlaneMultiplication.surfacePt e ((Φ.obj a).obj m) :=
  ⟨D.attachBase, D.attachIso.hom.app (m, a)⟩

@[simp]
theorem fst_base : Hom.base (D.fst m a) = D.fstBase :=
  rfl

@[simp]
theorem snd_base : Hom.base (D.snd m a) = D.sndBase :=
  rfl

@[simp]
theorem attach_base : Hom.base (D.attach m a) = D.attachBase :=
  rfl

instance : IsIso (Hom.fibre (D.fst m a)) :=
  (D.fstIso.app (m, a)).isIso_hom

instance : IsIso (Hom.fibre (D.snd m a)) :=
  (D.sndIso.app (m, a)).isIso_hom

instance : IsIso (Hom.fibre (D.attach m a)) :=
  (D.attachIso.app (m, a)).isIso_hom

/-- A pair is given by its two parts. -/
theorem isPairing : IsPairing (D.fst m a) (D.snd m a) where
  base_ext := D.base_ext
  isIso₁ := inferInstance
  isIso₂ := inferInstance
  exists_map := D.exists_map
  map_ext := D.map_ext

variable {m a} {m' : M} {a' : A} (f : m ⟶ m') (g : a ⟶ a')

/-- A map of pairs, as a morphism of elements. -/
abbrev liftMap : D.pt m a ⟶ D.pt m' a' :=
  Elements.lift (D.value.map (show (m, a) ⟶ (m', a') from (f, g)))

@[reassoc]
theorem liftMap_fst :
    D.liftMap f g ≫ D.fst m' a' = D.fst m a ≫ Elements.lift (e.functor.map f) := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _) (D.fstIso.hom.naturality (show (m, a) ⟶ (m', a') from (f, g)))

@[reassoc]
theorem liftMap_snd : D.liftMap f g ≫ D.snd m' a' = D.snd m a ≫ Elements.lift (K.one.map g) := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _) (D.sndIso.hom.naturality (show (m, a) ⟶ (m', a') from (f, g)))

@[reassoc]
theorem liftMap_attach : D.liftMap f g ≫ D.attach m' a' =
    D.attach m a ≫ Elements.lift (e.functor.map ((Φ.obj a).map f ≫ (Φ.map g).app m')) := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _) (D.attachIso.hom.naturality (show (m, a) ⟶ (m', a') from (f, g)))

end DiscElements

end FactorizationHomology.Bridge

end
