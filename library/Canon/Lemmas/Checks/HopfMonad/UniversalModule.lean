/-
The forgetful functor of the modules over a monad is the universal left module.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad

/-!
# The universal left module over a monad

Douglas and Reutter call a left module `R : A^T → A` over a monad `T` an Eilenberg–Moore morphism
if composition with `R` is an equivalence from the functors `D ⥤ A^T` to the left modules over `T`
with domain `D`, for every `D`. In the 2-category of categories this holds for the forgetful
functor of the category of modules, and `CategoryTheory.Monad.liftToAlgebra` is the inverse on
objects.

## Main statements

* `Checks.HopfMonad.isEquivalence_compForget`: functors to the category of modules are the left
  modules.
-/

universe v₁ v₂ u₁ u₂

namespace Checks.HopfMonad

open CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] (T : Monad C) (D : Type u₂) [Category.{v₂} D]

/-- Composition with a monad `T` on `C`, as a monad on the functors from `D` to `C`. Its modules are
the left modules over `T` with domain `D`. -/
def compMonad : Monad (D ⥤ C) where
  toFunctor := (Functor.whiskeringRight D C C).obj T.toFunctor
  η :=
    { app := fun F =>
        { app := fun d => T.η.app (F.obj d)
          naturality := fun _ _ f => T.η.naturality (F.map f) }
      naturality := fun _ _ α => by ext d; exact T.η.naturality (α.app d) }
  μ :=
    { app := fun F =>
        { app := fun d => T.μ.app (F.obj d)
          naturality := fun _ _ f => T.μ.naturality (F.map f) }
      naturality := fun _ _ α => by ext d; exact T.μ.naturality (α.app d) }
  assoc F := by ext d; exact T.assoc _
  left_unit F := by ext d; exact T.left_unit _
  right_unit F := by ext d; exact T.right_unit _

/-- The left module over `T` that a functor to the modules of `T` gives on composition with the
forgetful functor. -/
def compForget : (D ⥤ T.Algebra) ⥤ (compMonad T D).Algebra where
  obj F :=
    { A := F ⋙ T.forget
      a := { app := fun d => (F.obj d).a
             naturality := fun d e f => (F.map f).h }
      unit := by ext d; exact (F.obj d).unit
      assoc := by ext d; exact (F.obj d).assoc }
  map α :=
    { f := Functor.whiskerRight α T.forget
      h := by ext d; exact (α.app d).h }

/-- The lifts are the preimages: composition with the forgetful functor takes the lift of a functor
along an action back to the functor and its action. -/
theorem compForget_obj_liftToAlgebra (M : (compMonad T D).Algebra) :
    (compForget T D).obj (T.liftToAlgebra M.A M.a (fun d => NatTrans.congr_app M.unit d)
      fun d => NatTrans.congr_app M.assoc d) = M :=
  rfl

/-- **The universal left module**: composition with the forgetful functor is an equivalence from the
functors to the category of modules to the left modules. -/
instance isEquivalence_compForget : (compForget T D).IsEquivalence where
  faithful := ⟨fun {F G α β} h => by
    ext d
    exact NatTrans.congr_app (congrArg Monad.Algebra.Hom.f h) d⟩
  full := ⟨fun {F G} φ => ⟨
    { app := fun d => ⟨φ.f.app d, NatTrans.congr_app φ.h d⟩
      naturality := fun d e f => by ext; exact φ.f.naturality f }, rfl⟩⟩
  essSurj := ⟨fun M => ⟨_, ⟨eqToIso (compForget_obj_liftToAlgebra T D M)⟩⟩⟩

end Checks.HopfMonad
