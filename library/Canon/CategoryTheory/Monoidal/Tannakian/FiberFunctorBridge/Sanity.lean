import Canon.CategoryTheory.Monoidal.Tannakian.FiberFunctorBridge

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

section RoundTrip

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- Characterisation: carrying a fibre functor over `k` to `FGModuleCat k` and back gives it
back. -/
theorem FiberFunctorOver.toWithValues_toOver (F : FiberFunctorOver k k C) :
    F.toWithValues.toOver = F := by
  cases F
  rfl

/-- Characterisation: carrying a fibre functor with values in `FGModuleCat k` to a fibre functor
over `k` and back gives it back. -/
theorem FiberFunctorWithValues.toOver_toWithValues
    (F : FiberFunctorWithValues k C (FGModuleCat.{w} k)) :
    F.toOver.toWithValues = F := by
  cases F
  rfl

end RoundTrip

section Guard

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]
  [RightRigidCategory C]

/-- Characterisation (the guard): a category is neutral Tannakian over `k` iff it is Tannakian
over `k` and has a fibre functor with values in `FGModuleCat k` in Ginzburg's sense. -/
theorem NeutralTannakianCategory.iff_nonempty_fiberFunctorWithValues :
    NeutralTannakianCategory k C ↔
      TannakianCategory k C ∧ Nonempty (FiberFunctorWithValues k C (FGModuleCat.{w} k)) :=
  ⟨fun h => ⟨h.toTannakianCategory,
      h.nonempty_fiberFunctorOver_self.map FiberFunctorOver.toWithValues⟩,
    fun h => { toTannakianCategory := h.1
               nonempty_fiberFunctorOver_self := h.2.map FiberFunctorWithValues.toOver }⟩

end Guard

end CategoryTheory

namespace FiberFunctorBridgeChecks

open CategoryTheory

/-- The forgetful functor `FDRep ℚ S₃ ⥤ FGModuleCat ℚ`, a fibre functor over `ℚ` with values in
`ℚ`. -/
noncomputable def forgetFiber : FiberFunctorOver ℚ ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) where
  toFunctor := Action.forget (FGModuleCat ℚ) (Equiv.Perm (Fin 3))
  map_smul _ _ := rfl

/-- Witness (non-degenerate): the forgetful fibre functor of `FDRep ℚ S₃`, carried to
`FGModuleCat ℚ`, is `ℚ`-linear on morphisms. -/
theorem forgetFiber_toWithValues_map_smul {X Y : FDRep ℚ (Equiv.Perm (Fin 3))} (c : ℚ)
    (f : X ⟶ Y) :
    forgetFiber.toWithValues.toFunctor.map (c • f) =
      c • forgetFiber.toWithValues.toFunctor.map f :=
  Functor.map_smul _ c f

/-- Witness: the forgetful fibre functor of `FDRep ℚ S₃`, carried to `FGModuleCat ℚ`, keeps the
dimension of every representation. -/
theorem forgetFiber_toWithValues_finrank (X : FDRep ℚ (Equiv.Perm (Fin 3))) :
    Module.finrank ℚ (forgetFiber.toWithValues.toFunctor.obj X) = Module.finrank ℚ X :=
  rfl

/-- Witness: the forgetful fibre functor of `FDRep ℚ S₃`, carried to `FGModuleCat ℚ` and with
its braiding forgotten, is a fibre functor of Etingof–Nikshych–Ostrik whose functor is the
forgetful one. -/
theorem forgetFiber_toFiberFunctor_toFunctor :
    forgetFiber.toWithValues.toFiberFunctor.toFunctor =
      Action.forget (FGModuleCat ℚ) (Equiv.Perm (Fin 3)) :=
  rfl

end FiberFunctorBridgeChecks
