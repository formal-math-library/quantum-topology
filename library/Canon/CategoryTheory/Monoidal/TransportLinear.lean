import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor

universe v₁ v₂ u₁ u₂ w

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] (e : C ≌ D)
  [e.functor.Additive]

/-- The tensor transported along an equivalence with additive functor is additive in each
variable, when that of `C` is.
See more: DGNO, On braided fusion categories I, §1.1 (definition of a tensor category). -/
theorem transport_monoidalPreadditive :
    letI := Monoidal.transport e; MonoidalPreadditive D := by
  let _ := Monoidal.transport e
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z
    change e.functor.map (e.inverse.obj X ◁ e.inverse.map (0 : Y ⟶ Z)) = 0
    rw [Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero, Functor.map_zero]
  · intro X Y Z
    change e.functor.map (e.inverse.map (0 : Y ⟶ Z) ▷ e.inverse.obj X) = 0
    rw [Functor.map_zero, MonoidalPreadditive.zero_whiskerRight, Functor.map_zero]
  · intro X Y Z f g
    change e.functor.map (e.inverse.obj X ◁ e.inverse.map (f + g)) =
      e.functor.map (e.inverse.obj X ◁ e.inverse.map f) +
        e.functor.map (e.inverse.obj X ◁ e.inverse.map g)
    rw [Functor.map_add, MonoidalPreadditive.whiskerLeft_add, Functor.map_add]
  · intro X Y Z f g
    change e.functor.map (e.inverse.map (f + g) ▷ e.inverse.obj X) =
      e.functor.map (e.inverse.map f ▷ e.inverse.obj X) +
        e.functor.map (e.inverse.map g ▷ e.inverse.obj X)
    rw [Functor.map_add, MonoidalPreadditive.add_whiskerRight, Functor.map_add]

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] [Linear k D]
  [e.functor.Linear k]

/-- The tensor transported along an equivalence with `k`-linear functor is `k`-linear in each
variable, when that of `C` is.
See more: DGNO, On braided fusion categories I, §1.1 (definition of a tensor category). -/
theorem transport_monoidalLinear :
    letI := Monoidal.transport e
    haveI := transport_monoidalPreadditive e
    MonoidalLinear k D := by
  let _ := Monoidal.transport e
  have _ := transport_monoidalPreadditive e
  refine ⟨?_, ?_⟩
  · intro X Y Z r f
    change e.functor.map (e.inverse.obj X ◁ e.inverse.map (r • f)) =
      r • e.functor.map (e.inverse.obj X ◁ e.inverse.map f)
    rw [Functor.map_smul, MonoidalLinear.whiskerLeft_smul, Functor.map_smul]
  · intro r Y Z f X
    change e.functor.map (e.inverse.map (r • f) ▷ e.inverse.obj X) =
      r • e.functor.map (e.inverse.map f ▷ e.inverse.obj X)
    rw [Functor.map_smul, MonoidalLinear.smul_whiskerRight, Functor.map_smul]

end CategoryTheory.Monoidal
