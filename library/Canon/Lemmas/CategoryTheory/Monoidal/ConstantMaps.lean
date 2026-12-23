/-
The constant maps into the maps out of `Bool`: a monoidal natural transformation of braided
functors whose components are split monomorphisms and not isomorphisms.
-/
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Constant maps out of `Bool`

The functor `X ↦ (Bool → X)` on types preserves finite products, so it is braided monoidal for
the cartesian product of types, and every natural transformation into it from a monoidal functor
is monoidal.

* `CategoryTheory.ConstantMaps.boolMaps`: the functor, with its braided structure.
* `CategoryTheory.ConstantMaps.constMaps`: the natural transformation from the identity functor
  with components the constant maps `X → (Bool → X)`.
* `CategoryTheory.ConstantMaps.evalTrue`, `constMaps_evalTrue`: evaluation at `true` undoes the
  constant maps.
* `CategoryTheory.ConstantMaps.not_isIso_constMaps`: the transformation is not invertible, the
  identity of `Bool` being no constant map.
-/

open CategoryTheory Opposite

namespace CategoryTheory.ConstantMaps

/-- The functor `X ↦ (Bool → X)` on types. -/
def boolMaps : Type ⥤ Type := coyoneda.obj (op Bool)

instance : Limits.PreservesFiniteProducts boolMaps :=
  inferInstanceAs (Limits.PreservesFiniteProducts (coyoneda.obj (op Bool)))

/-- The functor of maps out of `Bool` is braided monoidal for the cartesian product of types. -/
noncomputable instance : boolMaps.Braided := .ofChosenFiniteProducts _

/-- The constant maps `X → (Bool → X)`, natural in `X`. -/
def constMaps : 𝟭 Type ⟶ boolMaps where
  app X := ↾fun x => ↾fun _ => x

/-- Evaluation at `true`, from the maps `Bool → X` to `X`. -/
def evalTrue (X : Type) : boolMaps.obj X ⟶ X :=
  ↾fun f => (show Bool ⟶ X from f) true

/-- Evaluating a constant map at `true` gives its value back. -/
theorem constMaps_evalTrue (X : Type) : constMaps.app X ≫ evalTrue X = 𝟙 X :=
  rfl

/-- The constant maps do not form a natural isomorphism: the identity of `Bool` is not
constant. -/
theorem not_isIso_constMaps : ¬ IsIso constMaps := by
  intro h
  have : IsIso (constMaps.app Bool) := inferInstance
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective _).1 this).2 (𝟙 Bool)
  have h1 : (x : Bool) = true := congrArg (fun f : Bool ⟶ Bool => f true) hx
  have h2 : (x : Bool) = false := congrArg (fun f : Bool ⟶ Bool => f false) hx
  exact Bool.noConfusion (h1.symm.trans h2)

end CategoryTheory.ConstantMaps
