import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Functors that localise the morphisms out of an object

A functor `F` localises the morphisms out of `X` at an endomorphism `a` of `X` if it makes `a`
invertible and, on morphisms out of `X`, is the localisation of the action of `a` by
precomposition: every morphism out of `F X` becomes an image after a power of `a`, and a morphism
killed by `F` is killed by a power of `a`.  Restriction of sheaves to a basic open does this.

## Main definitions and results

* `CategoryTheory.Functor.LocalizesAt`: the condition.
* `CategoryTheory.Functor.map_end_pow`: functors commute with the powers.
* `CategoryTheory.Functor.isIso_map_pow`: the powers become invertible.
-/

namespace CategoryTheory

open Limits

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- `F` makes `a` invertible and localises the morphisms out of `X` at it. -/
structure Functor.LocalizesAt (F : C ⥤ D) {X : C} (a : End X) : Prop where
  isIso : IsIso (F.map a)
  exists_map_eq : ∀ {Y : C} (g : F.obj X ⟶ F.obj Y),
    ∃ (N : ℕ) (f : X ⟶ Y), F.map (a ^ N : End X) ≫ g = F.map f
  exists_pow_comp_eq_zero : ∀ {Y : C} (f : X ⟶ Y), F.map f = 0 → ∃ N : ℕ, (a ^ N : End X) ≫ f = 0

omit [Preadditive C] [Preadditive D] in
/-- A functor commutes with powers of endomorphisms. -/
theorem Functor.map_end_pow (F : C ⥤ D) {X : C} (a : End X) (N : ℕ) :
    F.map (a ^ N : End X) = @HPow.hPow (End (F.obj X)) ℕ (End (F.obj X)) _ (F.map a) N :=
  map_pow (F.mapEnd X) a N

omit [Preadditive C] [Preadditive D] in
/-- A functor that makes an endomorphism invertible makes its powers invertible. -/
theorem Functor.isIso_map_pow (F : C ⥤ D) {X : C} (a : End X) [IsIso (F.map a)] (N : ℕ) :
    IsIso (F.map (a ^ N : End X)) := by
  induction N with
  | zero => rw [pow_zero, End.one_def, F.map_id]; infer_instance
  | succ N ih => rw [pow_succ, End.mul_def, F.map_comp]; infer_instance

end CategoryTheory
