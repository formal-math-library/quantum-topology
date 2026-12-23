import Canon.Lemmas.CategoryTheory.Triangulated.CorepresentedCompact
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection

/-!
# Functors made conservative by a universal arrow

Let `L : C ⥤ D` be a functor of triangulated categories that commutes with shifts, and `W` the
target of a universal arrow `U ⟶ L.obj W`.  If the shifts of `W` detect zero objects, then `L`
reflects isomorphisms.

## Main results

* `CategoryTheory.Triangulated.reflectsIsomorphisms_of_universal`
-/

universe v v' u u'

namespace CategoryTheory.Triangulated

open Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {D : Type u'} [Category.{v'} D]
  [HasShift D ℤ] (L : C ⥤ D) [L.CommShift ℤ] {W : C} {U : D} (η : U ⟶ L.obj W)

/-- **A functor reflects isomorphisms** if the shifts of the target of a universal arrow to it
detect zero objects. -/
theorem reflectsIsomorphisms_of_universal
    (hη : ∀ b, Function.Bijective fun f : W ⟶ b => η ≫ L.map f)
    (hW : ∀ Z : C, (∀ (n : ℤ) (g : W⟦n⟧ ⟶ Z), g = 0) → IsZero Z) : L.ReflectsIsomorphisms := by
  refine ⟨fun {a b} f hf => isIso_of_bijective_of_detects (fun n : ℤ => W⟦n⟧)
    (fun n m => ⟨n + m, ⟨(shiftFunctorAdd C n m).app W⟩⟩) (fun Z hZ => hW Z hZ) f fun n => ?_⟩
  refine (Function.Bijective.of_comp_iff' (bijective_shift_comp_map L η hη n b) _).1 ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((Iso.homCongr (Iso.refl (U⟦n⟧)) (asIso (L.map f))).bijective.comp
      (bijective_shift_comp_map L η hη n a))
  simp

end CategoryTheory.Triangulated
