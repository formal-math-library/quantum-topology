import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Homological functors on finite objects

Let `F` be a homological functor and `P` a Serre class. If the values of `F` on all shifts of the
objects in `S` lie in `P`, then so do its values on the objects built from `S` by shifts, triangles
and retracts. In particular `F` vanishes on them if it vanishes on the shifts of the objects in `S`.
-/

namespace ComplementaryLemmas.FiniteObjects

open CategoryTheory Limits Pretriangulated ZeroObject

variable {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]
  (F : C ⥤ A) (P : ObjectProperty A)

/-- The objects on all of whose shifts the value of `F` lies in `P`. -/
def valueIn : ObjectProperty C := fun X => ∀ n : ℤ, P (F.obj (X⟦n⟧))

variable [F.IsHomological] [P.IsSerreClass]

instance : (valueIn F P).IsStableUnderRetracts where
  of_retract r h n := P.prop_of_mono ((r.map (shiftFunctor C n)).map F).i (h n)

instance : (valueIn F P).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun n =>
    P.prop_of_isZero ((shiftFunctor C n ⋙ F).map_isZero (isZero_zero C))⟩
  toIsStableUnderShift := ⟨fun a => ⟨fun X hX b =>
    P.prop_of_iso (F.mapIso ((shiftFunctorAdd C a b).app X)) (hX (a + b))⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    P.prop_X₂_of_exact (F.map_distinguished_exact _ (Triangle.shift_distinguished T hT n)) (h₁ n)
      (h₃ n)

variable {F P}

/-- If `F` takes values in the Serre class `P` on all shifts of the objects in `S`, then also on all
shifts of the objects built from `S`. -/
theorem prop_of_triangEnvelope {S : ObjectProperty C} (hS : ∀ Y, S Y → ∀ n : ℤ, P (F.obj (Y⟦n⟧)))
    {X : C} (hX : S.triangEnvelope X) (n : ℤ) : P (F.obj (X⟦n⟧)) :=
  (S.triangEnvelope_le_iff (Q := valueIn F P)).2 hS X hX n

/-- If `F` vanishes on all shifts of the objects in `S`, then also on all shifts of the objects
built from `S`. -/
theorem isZero_of_triangEnvelope {S : ObjectProperty C}
    (hS : ∀ Y, S Y → ∀ n : ℤ, IsZero (F.obj (Y⟦n⟧))) {X : C} (hX : S.triangEnvelope X) (n : ℤ) :
    IsZero (F.obj (X⟦n⟧)) :=
  prop_of_triangEnvelope (P := IsZero) hS hX n

end ComplementaryLemmas.FiniteObjects
