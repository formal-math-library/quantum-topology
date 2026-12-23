import Canon.Lemmas.CategoryTheory.Triangulated.ConservativeLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence

/-!
# Couniversal arrows and conservative right adjoints

Let `F` be an exact functor that preserves coproducts, and `ε : F Z ⟶ Y` an arrow.  If maps out of
all values of a functor `L` to `Z` are the same as maps from their images to `Y`, then so are maps
out of all objects, as soon as `L` has a conservative right adjoint.

## Main results

* `CategoryTheory.Triangulated.bijectiveFrom_of_conservative`
-/

universe w

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

namespace CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] {D : Type*} [Category* D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {B : Type*} [Category* B]
  [HasShift B ℤ] [HasZeroObject B] [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] {L : B ⥤ C} {R : C ⥤ B} [L.CommShift ℤ] [R.CommShift ℤ] [R.IsTriangulated]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) R] {F : C ⥤ D} [F.CommShift ℤ]
  [F.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]

/-- **Couniversal arrows** are detected on values of a functor with a conservative right
adjoint. -/
theorem bijectiveFrom_of_conservative (adj : L ⊣ R)
    (hR : ∀ X : C, IsZero (R.obj X) → IsZero X) {Z : C} {Y : D} {ε : F.obj Z ⟶ Y}
    (h : ∀ X, bijectiveFrom F ε (L.obj X)) (X : C) : bijectiveFrom F ε X := by
  let P : ObjectProperty C := fun X => ∀ n : ℤ, bijectiveFrom F ε (X⟦n⟧)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hX n =>
    (bijectiveFrom F ε).prop_of_iso ((shiftFunctor C n).mapIso e) (hX n)⟩
  have : P.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun m => ⟨fun X hX n =>
        (bijectiveFrom F ε).prop_of_iso ((shiftFunctorAdd C m n).app X) (hX (m + n))⟩ }
  have : P.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    bijectiveFrom_obj₂ ε (Triangle.shift_distinguished T hT n) (h₁ n)
      ((bijectiveFrom F ε).prop_of_iso ((shiftFunctorAdd C n 1).app T.obj₁) (h₁ _)) (h₃ n)
      ((bijectiveFrom F ε).prop_of_iso ((shiftFunctorAdd C n (-1)).app T.obj₃) (h₃ _))
  have : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, fun n => by
        have hz := (shiftFunctor C n).map_isZero (isZero_zero C)
        exact ⟨fun f g _ => hz.eq_of_src f g,
          fun k => ⟨0, (F.map_isZero hz).eq_of_src _ _⟩⟩⟩ }
  have : ∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    ⟨fun X ⟨p⟩ n => (bijectiveFrom_isClosedUnderColimitsOfShape ε (Discrete J)).colimitsOfShape_le
      _ ⟨⟨p.toColimitPresentation.map (shiftFunctor C n), fun j => p.prop_diag_obj j n⟩⟩⟩
  refine (bijectiveFrom F ε).prop_of_iso ((shiftFunctorZero C ℤ).app X) ?_
  exact CompactLocalizing.prop_of_conservative (A := PUnit) (fun _ => R) P (fun _ => adj)
    (fun X hX => hR X (hX ⟨⟩)) (fun _ X n =>
      (bijectiveFrom F ε).prop_of_iso ((L.commShiftIso n).app (R.obj X)) (h _)) X 0

end CategoryTheory.Triangulated
