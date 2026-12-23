import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Bending
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ClosedParts
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ConnectedValues
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.OperationImages
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Separation
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ShadowInstance

/-!
# Faithfulness on cells out of the unit

A monoidal functor from a rotating Frobenius structure to closed framed curves, over the oriented
circle and its operations, is injective on cells from the unit to circles if the cells from circles
to the unit are forests and connected composites are separated.

## Main results

* `CobordismLow.FramedFrobenius.exists_perm_of_map_tori`: images of tori are matched.
* `CobordismLow.FramedFrobenius.injective_map_out_of_unit`: injectivity on cells out of the unit.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)

noncomputable section

namespace CobordismLow.FramedFrobenius

/-- The monoidal category of closed framed 1-bordisms. -/
private abbrev Closed := ((FramedPoints.empty : FramedPoints) ⟶ FramedPoints.empty)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C) (Φ : C ⥤ Closed) [Φ.Monoidal]

omit [SymmetricCategory C] in
/-- The image of an endomorphism of the unit read on the unit. -/
def closedImage (f : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ Closed ⟶ 𝟙_ Closed :=
  ε Φ ≫ Φ.map f ≫ η Φ

omit [SymmetricCategory C] in
/-- Reading on the unit respects composition. -/
theorem closedImage_comp (f g : 𝟙_ C ⟶ 𝟙_ C) :
    closedImage Φ (f ≫ g) = closedImage Φ f ≫ closedImage Φ g := by
  simp [closedImage]

omit [SymmetricCategory C] in
/-- Reading on the unit loses nothing. -/
theorem map_eq_of_closedImage_eq {f g : 𝟙_ C ⟶ 𝟙_ C} (h : closedImage Φ f = closedImage Φ g) :
    Φ.map f = Φ.map g :=
  (cancel_mono (η Φ)).1 ((cancel_epi (ε Φ)).1 h)

/-- The image of tori is the product of the images. -/
theorem closedImage_tori : ∀ l : List (ℤ × ℤ), closedImage Φ (F.tori l) =
    (l.map fun h ↦ closedImage Φ (F.torus h)).foldr (· ≫ ·) (𝟙 _)
  | [] => by simp [closedImage, tori]
  | h :: l => by rw [tori, closedImage_comp, closedImage_tori l, List.map_cons, List.foldr_cons]

/-- If each torus goes to a connected closed surface, equal images of lists of tori are matched. -/
theorem exists_perm_of_map_tori
    (htorus : ∀ h, FramedTwoCell.HasConnectedRep (closedImage Φ (F.torus h)))
    (l l' : List (ℤ × ℤ)) (e : Φ.map (F.tori l) = Φ.map (F.tori l')) :
    ∃ l'', l''.Perm l' ∧
      List.Forall₂ (fun h h' ↦ Φ.map (F.torus h) = Φ.map (F.torus h')) l l'' := by
  have hconn : ∀ (l : List (ℤ × ℤ)), ∀ a ∈ l.map (fun h ↦ closedImage Φ (F.torus h)),
      ∃ R, _root_.IsConnected R.toSurface.carrier ∧ FramedTwoCell.mk R = a := by
    intro l a ha
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨R, hR, hR'⟩ := htorus h
    exact ⟨R, hR', hR⟩
  have hp := FramedTwoCell.perm_of_foldr_eq (hconn l) (hconn l')
    ((closedImage_tori F Φ l).symm.trans
      ((congrArg (ε Φ ≫ · ≫ η Φ) e).trans (closedImage_tori F Φ l')))
  obtain ⟨l'', hl, hp'⟩ := List.perm_comp_forall₂ hp
    (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun _ _ ↦ rfl) :
      List.Forall₂ (fun a h ↦ a = closedImage Φ (F.torus h))
        (l'.map fun h ↦ closedImage Φ (F.torus h)) l')
  exact ⟨l'', hp', (List.forall₂_map_left_iff.1 hl).imp fun _ _ h ↦ map_eq_of_closedImage_eq Φ h⟩

/-- A functor to closed framed curves over the oriented circle that separates connected
composites is injective on cells out of the unit, if all cells into the unit are values of
forests. -/
theorem injective_map_out_of_unit {c : ℤ → Closed} {e : ∀ q, Φ.obj (F.X q) ≅ c q}
    (H : F.OverCircle Φ e)
    (hconn : ∀ (ps : List ℤ) (x y : HandleMoves.Params (Fin ps.length))
      (hx : 2 * (x.handles.length : ℤ) + ps.sum = 2) (hy : 2 * (y.handles.length : ℤ) + ps.sum = 2),
      Φ.map (F.eval ps x hx) = Φ.map (F.eval ps y hy) → HandleMoves.Equiv ps.get x y)
    (hforest : ∀ (qs : List ℤ) (f : F.legsObj qs ⟶ 𝟙_ C), ∃ T : Forest qs, T.value F = f)
    {P : C} {ps : List ℤ} (i : P ≅ F.legsObj ps) :
    Function.Injective (Φ.map : (𝟙_ C ⟶ P) → _) := by
  intro f g h
  refine (cancel_mono i.hom).1 (F.injective_map_states Φ (fun qs ↦ ?_) ps (by simp [h]))
  exact F.injective_map_of_forests Φ hconn
    (fun m m' x hx x' hx' ↦ H.mask_eq m m' x hx x' hx')
    (F.map_eq_and_map_eq_of_attach Φ H.hasReachingRep_eval)
    (F.exists_perm_of_map_tori Φ H.hasConnectedRep_torus) qs (hforest qs)

end CobordismLow.FramedFrobenius
