import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Forests
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.SecondPiece
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors to framed curves tell components apart

A closing beside another one, in the monoidal category of framed 1-bordisms from the empty object
to itself, determines both if the parts of the first reach down to the bottom. So a monoidal
functor into this category that carries connected composites to such closings sees the factors of
a morphism made of the component of the first leg and the rest.

## Main definitions

* `CobordismLow.FramedTwoCell.HasReachingRep`

## Main results

* `CobordismLow.FramedTwoCell.eq_and_eq_of_tensor_eq`
* `CobordismLow.FramedFrobenius.map_eq_and_map_eq_of_attach`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace CobordismLow

/-- The monoidal category of closed framed 1-bordisms. -/
private abbrev Closed := ((FramedPoints.empty : FramedPoints) ⟶ FramedPoints.empty)

namespace FramedTwoCell

/-- A closing all parts of which reach down to the bottom. -/
def HasReachingRep {P : Closed} (f : P ⟶ 𝟙_ Closed) : Prop :=
  ∃ S : FramedTwoBordism P (FramedBordism.id FramedPoints.empty),
    mk S = f ∧ S.toSurface.ReachesBelow

/-- A closing beside another determines both, if the parts of the first reach down. -/
theorem eq_and_eq_of_tensor_eq {P Q R : Closed} {f f' : P ⟶ 𝟙_ Closed} {b b' : Q ⟶ R}
    (hf : HasReachingRep f) (hf' : HasReachingRep f')
    (h : f ▷ Q ≫ (λ_ Q).hom ≫ b = f' ▷ Q ≫ (λ_ Q).hom ≫ b') : f = f' ∧ b = b' := by
  obtain ⟨S, rfl, hS⟩ := hf
  obtain ⟨S', rfl, hS'⟩ := hf'
  obtain ⟨h₁, h₂⟩ := eq_and_eq_of_closing_eq (θ := (λ_ Q).hom ≫ b) (θ' := (λ_ Q).hom ≫ b') hS hS' h
  exact ⟨h₁, (cancel_epi _).1 h₂⟩

end FramedTwoCell

namespace FramedFrobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C) (Φ : C ⥤ Closed) [Φ.Monoidal]

open Functor.Monoidal Functor.OplaxMonoidal Functor.LaxMonoidal in
/-- If the connected composites on at least one leg go to closings that reach down, equal images
of the component of the first leg beside the rest have equal images of both. -/
theorem map_eq_and_map_eq_of_attach
    (hreach : ∀ (p : ℤ) (ps : List ℤ) (x : HandleMoves.Params (Fin (p :: ps).length))
      (hx : 2 * (x.handles.length : ℤ) + (p :: ps).sum = 2),
      FramedTwoCell.HasReachingRep (Φ.map (F.eval (p :: ps) x hx) ≫ η Φ))
    {p : ℤ} {ps : List ℤ} (m : Fin ps.length → Bool)
    (x : HandleMoves.Params (Fin (p :: selected ps m).length))
    (hx : 2 * (x.handles.length : ℤ) + (p :: selected ps m).sum = 2)
    (x' : HandleMoves.Params (Fin (p :: selected ps m).length))
    (hx' : 2 * (x'.handles.length : ℤ) + (p :: selected ps m).sum = 2)
    (b b' : F.legsObj (selected ps (not ∘ m)) ⟶ 𝟙_ C)
    (h : Φ.map (F.attach m x hx b) = Φ.map (F.attach m x' hx' b')) :
    Φ.map (F.eval _ x hx) = Φ.map (F.eval _ x' hx') ∧ Φ.map b = Φ.map b' := by
  simp only [attach, Functor.map_comp, cancel_epi] at h
  rw [map_whiskerRight, map_whiskerRight, map_leftUnitor] at h
  simp only [Category.assoc, μ_δ_assoc, cancel_epi, ← MonoidalCategory.comp_whiskerRight_assoc]
    at h
  obtain ⟨h₁, h₂⟩ := FramedTwoCell.eq_and_eq_of_tensor_eq (hreach _ _ x hx) (hreach _ _ x' hx') h
  exact ⟨(cancel_mono _).1 h₁, h₂⟩

end FramedFrobenius

end CobordismLow
