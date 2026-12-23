/-
Fillings with the opposite orientation.
-/
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Filling

/-!
# Reversed fillings

A filling with the opposite orientation fills the reversed manifold, and the difference of two
reversed fillings is the opposite of their difference.

## Main results

* `BordismPresentation.Signature.Filling.reverse`.
* `BordismPresentation.Signature.Filling.delta_reverse`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature.Filling

open BordismB

variable {Y : ClosedOrientedManifold 3}

/-- A filling of `Y` with the opposite orientation, as a filling of `Y` reversed. -/
def reverse (A : Filling Y) : Filling Y.reverse where
  carrier := A.carrier
  orientation := -A.orientation
  endMap := A.endMap
  isLocalDiffeomorph_endMap := A.isLocalDiffeomorph_endMap
  injective_endMap := A.injective_endMap
  preserves_endMap := by
    show (Manifold.lineOrientation.prod (-Y.orientation) :
      Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y.carrier)).Preserves (-A.orientation)
        A.endMap
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 A.preserves_endMap
  isClosed_image_ge := A.isClosed_image_ge
  isCompact_compl := A.isCompact_compl

variable [Nonempty Y.carrier]

instance : Nonempty Y.reverse.carrier := inferInstanceAs (Nonempty Y.carrier)

/-- The double of two reversed fillings is the reversed double, so their difference is the
opposite one. -/
theorem delta_reverse (A B : Filling Y) : A.reverse.delta B.reverse = -A.delta B := by
  have h₁ : (-A.orientation).Preserves (-(A.double B).orientation) (A.doubleGluing B).inl :=
    Manifold.Orientation.preserves_neg_neg_iff.2 (A.preserves_inl_double B)
  have h₂ : (- -B.orientation).Preserves (-(A.double B).orientation) (A.doubleGluing B).inr :=
    Manifold.Orientation.preserves_neg_neg_iff.2 (A.preserves_inr_double B)
  have ho : (A.reverse.double B.reverse).orientation = -(A.double B).orientation := by
    obtain ⟨o, -, hu⟩ := Manifold.OpenGluing.existsUnique_orientation
      (D := A.reverse.doubleGluing B.reverse)
      ⟨fun x hx => ((A.reverse.isSmooth_doubleGluing B.reverse).1 x hx).of_le (by simp),
        fun x hx => ((A.reverse.isSmooth_doubleGluing B.reverse).2 x hx).of_le (by simp)⟩
      _ _ fun _ hx => A.reverse.preservesAt_flipMap B.reverse hx
    exact (hu _ ((Manifold.Orientation.preserves_sum_iff _ _ _ _).2
      ⟨A.reverse.preserves_inl_double B.reverse, A.reverse.preserves_inr_double B.reverse⟩)).trans
      (hu _ ((Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨h₁, h₂⟩)).symm
  rw [delta, delta, ← BordismGroup.mk_reverse]
  exact BordismGroup.mk_eq_mk ⟨ofDiffeo (Diffeomorph.refl (𝓡 4) _ ∞)
    (show (A.reverse.double B.reverse).orientation.Preserves (-(A.double B).orientation) id by
      rw [ho]; exact Manifold.Orientation.Preserves.id _)⟩

end BordismPresentation.Signature.Filling

end
