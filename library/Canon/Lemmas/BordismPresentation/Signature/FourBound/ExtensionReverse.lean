/-
End cobordisms with the opposite orientation.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.ExtensionIso
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Reverse

/-!
# Reversed end cobordisms

A cobordism with the opposite orientation goes between the reversed manifolds, and extending a
reversed filling by it gives the reversed extension.

## Main definitions and results

* `BordismPresentation.Signature.EndCobordism.reverse`.
* `BordismPresentation.Signature.Filling.nonempty_iso_reverse_extend`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB

variable {Y Y' : ClosedOrientedManifold 3}

/-- A cobordism with the opposite orientation, between the reversed manifolds. -/
def EndCobordism.reverse (H : EndCobordism Y Y') : EndCobordism Y.reverse Y'.reverse where
  carrier := H.carrier
  orientation := -H.orientation
  inMap := H.inMap
  outMap := H.outMap
  isLocalDiffeomorph_inMap := H.isLocalDiffeomorph_inMap
  isLocalDiffeomorph_outMap := H.isLocalDiffeomorph_outMap
  injective_inMap := H.injective_inMap
  injective_outMap := H.injective_outMap
  preserves_inMap := by
    show (Manifold.lineOrientation.prod (-Y.orientation) :
      Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y.carrier)).Preserves (-H.orientation)
        H.inMap
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 H.preserves_inMap
  preserves_outMap := by
    show (Manifold.lineOrientation.prod (-Y'.orientation) :
      Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y'.carrier)).Preserves (-H.orientation)
        H.outMap
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 H.preserves_outMap
  isClosed_image_le := H.isClosed_image_le
  isClosed_image_ge := H.isClosed_image_ge
  exists_disjoint := H.exists_disjoint
  isCompact_compl := H.isCompact_compl

namespace Filling

variable [Nonempty Y.carrier]

/-- **Reversing commutes with extending.** -/
theorem nonempty_iso_reverse_extend (A : Filling Y) (H : EndCobordism Y Y') :
    Nonempty (Iso (A.extend H).reverse (A.reverse.extend H.reverse)) := by
  obtain ⟨F⟩ := nonempty_iso_extend A.reverse H.reverse (A.extend H).reverse
    (A.extendGluing H).inl (A.extendGluing H).inr
    (fun x => Manifold.OpenGluing.isLocalDiffeomorphAt_inl (A.isSmooth_extendGluing H) x)
    (fun z => Manifold.OpenGluing.isLocalDiffeomorphAt_inr (A.isSmooth_extendGluing H) z)
    (A.extendGluing H).inl_injective (A.extendGluing H).inr_injective
    (Manifold.Orientation.preserves_neg_neg_iff.2 (A.preserves_inl_extend H))
    (Manifold.Orientation.preserves_neg_neg_iff.2 (A.preserves_inr_extend H))
    (fun p => A.inr_inMap H p)
    (fun x z h => by
      obtain ⟨p, hp, -⟩ := (A.inl_eq_inr_extend_iff H).1 h
      exact ⟨p, hp⟩)
    (eq_univ_of_forall fun w => by
      obtain ⟨x | z, rfl⟩ := (A.extendGluing H).surjective_proj w
      · exact .inl ⟨x, rfl⟩
      · exact .inr ⟨z, rfl⟩)
    ⟨0, 0, fun t y _ => by rw [add_zero]; rfl⟩
  exact ⟨F.symm⟩

end Filling

end BordismPresentation.Signature

end
