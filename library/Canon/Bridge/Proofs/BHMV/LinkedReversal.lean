/-
Reversal of extended bordisms with links in the other part of the library.
-/
import Canon.Bridge.Proofs.BHMV.Maslov
import Canon.Bridge.Proofs.Bordism.LinkedGluing
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# Reversed extended bordisms with links

Reversal keeps the space and the link, changes the orientation and the sign of the weight and
exchanges the collars; so it commutes, up to equivalence, with the passage to linked bordisms.

## Main results

* `BordismB.ExtendedBordismB.toLinked_reverse_isEquivalent`: reversal of linked bordisms.
* `BordismB.ExtendedBordismB.IsGluing.toLinked_comp_reverse_isEquivalent`: a gluing with a
  reversed extended bordism, as the sesquilinear form of the field theory needs it.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace BordismB.ExtendedBordismB

variable {M N : ExtendedSurface}

/-- **The linked bordism of a reversed extended bordism** is the reversed linked bordism. -/
theorem toLinked_reverse_isEquivalent (W : ExtendedBordismB M N)
    (K : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    (W.reverse.toLinked K).IsEquivalent (W.toLinked K).reverse := by
  have ho : (OverCollarModel.orientation W.toBordismB.carrier (-W.toBordismB.orientation)).toOther =
      -(OverCollarModel.orientation W.toBordismB.carrier W.toBordismB.orientation).toOther := by
    rw [OverCollarModel.orientation, Manifold.ModelChange.orientation_neg,
      Manifold.Orientation.toOther_neg]
  refine Canon.LinkedBordism.isEquivalent_of_support_eq rfl (Diffeomorph.refl _ _ _) ?_
    (fun _ => .rfl) (fun _ => .rfl) ?_
  · show Canon.IsOrientationPreserving
      (OverCollarModel.orientation W.toBordismB.carrier (-W.toBordismB.orientation)).toOther
      (-(OverCollarModel.orientation W.toBordismB.carrier W.toBordismB.orientation).toOther) id
    rw [ho]
    exact Canon.isOrientationPreserving_id _
  · exact (congrArg (fun f => f '' _) (tangentMap_id (I := Canon.collarModel 2)
      (M := W.toBordismB.toOther.carrier))).trans (Set.image_id _)

/-- A gluing with a reversed extended bordism and the union of the links is the composite with
the reversed linked bordism. -/
theorem IsGluing.toLinked_comp_reverse_isEquivalent {P : ExtendedSurface}
    {W₁ : ExtendedBordismB M N} {W₂ : ExtendedBordismB P N} {X : ExtendedBordismB M P}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂.reverse X j₁ j₂)
    {K₁ : FramedLink (𝓡∂ (2 + 1)) W₁.toBordismB.carrier}
    {K₂ : FramedLink (𝓡∂ (2 + 1)) W₂.toBordismB.carrier}
    {K : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hK : (K : Set X.toBordismB.carrier) =
      j₁ '' (K₁ : Set W₁.toBordismB.carrier) ∪ j₂ '' (K₂ : Set W₂.toBordismB.carrier)) :
    ((W₁.toLinked K₁).comp (W₂.toLinked K₂).reverse).IsEquivalent (X.toLinked K) :=
  ((Canon.LinkedBordism.IsEquivalent.refl _).comp
    (W₂.toLinked_reverse_isEquivalent K₂).symm).trans (h.toLinked_comp_isEquivalent hK)

end BordismB.ExtendedBordismB

end
