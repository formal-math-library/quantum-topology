/-
Uniqueness of the comparisons of a code that are coloured and twisted.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourLifts
import Canon.Bridge.Proofs.Export.LinkHom.ComparisonUnits

/-!
# Comparisons are determined by their colours and their twist

Two comparisons over the Gaussian integers that are coloured at every state by one canonical
colouring differ by one unit, and it is one where both have the value one under the twist.

## Main result

* `Export.formalComparison_eq_of_isComparisonAt`: coloured and twisted comparisons are equal.
-/

noncomputable section

open CategoryTheory
open Canon (LinkDiagram)
open Canon.LinkHomology (PointColouring IsCanonicalColour)
open Canon.VirtualTangleDiagram (ofLinkDiagram)
open Canon.ClarkMorrisonWalker

attribute [local instance] Mat_.linear

namespace Export

variable {D : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {k : PointColouring D}
  {κ κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}

/-- **Coloured and twisted comparisons are equal.** -/
theorem formalComparison_eq_of_isComparisonAt
    {hk : IsCanonicalColour D (ofLinkDiagram D).orientedLayer.1 k}
    (hκ : IsComparisonAt hk κ) (hκ' : IsComparisonAt hk κ') : κ' = κ := by
  obtain ⟨u, hu⟩ := exists_unit_iso_hom_eq (show (gaussianUnitI : GaussianInt) ^ 2 = -1 by decide)
    hκ.isColouredAt hκ'.isColouredAt
  have hone : u = 1 := by
    have : IsEmpty (disorientedSmoothing D (ofLinkDiagram D).orientedLayer.1).Mark :=
      isEmpty_mark_orientedLayer
    have h := (congrArg (fun f => homColour (hk.colourCycle hD).colour (fun _ => false) f)
      (hu (ofLinkDiagram D).orientedLayer.1)).trans (homColour_smul _ _ _ _)
    have a' : homColour (hk.colourCycle hD).colour (fun _ => false)
        (κ'.iso (ofLinkDiagram D).orientedLayer.1).hom = 1 :=
      (hκ'.isTwistedAt.hom_eq _).trans (if_pos rfl)
    have a : homColour (hk.colourCycle hD).colour (fun _ => false)
        (κ.iso (ofLinkDiagram D).orientedLayer.1).hom = 1 :=
      (hκ.isTwistedAt.hom_eq _).trans (if_pos rfl)
    refine Units.ext (GaussianInt.toComplex_inj.1 ?_)
    rw [Units.val_one, _root_.map_one]
    exact ((mul_one _).symm.trans (congrArg (_ * ·) a.symm)).trans (h.symm.trans a')
  obtain ⟨iso, me, hm, hi⟩ := κ
  obtain ⟨iso', me', hm', hi'⟩ := κ'
  have hiso : iso' = iso := funext fun B =>
    Iso.ext ((hu B).trans (by rw [hone, Units.val_one, one_smul]))
  subst hiso
  rfl

end Export

end
