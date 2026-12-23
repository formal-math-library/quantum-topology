/-
The saddle from one circle to two, as an example for chain maps of steps.
-/
import Canon.Lemmas.ClarkMorrisonWalker.IslandExample

/-!
# A saddle that splits a circle

A hole with four marked points, closed outside by two arcs: the two parallel strands in it make
one circle and the two strands that turn back make two.

## Main definitions

* `ClarkMorrisonWalker.SaddleExample.code`, `flat`, `turnback`: the disk and the two pictures.
* `ClarkMorrisonWalker.SaddleExample.flatFrame`, `turnbackFrame`: the two diagrams.
-/

namespace ClarkMorrisonWalker.SaddleExample

open BarNatan IslandExample

/-- The disk with one hole of four marked points, joined in pairs by arcs. -/
def code : OrientedPlanarArcCode (Fin (0 + 1))
    (withActiveString [true, false, true, false] noStrings) [] :=
  .mk (.mk { pair := fun
                | Sum.inl q => q.elim0
                | Sum.inr ⟨⟨0, _⟩, p⟩ =>
                  Sum.inr ⟨0, (![1, 0, 3, 2] : Fin 4 → Fin 4) p⟩
                | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)
             pair_pair := by decide
             pair_ne := by decide
             loops := 0 } 3
      (fun
        | Sum.inl q => q.elim0
        | Sum.inr ⟨⟨0, _⟩, p⟩ => (![2, 0, 2, 1] : Fin 4 → Fin 3) p
        | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega))
      (fun _ => 2) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- Two parallel strands. -/
abbrev flat : OrientedTangleDiagram [true, false, true, false] := OrientedTangleDiagram.flat true

/-- Two strands that turn back. -/
abbrev turnback : OrientedTangleDiagram [true, false, true, false] :=
  OrientedTangleDiagram.turnback true

/-- The regions of the one circle. -/
def flatRegion : code.PieceRegion (withActive flat others) → Fin 2
  | Sum.inl r => (![1, 1, 0] : Fin 3 → Fin 2) r
  | Sum.inr ⟨⟨0, _⟩, r⟩ => (![1, 0, 0] : Fin 3 → Fin 2) r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The regions of the two circles. -/
def turnbackRegion : code.PieceRegion (withActive turnback others) → Fin 3
  | Sum.inl r => (![2, 0, 1] : Fin 3 → Fin 3) r
  | Sum.inr ⟨⟨0, _⟩, r⟩ => (![2, 1, 0] : Fin 3 → Fin 3) r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024

/-- It is a numbering of the regions. -/
theorem isRegionGluing_flat : code.IsRegionGluing (withActive flat others) flatRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- It is a numbering of the regions. -/
theorem isRegionGluing_turnback :
    code.IsRegionGluing (withActive turnback others) turnbackRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- Two parallel strands close up to one curve, two strands that turn back to two. -/
theorem card_seamLoop : Fintype.card (code.SeamLoop (withActive flat others)) = 1 ∧
    Fintype.card (code.SeamLoop (withActive turnback others)) = 2 := by
  decide +kernel

/-- A numbering of the curve through seams. -/
noncomputable abbrev flatSeam : Fin (Fintype.card (code.SeamLoop (withActive flat others))) ≃
    code.SeamLoop (withActive flat others) :=
  (Fintype.equivFin _).symm

/-- A numbering of the curves through seams. -/
noncomputable abbrev turnbackSeam :
    Fin (Fintype.card (code.SeamLoop (withActive turnback others))) ≃
      code.SeamLoop (withActive turnback others) :=
  (Fintype.equivFin _).symm

/-- The one circle. -/
noncomputable abbrev flatFrame : OrientedTangleDiagram [] :=
  code.composite (withActive flat others) flatRegion flatSeam isRegionGluing_flat

/-- The two circles. -/
noncomputable abbrev turnbackFrame : OrientedTangleDiagram [] :=
  code.composite (withActive turnback others) turnbackRegion turnbackSeam isRegionGluing_turnback

instance : IsEmpty (Fin flatFrame.numCrossings) :=
  Fintype.card_eq_zero_iff.1 ((Fintype.card_fin _).trans (by
    show ∑ j, (withActive flat others j).numCrossings = 0
    decide +kernel))

instance : IsEmpty (Fin turnbackFrame.numCrossings) :=
  Fintype.card_eq_zero_iff.1 ((Fintype.card_fin _).trans (by
    show ∑ j, (withActive turnback others j).numCrossings = 0
    decide +kernel))

/-- Every marked point lies on the one curve. -/
theorem exists_flatLoop (z : ArcEnd (Fin (0 + 1))
      (fun j => (withActiveString [true, false, true, false] noStrings j).length) 0) :
    ∃ δ : code.SeamLoop (withActive flat others), Quotient.mk _ (Sum.inl z) = δ.1 := by
  revert z; decide +kernel

/-- Each of the two curves passes a marked point. -/
theorem exists_turnbackPoint (δ : code.SeamLoop (withActive turnback others)) :
    ∃ z, Quotient.mk _ (Sum.inl z) = δ.1 := by
  revert δ; decide +kernel

end ClarkMorrisonWalker.SaddleExample
