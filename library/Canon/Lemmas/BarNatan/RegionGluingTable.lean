/-
Numberings of the regions of a composite diagram, checked on a table.
-/
import Canon.BarNatan.TangleComposite

/-!
# Numberings of the regions of a composite diagram, checked on a table

That regions are glued along the seams alone is a condition on all colourings of the regions with
two colours.  For explicit diagrams a table is enough that names one region of each number, if
every other region borders the named one along a seam.

## Main results

* `BarNatan.OrientedPlanarArcCode.IsRegionGluing.of_table`: a numbering with such a table.
-/

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode (Fin d) ss s} {T : ∀ i, OrientedTangleDiagram (ss i)}

/-- A map that agrees across the seams numbers the regions of the composite diagram if every
region is the one that a table `g` names for its number, or borders that one along a seam. -/
theorem IsRegionGluing.of_table {m : ℕ} {J : D.PieceRegion T → Fin m} (g : Fin m → D.PieceRegion T)
    (hg : ∀ r, J (g r) = r)
    (hseam : ∀ i p, J (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))) = J (Sum.inr
      ⟨i, (T i).region (rotPerm (Fin (T i).numCrossings) _ (ss i).length (Sum.inl p))⟩))
    (hbase : ∀ i, J (Sum.inl (D.toPlanarArcCode.base (some i))) = J (Sum.inr ⟨i, (T i).base none⟩))
    (h : ∀ x, g (J x) = x ∨ ∃ i p, g (J x) = Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩)) ∧
      Sum.inr ⟨i, (T i).region (rotPerm (Fin (T i).numCrossings) _ (ss i).length (Sum.inl p))⟩ = x) :
    D.IsRegionGluing T J := by
  refine ⟨fun r => ⟨g r, hg r⟩, hseam, hbase, fun f hf _ x y hxy => ?_⟩
  have key : ∀ x, f (g (J x)) = f x := by
    intro x
    rcases h x with h | ⟨i, p, h₁, h₂⟩
    · rw [h]
    · rw [h₁, hf, h₂]
  rw [← key x, hxy, key]

end BarNatan.OrientedPlanarArcCode
