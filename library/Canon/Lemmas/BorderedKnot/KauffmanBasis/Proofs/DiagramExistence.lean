/-
Every oriented knot has a marked sliced diagram.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Links2.Proofs.SlicedTangle.Code
import Canon.Lemmas.Links3.Proofs.BorderedKnot.LinkedWord
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.DiagramExists

/-!
# Every knot has a marked sliced diagram

The rows of an oriented tangle diagram without ends are a sliced link diagram with one crossing,
maximum or minimum in each row, directed by the strands.  Every oriented link has such a diagram,
and if the link is a knot then the diagram is one closed curve.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.exists_isDiagramOf`: every oriented knot in the 3-sphere has a
  marked sliced diagram.
-/

open scoped Manifold

namespace BorderedKnot.MarkedSlicedDiagram

open CautisKamnitzer Diagram Diagram.Layered Diagram.Sliced
open BorderedKnot.StateSum (IsRowDiagram)

/-- The directions of a layer fit its row. -/
theorem orientedRow_layerRow (l : TangleLayer) : orientedRow (layerRow l)
    (l.cod opposite PEmpty.elim) (l.dom opposite PEmpty.elim) = true := by
  obtain ⟨p, g, q⟩ := l
  have hq : orientedRow (.replicate q.length .id) q q = true := by
    induction q with
    | nil => rfl
    | cons a q ih => simpa [List.replicate_succ, orientedRow] using ih
  induction p with
  | nil =>
    obtain f | x | x | ⟨x, y, o⟩ := g
    · exact f.elim
    · simpa [layerRow, elementaryPiece, orientedRow, Layer.dom, Layer.cod, Piece.dom, Piece.cod]
    · simpa [layerRow, elementaryPiece, orientedRow, Layer.dom, Layer.cod, Piece.dom, Piece.cod]
    · cases o <;>
        simpa [layerRow, elementaryPiece, orientedRow, Layer.dom, Layer.cod, Piece.dom, Piece.cod]
  | cons a p ih =>
    simpa [layerRow, List.replicate_succ, orientedRow, Layer.dom, Layer.cod] using ih

/-- The directions of the lines are an orientation of the rows of an oriented tangle diagram. -/
theorem isOrientation_map_layerRow : ∀ {ls : List TangleLayer} {u v : List Bool},
    IsTanglePath u ls v → IsOrientation (ls.map layerRow).reverse
      (u :: ls.map fun l => l.cod opposite PEmpty.elim).reverse
  | [], _, _, _ => trivial
  | l :: ls, _, _, h => by
    obtain ⟨rfl, h⟩ := h
    have := Published2.Links.SlicedTangle.isOrientation_append_singleton (orientedRow_layerRow l)
      (o := (ls.map fun l => l.cod opposite PEmpty.elim).reverse)
      (by simpa using isOrientation_map_layerRow h)
    simpa using this

/-- Each row of an oriented tangle diagram has one crossing, maximum or minimum. -/
theorem countP_layerRow (l : TangleLayer) :
    (layerRow l).countP (fun e => e ≠ Elementary.id) = 1 := by
  have h : elementaryPiece l.2.1 ≠ Elementary.id := by
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    · simp [elementaryPiece]
    · simp [elementaryPiece]
    · cases o <;> simp [elementaryPiece]
  simp [layerRow, List.countP_replicate, h]

/-- **Every oriented knot in the 3-sphere has a marked sliced diagram.** -/
theorem exists_isDiagramOf
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ D : MarkedSlicedDiagram, D.IsDiagramOf K := by
  obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨D, o, ho, hD⟩ := KernelCalculus.CautisKamnitzer.exists_isDiagramOf L
  have hk : (toPD D.toSliced).IsKnotDiagram := ⟨(toPD D.toSliced).planar.out, hD.numComponents_eq⟩
  have hone : ∀ s ∈ D.toSliced, s.countP (fun e => e ≠ Elementary.id) = 1 := fun s hs => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hs)
    exact countP_layerRow l
  have hd : IsRowDiagram D.toSliced D.lineDirections :=
    ⟨FlatResolution.isSliced_map_layerRow D.2, hone, isOrientation_map_layerRow D.2, fun h => by
      have := hk.2
      rw [h] at this
      revert this
      decide⟩
  exact ⟨⟨D.toSliced, D.lineDirections, ⟨hd.sliced, hd.one_turn⟩, hd.oriented,
    Published3.Links.BorderedKnot.length_leaders_eq_one hd
      ((Published3.Links.BorderedKnot.isKnotDiagram_toPD_iff hd).1 hk)⟩, o, ho, L, hL, hD⟩

end BorderedKnot.MarkedSlicedDiagram
