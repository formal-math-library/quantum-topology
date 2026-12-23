/-
Every link is a product of simple tangles.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Sliced
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.FoamCategories.Sl2.SlicedDiagram

/-!
# Every link is a product of simple tangles

Horizontal planes cut a link into simple tangles, each a row of vertical strands, crossings, maxima
and minima.  So every link of Euclidean 3-space is a sliced link diagram: it has a diagram that is
read off a word in the elementary pieces.

## Main results

* `exists_isSliced_isDiagramOf`: every link is the link of a sliced link diagram.
-/

open scoped Manifold

open Diagram Sliced

namespace Checks.SlicedLinks

/-- Every code of a link diagram is read off a sliced link diagram, up to relabelling. -/
theorem exists_isSliced_iso (D : PD) : ∃ w, IsSliced w 0 0 ∧ (toPD w).Iso D := by
  obtain ⟨B, h⟩ := FoamCat.exists_ladder_diagram D (P := fun _ _ _ => True)
    ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  obtain ⟨w, hw, -, hi⟩ := h B le_rfl
  exact ⟨w, hw, hi⟩

/-- **Every link is a product of simple tangles.**  A link of Euclidean 3-space has a diagram that
is read off a word of rows of elementary pieces. -/
theorem exists_isSliced_isDiagramOf {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ w, IsSliced w 0 0 ∧ ∃ o, (toPD w).IsDiagramOf o L := by
  obtain ⟨P, o, D, hP, hD⟩ := PD.exists_isDiagramOf_link L
  obtain ⟨w, hw, hi⟩ := exists_isSliced_iso P
  obtain ⟨e, r, h⟩ := (PD.iso_iff _ _).1 hi.symm
  exact ⟨w, hw, h.mapOrientation o, D, h.presents hP, hD⟩

end Checks.SlicedLinks
