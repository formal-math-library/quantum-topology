/-
A link diagram determines its link.
-/
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.NumberedUnique.Marking
import Canon.Lemmas.Diagram.PresentsNatural

/-!
# A link diagram determines its link

Every code is a diagram of a link, and all links with the same diagram are isotopic.
-/

open scoped Manifold

namespace Checks

open Diagram Knot

/-- **Every oriented code is read off a plane diagram.** -/
theorem exists_presents_planeDiagram (P : PD) (o : P.Orientation) :
    ∃ (k : ℕ) (D : PlaneDiagram k), P.Presents o D := by
  obtain ⟨k, _, D, hD, -⟩ := P.exists_isDiagramOf o
  exact ⟨k, D, hD⟩

/-- **The links of a diagram.**  Every oriented code is a diagram of a link, and the links of which
it is a diagram are those isotopic to this one, up to the numbering of the components. -/
theorem exists_isDiagramOf_iff_isotopicB (P : PD) (o : P.Orientation) :
    ∃ (k : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      ∀ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        P.IsDiagramOf o L' ↔ ∃ σ : Equiv.Perm (Fin k), L'.IsotopicB (L.reindex σ) := by
  obtain ⟨k, L, hL⟩ := P.exists_isDiagramOf o
  refine ⟨k, L, fun L' => ⟨?_, fun ⟨σ, h⟩ => (hL.reindex σ).of_isotopic h.symm⟩⟩
  obtain ⟨D, ⟨c, p, hm⟩, hD⟩ := hL
  rintro ⟨D', ⟨c', p', hm'⟩, hD'⟩
  obtain ⟨σ, -, h⟩ := hm'.exists_isotopicB_reindex hm hD' hD
  exact ⟨σ, h⟩

end Checks
