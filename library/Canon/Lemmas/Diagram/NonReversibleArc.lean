/-
A bottom tangle whose closed diagram does not fit both directions of a link.
-/
import Canon.Diagram.BottomTangle
import Canon.Lemmas.Braid.NonReversible
import Canon.Lemmas.Diagram.SlicedPlanar

/-!
# An arc whose closure has a direction

The closed braid of the word `Braid.NonReversible.word`, cut open below the outermost strand, is an
arc above the bottom line.  From its right end to its left end the arc runs down the braid, and no
link has the closed arc as a diagram in both directions.

## Main results

* `Diagram.Sliced.NonReversible.exists_isDiagramOf`: the closed arc, directed from the right end of
  the arc to its left end, is a diagram of the closed braid.
* `Diagram.Sliced.NonReversible.not_isDiagramOfSphere`: a link with this diagram does not have the
  closed arc as a diagram in the other direction.
-/

open scoped Manifold

namespace Diagram.Sliced.NonReversible

open Braid Elementary

/-- The closed braid of the word `Braid.NonReversible.word`, cut open below the outermost strand. -/
def arc : List (List Elementary) :=
  [[max], [id, max, id], [id, id, max, id, id],
    [crossNeg, id, id, id, id], [crossNeg, id, id, id, id], [crossNeg, id, id, id, id],
    [crossNeg, id, id, id, id], [id, crossPos, id, id, id], [crossNeg, id, id, id, id],
    [crossNeg, id, id, id, id], [id, crossPos, id, id, id], [crossNeg, id, id, id, id],
    [id, crossPos, id, id, id], [id, id, min, id, id], [id, min, id]]

/-- The code of the closed arc is the closure diagram of the braid word, and the arc, from its right
end to its left end, runs down the braid. -/
theorem exists_isIsoVia :
    ∃ (f : (closureDiagram NonReversible.word).Crossing ≃ (toPD (closure arc 1)).Crossing)
      (_ : (closureDiagram NonReversible.word).IsIsoVia (toPD (closure arc 1)) f fun _ => 1),
      ∀ c i, (closureOrientation NonReversible.word).out (c, i) = true ↔
        ∃ k : Fin 1, (dartEnds (closure arc 1)).getD (4 * (f c).val + (i + 1).val) (0, false, 0) ∈
          bottomPath arc k := by
  unfold PD.IsIsoVia
  rw [toPD_eq]
  exact ⟨finCongr (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- **The closed arc is a diagram of the closed braid**, directed from the right end of the arc to
its left end. -/
theorem exists_isDiagramOf {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid NonReversible.word L) :
    ∃ o : (toPD (closure arc 1)).Orientation,
      (∀ d, o.out d = true ↔ ∃ i : Fin 1,
        (dartEnds (closure arc 1)).getD (4 * d.1.val + d.2.val) (0, false, 0) ∈ bottomPath arc i) ∧
        (toPD (closure arc 1)).IsDiagramOf o L := by
  obtain ⟨f, hf, hout⟩ := exists_isIsoVia
  obtain ⟨D, hp, hD⟩ := h.isDiagramOf
  refine ⟨hf.mapOrientation (closureOrientation _), fun d => ?_, D, hf.presents hp, hD⟩
  obtain ⟨⟨c, i⟩, rfl⟩ := hf.dartEquiv.surjective d
  rw [hf.mapOrientation_out]
  exact hout c i

variable {m : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {o o' : (toPD (closure arc 1)).Orientation}

/-- **The closed arc does not fit both directions.** -/
theorem not_isDiagramOfSphere
    (ho : ∀ d, o.out d = true ↔ ∃ i : Fin 1,
      (dartEnds (closure arc 1)).getD (4 * d.1.val + d.2.val) (0, false, 0) ∈ bottomPath arc i)
    (ho' : ∀ d, o'.out d = !o.out d) (h : (toPD (closure arc 1)).IsDiagramOfSphere o K) :
    ¬ (toPD (closure arc 1)).IsDiagramOfSphere o' K := by
  intro h'
  obtain ⟨f, hf, hout⟩ := exists_isIsoVia
  have key : PD.IsoCarrying (toPD (closure arc 1)) (closureDiagram NonReversible.word) o.out
      (closureOrientation NonReversible.word).out := by
    refine ⟨hf.symm.1, _, _, hf.symm.2.1, hf.symm.2.2, fun c i => ?_⟩
    rw [Bool.eq_iff_iff, hout, ho]
    simp
  obtain ⟨L, hL, hd⟩ := h
  refine NonReversible.not_isDiagramOf_upwardOrientation (hd.of_isoCarrying key) ?_
  have h1 := ((h'.isDiagramOf hL).reverse (o' := o) fun d => by rw [ho', Bool.not_not])
  have h2 := (h1.of_isoCarrying key).reverse (o' := upwardOrientation _) fun _ => rfl
  rwa [Knot.Link.reverse_reverse] at h2

end Diagram.Sliced.NonReversible
