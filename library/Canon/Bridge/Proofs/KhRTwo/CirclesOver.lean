/-
Every circle of every state of a drawn link passes over a part of the plane.
-/
import Canon.Bridge.Proofs.KhRTwo.Compare
import Canon.Bridge.Proofs.KhRTwo.Drawings
import Canon.Bridge.Proofs.KhRTwo.States

/-!
# Circles over a part of the plane

If an open part of the plane contains all crossings of a drawn link and a point under each
component, every circle of every state of the diagram has a marked point over it.

## Main results

* `KhRTwo.exists_isOver_of_isOpen`.
-/

noncomputable section

open Set Canon Canon.LinkHomology

namespace KhRTwo

variable {Z : Canon.DrawnDiagram} {S : Set (ℝ × ℝ)}

/-- A strand that leaves a crossing in an open part of the plane runs over this part. -/
theorem exists_isOver_outSlot (hS : IsOpen S) (x : Fin Z.diagram.numCrossings × Bool)
    (hx : Z.drawing.crossingPoint x.1 ∈ S) :
    ∃ y ∈ S, IsOver Z (.inl (x.1, Z.diagram.outSlot x.1 x.2)) y := by
  obtain ⟨-, -, -, -, δ, hδ, -, -, hgap⟩ := Z.drawing.next x.1 x.2
  set i := (Z.drawing.strand x).1
  set s := (Z.drawing.strand x).2
  rw [← shadow_strand Z.drawing x] at hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hS.preimage (continuous_shadow Z.link i)) s hx
  obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hδ hε)
  rw [lt_min_iff] at hu'
  have hno : ¬Z.link.IsDoublePoint (i, s + u) := hgap _ ⟨by linarith, by linarith⟩
  refine ⟨Z.link.shadow i (s + u), hball ?_, i, s + u, rfl, hno, fun col circ hcol => ?_⟩
  · simpa [abs_of_pos hu] using hu'.2
  · have h := hcol.gap i s u hu fun v hv => hgap v ⟨hv.1, hv.2.trans (by linarith)⟩
    rw [← hcol.through i _ hno] at h
    exact (congrArg col (slotEnd_outSlot Z.drawing x)).trans h

/-- **Every circle of every state passes over `S`**, if this part of the plane is open, contains the
crossings and lies under some point of each component. -/
theorem exists_isOver_of_isOpen (hS : IsOpen S) (hcross : ∀ x, Z.drawing.crossingPoint x ∈ S)
    (hcomp : ∀ i, ∃ s, Z.link.shadow i s ∈ S) (B : Finset (Fin Z.diagram.numCrossings))
    (k : Z.diagram.toUnorientedDiagram.Circle B) :
    ∃ q, ∃ y ∈ S, IsOver Z q y ∧ markedCircle q B = k := by
  obtain ⟨z | k, rfl⟩ := markedCircle_surjective B k
  · obtain ⟨x, hx⟩ := exists_outSlot Z.diagram z
    obtain ⟨y, hy, hq⟩ := exists_isOver_outSlot hS x (hcross x.1)
    refine ⟨_, y, hy, hq, (circleThrough_eq_iff B).2 ?_⟩
    rcases hx with rfl | hx
    exacts [.refl _, .symm _ _ (.rel _ _ (.inl hx))]
  · obtain ⟨s, hs⟩ := hcomp (Z.drawing.freeCircle k).1
    have hfree := not_isDoublePoint_freeCircle Z.drawing k
    exact ⟨.inr k, _, hs, ⟨_, s, rfl, hfree s, fun col circ hcol =>
      (hcol.circle _ s true hfree).symm⟩, rfl⟩

end KhRTwo

end
