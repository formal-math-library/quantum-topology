/-
The code of a plane diagram seen from the other side of its plane.
-/
import Canon.Lemmas.Diagram.PlaneTurnOver
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.TurnOverDirections

/-!
# The code of a diagram turned over

If the oriented code `(P, o)` is the code of the plane diagram `D`, then the code turned over,
`Diagram.PD.turnOver P`, with the directions `Diagram.PD.Orientation.turnOver o`, is the code of
the plane diagram `D` seen from the other side of the plane: the dart `a` of a crossing sits
where the dart `-a` sat.  A link seen from below is the link after a half turn of space, so the
code turned over is a diagram of the same links.

## Main results

* `Diagram.PD.IsMarking.turnOver`, `Diagram.PD.Presents.turnOver`: the code turned over is the
  code of the plane diagram turned over.
* `Diagram.PD.IsDiagramOf.turnOver`: a diagram of a link in `ℝ³`, turned over, is a diagram of
  the same link.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- A placing of a code on a plane diagram places the code turned over on the plane diagram
turned over: the dart `a` of a crossing of the code turned over sits at the parameter point of
the dart `-a`. -/
theorem IsMarking.turnOver (h : P.IsMarking o D comp par) :
    P.turnOver.IsMarking o.turnOver D.turnOver (fun d => comp (d.1, -d.2))
      (fun d => par (d.1, -d.2)) := by
  have h3 : (-1 : ZMod 4) = 3 := by decide
  have hc1 : ∀ c : P.Crossing, comp (c, 3) = comp (c, 1) := fun c => h.comp_opp (c, 1)
  have hp1 : ∀ c : P.Crossing, par (c, 3) = par (c, 1) := fun c => h.par_opp (c, 1)
  refine ⟨fun d => ?_, fun c => ⟨?_, ?_⟩, fun c => ?_, fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · have e : ((P.turnOver.opp d).1, -(P.turnOver.opp d).2) = P.opp (d.1, -d.2) := by
      have key : ∀ i : ZMod 4, -(i + 2) = -i + 2 := by decide
      exact Prod.ext rfl (key d.2)
    show comp ((P.turnOver.opp d).1, -(P.turnOver.opp d).2) = comp (d.1, -d.2) ∧
      par ((P.turnOver.opp d).1, -(P.turnOver.opp d).2) = par (d.1, -d.2)
    rw [e]
    exact ⟨h.comp_opp _, h.par_opp _⟩
  · show D.turnOver (comp (c, -0)) (par (c, -0)) = D.turnOver (comp (c, -1)) (par (c, -1))
    rw [neg_zero, h3, hc1, hp1, PlaneDiagram.turnOver_apply_eq_iff]
    exact h.apply_eq c
  · show ¬ SameParam (comp (c, -0)) (comp (c, -1)) (par (c, -0)) (par (c, -1))
    rw [neg_zero, h3, hc1, hp1]
    exact h.not_sameParam c
  · show P.turnOver.oddOver c = true ↔ D.turnOver.IsOver (comp (c, -1)) (par (c, -1))
    have hodd : P.turnOver.oddOver c = !P.oddOver c := by
      show (!P.isOver (c, -1)) = !P.isOver (c, 1)
      rw [h3, P.isOver_eq c 3, P.isOver_eq c 1]
      rfl
    rw [h3, hc1, hp1, hodd, PlaneDiagram.turnOver_isOver_iff, ← h.oddOver_iff c]
    have hcr : ∃ j t, D (comp (c, 1)) (par (c, 1)) = D j t ∧
        ¬ SameParam (comp (c, 1)) j (par (c, 1)) t :=
      ⟨comp (c, 0), par (c, 0), (h.apply_eq c).symm, fun h' => h.not_sameParam c h'.symm⟩
    rw [and_iff_right hcr]
    cases P.oddOver c <;> simp
  · show o.out (c, -0) = o.out (c, -1) ↔ 0 < planeDet
      (deriv (D.turnOver (comp (c, -0))) (par (c, -0)))
      (deriv (D.turnOver (comp (c, -1))) (par (c, -1)))
    have hout : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    have hne := D.planeDet_deriv_ne_zero (h.apply_eq c) (h.not_sameParam c)
    have hiff := h.out_eq_iff c
    rw [neg_zero, h3, hc1, hp1, hout, PlaneDiagram.deriv_turnOver, PlaneDiagram.deriv_turnOver,
      planeDet_planeFlip, Left.neg_pos_iff]
    constructor
    · intro h1
      refine lt_of_le_of_ne (not_lt.1 fun h2 => ?_) hne
      rw [hiff.2 h2] at h1
      cases h0 : o.out (c, 1) <;> rw [h0] at h1 <;> simp at h1
    · intro h1
      have h2 : o.out (c, 0) ≠ o.out (c, 1) := fun h2 => lt_asymm h1 (hiff.1 h2)
      revert h2
      cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp
  · have hf : (fun c : P.turnOver.Crossing => D.turnOver (comp (c, -0)) (par (c, -0))) =
        planeFlip ∘ fun c : P.Crossing => D (comp (c, 0)) (par (c, 0)) := by
      funext c
      rw [neg_zero]
      rfl
    show Set.BijOn (fun c : P.turnOver.Crossing => D.turnOver (comp (c, -0)) (par (c, -0)))
      Set.univ D.turnOver.crossings
    rw [hf, PlaneDiagram.crossings_turnOver]
    exact (planeFlip.injective.injOn.bijOn_image).comp h.bijOn
  · have hd' : o.out (d.1, -d.2) = true := hd
    obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 (d.1, -d.2) hd'
    have e : ((P.turnOver.edge d).1, -(P.turnOver.edge d).2) = P.edge (d.1, -d.2) :=
      Prod.ext rfl (neg_neg _)
    refine ⟨δ, hδ, ?_, fun θ hθ => ?_⟩
    · show SameParam (comp ((P.turnOver.edge d).1, -(P.turnOver.edge d).2)) (comp (d.1, -d.2))
        (par ((P.turnOver.edge d).1, -(P.turnOver.edge d).2)) (par (d.1, -d.2) + δ)
      rw [e]
      exact hs
    · show D.turnOver (comp (d.1, -d.2)) (par (d.1, -d.2) + θ) ∉ D.turnOver.crossings
      rw [PlaneDiagram.turnOver_apply_mem_crossings_iff]
      exact hfree θ hθ
  · show P.loops = Nat.card {i : Fin k // ∀ t, D.turnOver i t ∉ D.turnOver.crossings}
    rw [h.loops_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i => forall_congr' fun t =>
      not_congr (D.turnOver_apply_mem_crossings_iff i t).symm)

/-- The code of a plane diagram, turned over, is the code of the plane diagram turned over. -/
theorem Presents.turnOver (h : P.Presents o D) : P.turnOver.Presents o.turnOver D.turnOver := by
  obtain ⟨comp, par, hm⟩ := h
  exact ⟨_, _, hm.turnOver⟩

/-- **A diagram turned over is a diagram of the same link.**  If the oriented code `(P, o)` is a
diagram of the link `L` in `ℝ³`, so is the code turned over, with the same directions. -/
theorem IsDiagramOf.turnOver
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) : P.turnOver.IsDiagramOf o.turnOver L := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D.turnOver, h1.turnOver, h2.turnOver⟩

end PD

end Diagram
