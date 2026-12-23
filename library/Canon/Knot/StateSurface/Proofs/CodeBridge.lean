/-
The code of a diagram as a code with fixed slots, drawn on its link.
-/
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Diagram.ConnectedCode
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Diagram.Reduced
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.CirclePieces

/-!
# A code read off a plane diagram, for the lemmas on all-`A` state surfaces

The lemmas of `Canon/Other/Proofs/Lemmas/Knot/StateSurface` are about codes `Canon.LinkDiagram`
with fixed slots, placed on a link of period one by `Canon.LinkDiagram.Visits`. The translation
`Diagram.PD.toLinkDiagram` of a code that a plane diagram presents is such a code: it is planar, it
is connected and `A`-adequate with the code, its two strands at a crossing lie over that crossing of
the diagram, and its all-`A` circles are those of the code.

## Main results

* `SkeinStructure.StateSurface.exists_visits_of_presents`.
* `SkeinStructure.StateSurface.circleAt_eq_iff_dartCircle`.
-/

noncomputable section

open scoped Manifold
open Set Diagram

namespace SkeinStructure.StateSurface

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The translation of a code that a plane diagram of a link presents is placed on the link of
period one, the two strands of each crossing over one crossing of the diagram, and every crossing
of the diagram is met once. -/
theorem exists_visits_of_presents (h : P.Presents o D) (hD : D.IsProjectionOf L) :
    ∃ (V : (P.toLinkDiagram o).Visits L.toPeriodOne)
      (pt : Fin P.numCrossings → EuclideanSpace ℝ (Fin 2)),
      BijOn pt univ D.crossings ∧
        ∀ c b, L.toPeriodOne.shadow (V.strand (c, b)).1 (V.strand (c, b)).2 =
          coordPairL (pt c) := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨strand, hstrand, hs⟩ := hm.exists_isProjectionVia hD
  refine ⟨⟨hD.isGeneric_toPeriodOne, strand, hs.1, hs.2.1, fun c => (hs.2.2.1 c).1,
    fun c => (hs.2.2.1 c).2.1, fun c => (hs.2.2.1 c).2.2, hs.2.2.2.1, hs.2.2.2.2⟩,
    fun c => D (comp (c, 0)) (par (c, 0)), hm.bijOn, fun c b => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, P.isOver (c, a) = b := by
    have h1 : P.isOver (c, 1) = !P.isOver (c, 0) := by
      simpa using P.isOver_rot c 0
    cases h0 : P.isOver (c, 0) <;> cases b
    exacts [⟨0, h0⟩, ⟨1, by rw [h1, h0]; rfl⟩, ⟨1, by rw [h1, h0]; rfl⟩, ⟨0, h0⟩]
  show L.toPeriodOne.shadow (strand (c, b)).1 (strand (c, b)).2 = _
  rw [← ha, hstrand (c, a), shadow_toPeriodOne hD,
    D.apply_eq_of_sameParam (sameParam_fract (comp (c, a)) (par (c, a))), hm.apply_dart c a]

/-- In a connected code with crossings every component of a drawing of its translation passes
through a crossing. -/
theorem exists_comp_eq_of_isConnected (hc : P.IsConnected) (hn : P.numCrossings ≠ 0)
    {M : Canon.Link} (V : (P.toLinkDiagram o).Visits M) (i : Fin M.numComponents) :
    ∃ x, V.comp x = i := by
  rcases hc with ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h hn
  · by_contra hi
    push Not at hi
    have hfree := V.free
    rw [PD.toLinkDiagram_numFreeCircles, h] at hfree
    have : Nonempty {j : Fin M.numComponents // ∀ x, (V.strand x).1 ≠ j} := ⟨⟨i, hi⟩⟩
    exact Nat.card_pos.ne hfree

/-- A plane diagram presented by a connected code without crossings has one curve, and no
crossing. -/
theorem eq_one_of_isConnected_of_numCrossings_eq_zero (h : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings = 0) : n = 1 ∧ D.crossings = ∅ := by
  obtain ⟨comp, par, hm⟩ := h
  have he : D.crossings = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨c, -, -⟩ := hm.bijOn.surjOn hx
    exact Fin.elim0 (hn ▸ c)
  refine ⟨?_, he⟩
  rcases hc with ⟨-, hl⟩ | ⟨-, hconn⟩
  · have hcard := hm.loops_eq
    simpa [he, hl] using hcard.symm
  · exact Fin.elim0 (hn ▸ hconn.nonempty.some)

/-- A plane diagram presented by a connected code has a curve. -/
theorem nonempty_fin_of_presents (h : P.Presents o D) (hc : P.IsConnected) : Nonempty (Fin n) := by
  by_cases hn : P.numCrossings = 0
  · rw [(eq_one_of_isConnected_of_numCrossings_eq_zero h hc hn).1]
    infer_instance
  · obtain ⟨comp, -, -⟩ := h
    exact ⟨comp (⟨0, Nat.pos_of_ne_zero hn⟩, 0)⟩

/-- Two slots of the translation lie on one circle of the all-`A` state exactly when their darts
lie on one circle of the all-`A` state of the code. -/
theorem circleAt_eq_iff_dartCircle (x y : Fin P.numCrossings × Fin 4) :
    (P.toLinkDiagram o).circleAt x = (P.toLinkDiagram o).circleAt y ↔
      P.dartCircle (fun _ => false) (P.slotDart o x) =
        P.dartCircle (fun _ => false) (P.slotDart o y) := by
  refine Canon.UnorientedDiagram.circleAt_eq_iff_stateSetoid.trans ?_
  rw [P.dartCircle_eq_iff_circleSetoid,
    show (fun _ : P.Crossing => false) = fun c => decide (c ∈ (∅ : Finset P.Crossing)) from
      funext fun c => (decide_eq_false (Finset.notMem_empty c)).symm]
  exact P.generatedSetoid_slotDart_iff o (PD.slotDart_toLinkDiagram_edge P o)
    (P.slotDart_smoothPartner o ∅) x y

end SkeinStructure.StateSurface
