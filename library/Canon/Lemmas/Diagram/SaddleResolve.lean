/-
The smoothings of the saddle crossing are codes of the plane diagram.
-/
import Canon.Lemmas.Diagram.SaddleLoops

/-!
# The two smoothings of a crossing at a saddle

Let a code `Q` be placed on a plane diagram `D` off a disc, the crossing `c` on the boundary
circle (`Diagram.PD.IsSaddleMarking`), and let `D` consist, in the disc, of the two arcs of the
smoothing `b` of `c` (`Diagram.PD.HasSaddleArcs`).  Then the smoothing `Q.resolve c b` is a code
of `D`, with every dart at its place (`Diagram.PD.IsSaddleMarking.isMarking_resolve`).
-/

open Metric Set

namespace Diagram

namespace PD

variable {k : ℕ} {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool} {D : PlaneDiagram k}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {comp : Q.Dart → Fin k} {par : Q.Dart → ℝ}

/-- The elements with a property `A` are those with `A` and `B` and those with `A` and not `B`. -/
theorem natCard_and_add_natCard_and_not {α : Type*} [Finite α] (A B : α → Prop) :
    Nat.card {i // A i ∧ B i} + Nat.card {i // A i ∧ ¬ B i} = Nat.card {i // A i} := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun z => z.elim (fun i => ⟨i.1, i.2.1⟩) (fun i => ⟨i.1, i.2.1⟩)
      invFun := fun i => if hB : B i.1 then Sum.inl ⟨i.1, i.2, hB⟩ else Sum.inr ⟨i.1, i.2, hB⟩
      left_inv := by
        rintro (⟨i, hA, hB⟩ | ⟨i, hA, hB⟩)
        · simp [hB]
        · simp [hB]
      right_inv := by
        rintro ⟨i, hA⟩
        by_cases hB : B i
        · simp [hB]
        · simp [hB] }

/-- From a dart at the saddle crossing at which a curve enters the disc, the curve runs through
the disc and along the next arc of the code to the other end of this arc. -/
theorem IsSaddleMarking.runsTo_edge_smooth (h : Q.IsSaddleMarking c out D x r comp par) {b : Bool}
    (ha : Q.HasSaddleArcs c b D x r comp par) {y : Q.Dart} (hy : y.1 = c) (ho : out y = false) :
    D.RunsTo (comp y) (par y) (comp (Q.edge (Q.smooth (fun _ => b) y)))
      (par (Q.edge (Q.smooth (fun _ => b) y))) := by
  have h2 : out (Q.smooth (fun _ => b) y) = true := by
    rw [h.out_smooth b hy, ho]
    rfl
  have h3 := h.runsTo_edge h2
  have hx : D (comp (Q.smooth (fun _ => b) y)) (par (Q.smooth (fun _ => b) y)) ∉ D.crossings :=
    h.notMem_crossings ((Q.smooth_fst _ y).trans hy)
  rcases h.eq_zero_or_two hy ho with rfl | rfl
  · exact (h.runsTo_smooth ha (Or.inl rfl)).trans hx h3
  · exact (h.runsTo_smooth ha (Or.inr rfl)).trans hx h3

/-- From a dart away from the saddle crossing at which it leaves, a curve runs to the place of
the other end of the arc of the smoothing. -/
theorem IsSaddleMarking.runsTo_resolveEdge (h : Q.IsSaddleMarking c out D x r comp par) {b : Bool}
    (ha : Q.HasSaddleArcs c b D x r comp par) {d : Q.Dart} (hd : d.1 ≠ c) (ho : out d = true) :
    D.RunsTo (comp d) (par d) (comp (Q.resolveEdge c b d)) (par (Q.resolveEdge c b d)) := by
  have h0 := h.runsTo_edge ho
  have hout1 : out (Q.edge d) = false := by
    rw [h.out_edge, ho]
    rfl
  by_cases h1 : (Q.edge d).1 = c
  · have h01 := h0.trans (h.notMem_crossings h1) (h.runsTo_edge_smooth ha h1 hout1)
    by_cases h2 : (Q.edge (Q.smooth (fun _ => b) (Q.edge d))).1 = c
    · rw [Q.resolveEdge_of_edge_of_edge c b d hd h1 h2]
      have hout2 : out (Q.edge (Q.smooth (fun _ => b) (Q.edge d))) = false := by
        rw [h.out_edge, h.out_smooth b h1, hout1]
        rfl
      exact h01.trans (h.notMem_crossings h2) (h.runsTo_edge_smooth ha h2 hout2)
    · rw [Q.resolveEdge_of_edge c b d hd h1 h2]
      exact h01
  · rw [Q.resolveEdge_of_ne c b d hd h1]
    exact h0

/-- **The smoothings of the saddle crossing are codes of the diagram.**  Let the code `Q` be
placed on `D` off a disc, with the crossing `c` on the boundary circle, and let `D` consist, in
the disc, of the two arcs of the smoothing `b` of `c`.  Then the smoothing `Q.resolve c b`, with
the directions `out`, is placed on `D`: every dart keeps its place. -/
theorem IsSaddleMarking.isMarking_resolve (h : Q.IsSaddleMarking c out D x r comp par) {b : Bool}
    (ha : Q.HasSaddleArcs c b D x r comp par) (o : (Q.resolve c b).Orientation)
    (ho : ∀ u, o.out u = out (Q.resolveDart c b u)) :
    (Q.resolve c b).IsMarking o D (fun u => comp (Q.resolveDart c b u))
      (fun u => par (Q.resolveDart c b u)) := by
  refine ⟨fun u => ?_, fun c' => ?_, fun c' => ?_, fun c' => ?_, ?_, fun u hu => ?_, ?_⟩
  · exact h.opp (Q.resolveDart c b u) (Q.resolveDart_fst_ne c b u)
  · exact h.point (skip c c') (skip_ne c c')
  · exact h.isOver (skip c c') (skip_ne c c')
  · rw [ho, ho]
    exact h.hand (skip c c') (skip_ne c c')
  · refine ⟨fun c' _ => h.bij.mapsTo (skip_ne c c'), fun c₁ _ c₂ _ heq => ?_, fun p hp => ?_⟩
    · exact skip_injective c (h.bij.injOn (skip_ne c c₁) (skip_ne c c₂) heq)
    · obtain ⟨c₁, hc₁, rfl⟩ := h.bij.surjOn hp
      exact ⟨unskip c c₁ hc₁, mem_univ _, by simp only [resolveDart, skip_unskip]⟩
  · rw [ho] at hu
    have hrun := h.runsTo_resolveEdge ha (Q.resolveDart_fst_ne c b u) hu
    rw [← Q.resolveDart_edge c b u] at hrun
    exact hrun
  · show Q.loops + Q.resolveLoops c b = _
    rw [h.loops, h.resolveLoops_eq_natCard ha, add_comm,
      ← natCard_and_add_natCard_and_not (fun i => ∀ t, D i t ∉ D.crossings)
        (fun i => ∃ t, D i t ∈ closedBall x r)]
    exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      and_congr_right fun _ => not_exists.symm))

end PD

end Diagram
