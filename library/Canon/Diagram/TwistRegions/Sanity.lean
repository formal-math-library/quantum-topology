/-
Tests for twist regions and two-edge loops.
-/
import Canon.Diagram.Adequate
import Canon.Diagram.Alternating
import Canon.Diagram.Montesinos
import Canon.Diagram.Prime
import Canon.Diagram.Reduced
import Canon.Diagram.TwistRegions
import Canon.Lemmas.Diagram.PrimeAlternating

/-!
# Tests for `Diagram.PD.SameTwistRegion` and `Diagram.PD.TwoEdgeLoopsInTwistRegions`

The three bands of three crossings of `P(3, 3, 3)` are its three twist regions and every
two-edge loop lies in one of them, the first and the last crossing of a band being linked by a
chain of two bigons.  The twist knot `J(2, 3)` has two twist regions, of two and of three crossings.
In `P(-1, -2, -1, -2)` the two bands of one crossing are twist regions by themselves and their edges
are parallel in the all-`A` state graph, so this connected, prime, reduced, alternating diagram
fails the condition; its mirror image satisfies it.

A crossing on no bigon is a twist region by itself.  In an `A`-adequate diagram every bigon is
alternating, so that the twist regions are the chains of alternating bigons of the source.
-/

namespace Diagram.TwistRegionsSanity

open Diagram

/-- Being in one twist region is an equivalence relation. -/
theorem sameTwistRegion_equivalence (D : PD) : Equivalence D.SameTwistRegion :=
  Relation.EqvGen.is_equivalence _

/-- A function that is constant on each bigon is constant on each twist region. -/
theorem eq_of_sameTwistRegion {D : PD} {α : Type*} (f : D.Crossing → α)
    (hf : ∀ c c', D.BoundBigon c c' → f c = f c') {c c' : D.Crossing}
    (h : D.SameTwistRegion c c') : f c = f c' := by
  induction h with
  | rel x y h => exact hf x y h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- A crossing that is a corner of no bigon is a twist region by itself. -/
theorem eq_of_forall_not_boundBigon {D : PD} {c c' : D.Crossing}
    (hc : ∀ x, ¬ D.BoundBigon c x ∧ ¬ D.BoundBigon x c) (h : D.SameTwistRegion c c') : c' = c := by
  have key : (c = c) = (c' = c) := eq_of_sameTwistRegion (fun x => x = c) (fun x y hxy =>
    propext ⟨fun hx => absurd (hx ▸ hxy) (hc y).1, fun hy => absurd (hy ▸ hxy) (hc x).2⟩) h
  exact key.mp rfl

/-- The twist regions depend on the curves of the diagram alone: the mirror image, with all
crossings changed, has the same twist regions. -/
theorem sameTwistRegion_mirror {D : PD} {c c' : D.Crossing} :
    D.mirror.SameTwistRegion c c' ↔ D.SameTwistRegion c c' :=
  Iff.rfl

/-- In an `A`-adequate diagram every bigon is alternating: along each of its two sides one passes
from over to under.  Otherwise the all-`A` smoothing would close the bigon off at one corner and
leave it open at the other, where the edge of the state graph would be a loop. -/
theorem isOver_edge_of_isAAdequate {D : PD} (h : D.IsAAdequate) {d : D.Dart}
    (hd : D.nextCorner (D.nextCorner d) = d) : D.isOver (D.edge d) = !D.isOver d := by
  have hne : ∀ d : D.Dart,
      D.dartCircle (fun _ => false) d ≠ D.dartCircle (fun _ => false) (D.rot (D.rot d)) := by
    rintro ⟨c, i⟩ hi
    have h1 := D.sym2_dartCircle_opp (fun _ => false) c i
    rw [show ((c, i + 2) : D.Dart) = D.rot (D.rot (c, i)) by simp [PD.rot, add_assoc]; rfl, ← hi]
      at h1
    rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact (D.stateGraph_loopless_iff _).1 h c (h2.symm.trans h3)
    · exact (D.stateGraph_loopless_iff _).1 h c (h3.symm.trans h2)
  have key : ∀ d : D.Dart, D.nextCorner (D.nextCorner d) = d → D.isOver d = true →
      D.isOver (D.edge d) = false := by
    intro d hd ho
    by_contra he
    rw [Bool.not_eq_false] at he
    rw [D.nextCorner_apply, D.nextCorner_apply] at hd
    have h1 : D.dartCircle (fun _ => false) (D.edge (D.rot (D.edge d))) =
        D.dartCircle (fun _ => false) d := by
      have h2 := D.dartCircle_smooth_self (fun _ => false) (D.edge (D.rot (D.edge d)))
      rw [D.smooth_isOver _ (by
        have h3 := D.isOver_rot_eq_not (D.edge (D.rot (D.edge d)))
        rw [hd, ho] at h3
        simpa using h3), hd] at h2
      exact h2.symm
    rw [D.dartCircle_edge_self] at h1
    have h2 := D.dartCircle_smooth_self (fun _ => false) (D.rot (D.edge d))
    rw [D.smooth_isOver _ (by rw [D.isOver_rot_eq_not, he]; rfl)] at h2
    exact hne (D.edge d) (by rw [h2, h1, D.dartCircle_edge_self])
  cases ho : D.isOver d with
  | true => exact key d hd ho
  | false =>
    by_contra he
    have h1 := key (D.nextCorner d) (by rw [hd]) (by
      rw [D.nextCorner_apply, D.isOver_rot_eq_not]
      simpa using he)
    have h2 := D.isOver_rot_eq_not (D.edge (D.nextCorner d))
    rw [← D.nextCorner_apply, hd, ho, h1] at h2
    exact Bool.false_ne_true h2

/-- The source's twist regions.  In an `A`-adequate diagram the twist regions are the maximal
chains of alternating bigons, those along whose two sides one passes from over to under. -/
theorem sameTwistRegion_iff_of_isAAdequate {D : PD} (h : D.IsAAdequate) {c c' : D.Crossing} :
    D.SameTwistRegion c c' ↔ Relation.EqvGen (fun c c' => ∃ d : D.Dart, d.1 = c ∧
      (D.nextCorner d).1 = c' ∧ D.nextCorner (D.nextCorner d) = d ∧
        D.isOver (D.edge d) ≠ D.isOver d ∧
          D.isOver (D.edge (D.nextCorner d)) ≠ D.isOver (D.nextCorner d)) c c' := by
  have hb : ∀ x y, D.BoundBigon x y ↔ ∃ d : D.Dart, d.1 = x ∧ (D.nextCorner d).1 = y ∧
      D.nextCorner (D.nextCorner d) = d ∧ D.isOver (D.edge d) ≠ D.isOver d ∧
        D.isOver (D.edge (D.nextCorner d)) ≠ D.isOver (D.nextCorner d) := fun x y =>
    ⟨fun ⟨d, h1, h2, h3⟩ => ⟨d, h1, h2, h3, by simp [isOver_edge_of_isAAdequate h h3],
      by simp [isOver_edge_of_isAAdequate h (d := D.nextCorner d) (by rw [h3])]⟩,
      fun ⟨d, h1, h2, h3, _⟩ => ⟨d, h1, h2, h3⟩⟩
  exact ⟨Relation.EqvGen.mono (fun x y => (hb x y).1) _ _,
    Relation.EqvGen.mono (fun x y => (hb x y).2) _ _⟩

/-- In `P(3, 3, 3)` the twist regions are the three bands. -/
theorem sameTwistRegion_pretzel_333 (c c' : (pretzel [3, 3, 3]).Crossing) :
    (pretzel [3, 3, 3]).SameTwistRegion c c' ↔ c.val / 3 = c'.val / 3 := by
  refine ⟨eq_of_sameTwistRegion (fun c => c.val / 3) (by decide +kernel), fun h => ?_⟩
  have key : ∀ c c' : (pretzel [3, 3, 3]).Crossing, c.val / 3 = c'.val / 3 →
      c = c' ∨ (pretzel [3, 3, 3]).BoundBigon c c' ∨
        ∃ d, (pretzel [3, 3, 3]).BoundBigon c d ∧ (pretzel [3, 3, 3]).BoundBigon d c' := by
    decide +kernel
  rcases key c c' h with rfl | hb | ⟨d, h1, h2⟩
  · exact .refl _
  · exact .rel _ _ hb
  · exact .trans _ d _ (.rel _ _ h1) (.rel _ _ h2)

/-- Every two-edge loop of `P(3, 3, 3)` is in one band; the crossings at the two ends of a band
give one. -/
theorem twoEdgeLoopsInTwistRegions_pretzel_333 :
    (pretzel [3, 3, 3]).TwoEdgeLoopsInTwistRegions ∧
      ∃ c c' u v, c.val = 0 ∧ c'.val = 2 ∧
        ((pretzel [3, 3, 3]).stateGraph fun _ => false).IsLink c u v ∧
        ((pretzel [3, 3, 3]).stateGraph fun _ => false).IsLink c' u v := by
  refine ⟨fun c c' u v h h' => (sameTwistRegion_pretzel_333 c c').2 ?_, ?_⟩
  · have key : ∀ c c' : Fin (pretzel [3, 3, 3]).numCrossings,
        s((pretzel [3, 3, 3]).dartCircle (fun _ => false) (c, 0),
            (pretzel [3, 3, 3]).dartCircle (fun _ => false) (c, 2)) =
          s((pretzel [3, 3, 3]).dartCircle (fun _ => false) (c', 0),
            (pretzel [3, 3, 3]).dartCircle (fun _ => false) (c', 2)) →
        c.val / 3 = c'.val / 3 := by
      decide +kernel
    exact key c c' ((Eq.symm h).trans h')
  · refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, _, _, rfl, rfl, rfl, ?_⟩
    show s(_, _) = s(_, _)
    decide +kernel

/-- The standard diagram of the trefoil with parallel edges is one twist region. -/
theorem sameTwistRegion_pretzel_111 (c c' : (pretzel [1, 1, 1]).Crossing) :
    (pretzel [1, 1, 1]).SameTwistRegion c c' := by
  have key : ∀ c c' : (pretzel [1, 1, 1]).Crossing,
      c = c' ∨ (pretzel [1, 1, 1]).BoundBigon c c' := by decide +kernel
  rcases key c c' with rfl | hb
  · exact .refl _
  · exact .rel _ _ hb

/-- The twist knot `J(2, 3)`, with the diagram `P(1, 1, 3)`, has exactly two twist regions, one with
two crossings and one with three. -/
theorem sameTwistRegion_pretzel_113 (c c' : (pretzel [1, 1, 3]).Crossing) :
    (pretzel [1, 1, 3]).SameTwistRegion c c' ↔ (c.val < 2 ↔ c'.val < 2) := by
  refine ⟨fun h => iff_of_eq (eq_of_sameTwistRegion (fun c => c.val < 2)
    (fun x y h => propext ((by decide +kernel :
      ∀ c c' : (pretzel [1, 1, 3]).Crossing, (pretzel [1, 1, 3]).BoundBigon c c' →
        (c.val < 2 ↔ c'.val < 2)) x y h)) h), fun h => ?_⟩
  have key : ∀ c c' : (pretzel [1, 1, 3]).Crossing, (c.val < 2 ↔ c'.val < 2) →
      c = c' ∨ (pretzel [1, 1, 3]).BoundBigon c c' ∨
        ∃ d, (pretzel [1, 1, 3]).BoundBigon c d ∧ (pretzel [1, 1, 3]).BoundBigon d c' := by
    decide +kernel
  rcases key c c' h with rfl | hb | ⟨d, h1, h2⟩
  · exact .refl _
  · exact .rel _ _ hb
  · exact .trans _ d _ (.rel _ _ h1) (.rel _ _ h2)

/-- In the standard diagram of the trefoil with three circles in the all-`A` state there is no
two-edge loop, and so none outside the twist regions. -/
theorem twoEdgeLoopsInTwistRegions_pretzel_111 :
    (pretzel [1, 1, 1]).TwoEdgeLoopsInTwistRegions ∧
      ∀ c c' u v, ((pretzel [1, 1, 1]).stateGraph fun _ => false).IsLink c u v →
        ((pretzel [1, 1, 1]).stateGraph fun _ => false).IsLink c' u v → c = c' := by
  have key : ∀ c c' : Fin (pretzel [1, 1, 1]).numCrossings,
      s((pretzel [1, 1, 1]).dartCircle (fun _ => false) (c, 0),
          (pretzel [1, 1, 1]).dartCircle (fun _ => false) (c, 2)) =
        s((pretzel [1, 1, 1]).dartCircle (fun _ => false) (c', 0),
          (pretzel [1, 1, 1]).dartCircle (fun _ => false) (c', 2)) → c = c' := by
    decide +kernel
  exact ⟨fun c c' u v h h' => key c c' ((Eq.symm h).trans h') ▸ .refl _,
    fun c c' u v h h' => key c c' ((Eq.symm h).trans h')⟩

/-- In `P(-1, -2, -1, -2)` the crossing of a band of one is a twist region by itself. -/
theorem eq_of_sameTwistRegion_pretzel_1212 {c c' : (pretzel [-1, -2, -1, -2]).Crossing}
    (h : (pretzel [-1, -2, -1, -2]).SameTwistRegion c c') (hc : c.val = 0) : c' = c := by
  have h0 := eq_of_sameTwistRegion (fun x => decide (x.val = 0)) (by decide +kernel) h
  simp only [hc, decide_true, eq_comm (a := true), decide_eq_true_eq] at h0
  exact Fin.ext (h0.trans hc.symm)

/-- `P(-1, -2, -1, -2)` is connected, prime, reduced and alternating, and has a two-edge loop
outside the twist regions. -/
theorem not_twoEdgeLoopsInTwistRegions_pretzel_1212 :
    ((pretzel [-1, -2, -1, -2]).IsConnected ∧ (pretzel [-1, -2, -1, -2]).IsPrime ∧
      (pretzel [-1, -2, -1, -2]).IsReduced ∧ (pretzel [-1, -2, -1, -2]).IsAlternating) ∧
      ¬ (pretzel [-1, -2, -1, -2]).TwoEdgeLoopsInTwistRegions := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have hb : ∃ u v, ((pretzel [-1, -2, -1, -2]).stateGraph fun _ => false).IsLink ⟨0, by decide⟩ u v ∧
      ((pretzel [-1, -2, -1, -2]).stateGraph fun _ => false).IsLink ⟨3, by decide⟩ u v := by
    refine ⟨_, _, rfl, ?_⟩
    show s(_, _) = s(_, _)
    decide +kernel
  obtain ⟨u, v, h1, h2⟩ := hb
  have h3 := eq_of_sameTwistRegion_pretzel_1212 (h _ _ u v h1 h2) rfl
  exact absurd (congrArg Fin.val h3) (by decide)

/-- The condition is one on the all-`A` state: the mirror image `P(1, 2, 1, 2)` of the diagram
`P(-1, -2, -1, -2)` satisfies it. -/
theorem twoEdgeLoopsInTwistRegions_pretzel_1212 :
    (pretzel [1, 2, 1, 2]).TwoEdgeLoopsInTwistRegions := by
  intro c c' u v h h'
  have key : ∀ c c' : Fin (pretzel [1, 2, 1, 2]).numCrossings,
      s((pretzel [1, 2, 1, 2]).dartCircle (fun _ => false) (c, 0),
          (pretzel [1, 2, 1, 2]).dartCircle (fun _ => false) (c, 2)) =
        s((pretzel [1, 2, 1, 2]).dartCircle (fun _ => false) (c', 0),
          (pretzel [1, 2, 1, 2]).dartCircle (fun _ => false) (c', 2)) →
      c = c' ∨ (pretzel [1, 2, 1, 2]).BoundBigon c c' := by
    decide +kernel
  rcases key c c' ((Eq.symm h).trans h') with rfl | hb
  exacts [.refl _, .rel _ _ hb]

end Diagram.TwistRegionsSanity
