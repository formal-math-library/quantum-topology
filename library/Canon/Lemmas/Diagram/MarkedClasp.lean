/-
The circle and the finger as marked diagrams: what the disc of the finger contains.
-/
import Canon.Lemmas.Diagram.MarkedBridge
import Canon.Lemmas.Diagram.WitnessBigon

/-!
# The disc of the finger, whatever the crossings

`Diagram.Witness.bigonDiagram e o₁ o₂` is the plane diagram of the round circle and of a second
circle, disjoint from the first if `e` is false and with a finger pushed through it if `e` is
true; the flags `o₁` and `o₂` say whether the finger passes over the round circle at the upper
and at the lower of their two common points.

For every choice of the flags, the round disc with centre `(4 / 3, 0)` and radius `5 / 3`
contains the same two arcs of the disjoint circles and of the circle with the finger, outside
of which the two diagrams agree; the arcs have no double points, are disjoint in the first
diagram and meet in exactly two points in the second.  This is the picture of a second move up
to the clauses about the upper strand, which hold exactly if `o₁` and `o₂` are true.  With
`o₁ ≠ o₂` the diagram with the finger is a clasp.

## Main results

* `Diagram.Witness.bigonDiagram_changedInDisc`: any two of the diagrams differ only in the disc.
* `Diagram.MarkedDiagram.bigonDiagram_disc_picture`: the picture for the marked diagrams.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace Witness

open PlaneDiagram

/-- Every diagram of the circle and the finger meets the round disc with centre `(4 / 3, 0)` and
radius `5 / 3` in the left half of the second curve and the right half of the first. -/
theorem bigonDiagram_meetsDisc (e o₁ o₂ : Bool) :
    (bigonDiagram e o₁ o₂).MeetsDisc bigonCentre (5 / 3)
      (fun k u => OnArc 1 (Real.pi / 2) (3 * Real.pi / 2) k u ∨
        OnArc 0 (-(Real.pi / 2)) (Real.pi / 2) k u)
      (fun k u => InArc 1 (Real.pi / 2) (3 * Real.pi / 2) k u ∨
        InArc 0 (-(Real.pi / 2)) (Real.pi / 2) k u) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · refine Fin.forall_fin_two.2 ⟨fun u => ?_, fun u => ?_⟩
    · rw [bigonDiagram_zero_mem_closedBall_iff]
      exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun h' => absurd h'.1 h01) fun h' => h'.2⟩
    · rw [bigonDiagram_one_mem_closedBall_iff]
      exact ⟨fun h => Or.inl ⟨rfl, h⟩, fun h => h.elim (fun h' => h'.2) fun h' => absurd h'.1 h10⟩
  · refine Fin.forall_fin_two.2 ⟨fun u => ?_, fun u => ?_⟩
    · rw [bigonDiagram_zero_mem_ball_iff]
      exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun h' => absurd h'.1 h01) fun h' => h'.2⟩
    · rw [bigonDiagram_one_mem_ball_iff]
      exact ⟨fun h => Or.inl ⟨rfl, h⟩, fun h => h.elim (fun h' => h'.2) fun h' => absurd h'.1 h10⟩

/-- Any two diagrams of the circle and the finger differ only in the round disc with centre
`(4 / 3, 0)` and radius `5 / 3`. -/
theorem bigonDiagram_changedInDisc (e o₁ o₂ e' o₁' o₂' : Bool) :
    ChangedInDisc (bigonDiagram e o₁ o₂) (bigonDiagram e' o₁' o₂') bigonCentre (5 / 3)
      (fun k u => OnArc 1 (Real.pi / 2) (3 * Real.pi / 2) k u ∨
        OnArc 0 (-(Real.pi / 2)) (Real.pi / 2) k u)
      (fun k u => InArc 1 (Real.pi / 2) (3 * Real.pi / 2) k u ∨
        InArc 0 (-(Real.pi / 2)) (Real.pi / 2) k u) := by
  refine ⟨?_, bigonDiagram_meetsDisc _ _ _, bigonDiagram_meetsDisc _ _ _⟩
  refine Fin.forall_fin_two.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have hu' : ¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      fun h => hu (Or.inr ⟨rfl, h⟩)
    exact ⟨rfl, iff_of_false (bigonDiagram_zero_of_not_mem _ _ _ hu')
      (bigonDiagram_zero_of_not_mem _ _ _ hu')⟩
  · have hu' : ¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
      fun h => hu (Or.inl ⟨rfl, h⟩)
    obtain ⟨e1, n1⟩ := bigonDiagram_one_of_not_mem e o₁ o₂ hu'
    obtain ⟨e2, n2⟩ := bigonDiagram_one_of_not_mem e' o₁' o₂' hu'
    exact ⟨e2.trans e1.symm, iff_of_false n2 n1⟩

/-- No arc of a diagram of the circle and the finger, shorter than the whole circle, has a double
point. -/
theorem bigonDiagram_arcSelfMeet (e o₁ o₂ : Bool) (i : Fin 2) {a b : ℝ}
    (hab : b - a < 2 * Real.pi) : (bigonDiagram e o₁ o₂).arcSelfMeet i a b = ∅ := by
  ext p
  simp only [arcSelfMeet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hs, ht, hst, h⟩
  exact hst.ne (bigonDiagram_injOn e o₁ o₂ i hab hs ht h)

/-- The points where the left half of the second curve meets the right half of the first circle:
none without the finger, and the two points passed at the pairs of parameters `(2π/3, π/3)` and
`(4π/3, -π/3)` with it. -/
theorem bigonDiagram_arcMeet (e o₁ o₂ : Bool) :
    (bigonDiagram e o₁ o₂).arcMeet 1 (Real.pi / 2) (3 * Real.pi / 2) 0 (-(Real.pi / 2))
        (Real.pi / 2) =
      {p | e = true ∧ (p = (2 * Real.pi / 3, Real.pi / 3) ∨
        p = (4 * Real.pi / 3, -(Real.pi / 3)))} := by
  have hp := Real.pi_pos
  ext ⟨t, s⟩
  simp only [arcMeet, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨ht, hs, h⟩
    obtain ⟨he, h' | h'⟩ := (bigonDiagram_zero_eq_one_iff_of_mem e o₁ o₂ hs ht).1 h.symm
    · exact ⟨he, Or.inl ⟨h'.2, h'.1⟩⟩
    · exact ⟨he, Or.inr ⟨h'.2, h'.1⟩⟩
  · rintro ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
      exact ((bigonDiagram_zero_eq_one_iff_of_mem e o₁ o₂ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩).2 ⟨he, Or.inl ⟨rfl, rfl⟩⟩).symm
    · refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
      exact ((bigonDiagram_zero_eq_one_iff_of_mem e o₁ o₂ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩).2 ⟨he, Or.inr ⟨rfl, rfl⟩⟩).symm

end Witness

namespace MarkedDiagram

open Witness

/-- **The disc of the finger.**  Let `Y` be the marked diagram of the two disjoint circles and `X`
the marked diagram of the round circle with the finger of the second circle pushed through it,
with any crossings.  In the disc of the chart of the round disc with centre `(4 / 3, 0)` and
radius `5 / 3`: outside the arc `[π/2, 3π/2]` of the second curve and the arc `[-π/2, π/2]` of
the first, `X` and `Y` have the same curves and the same marks; these two arcs are all that the
disc contains of `Y` and of `X`; they have no double points; they are disjoint in `Y`, and in `X`
they meet in exactly two points, passed at the pairs of parameters `(2π/3, π/3)` and
`(4π/3, -π/3)`; at the first of these the marked corner makes the finger the upper branch exactly
if `o₁'` is true, and at the second exactly if `o₂'` is true. -/
theorem bigonDiagram_disc_picture (o₁ o₂ o₁' o₂' : Bool) (hr : (5 / 3 : ℝ) ≠ 0) :
    IsDiscChart 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (discChart bigonCentre (5 / 3) hr) ∧
      (∀ k u, ¬ PlaneDiagram.InArc 1 (Real.pi / 2) (3 * Real.pi / 2) k u →
        ¬ PlaneDiagram.InArc 0 (-(Real.pi / 2)) (Real.pi / 2) k u →
        ofPlane (bigonDiagram true o₁' o₂') k u = ofPlane (bigonDiagram false o₁ o₂) k u ∧
          ((ofPlane (bigonDiagram true o₁' o₂')).IsAhead k u ↔
            (ofPlane (bigonDiagram false o₁ o₂)).IsAhead k u)) ∧
      (∀ k u, ofPlane (bigonDiagram false o₁ o₂) k u ∈ disc (discChart bigonCentre (5 / 3) hr) ↔
        PlaneDiagram.OnArc 1 (Real.pi / 2) (3 * Real.pi / 2) k u ∨
          PlaneDiagram.OnArc 0 (-(Real.pi / 2)) (Real.pi / 2) k u) ∧
      (∀ k u, ofPlane (bigonDiagram true o₁' o₂') k u ∈ disc (discChart bigonCentre (5 / 3) hr) ↔
        PlaneDiagram.OnArc 1 (Real.pi / 2) (3 * Real.pi / 2) k u ∨
          PlaneDiagram.OnArc 0 (-(Real.pi / 2)) (Real.pi / 2) k u) ∧
      (ofPlane (bigonDiagram false o₁ o₂)).arcSelfMeet 1 (Real.pi / 2) (3 * Real.pi / 2) = ∅ ∧
      (ofPlane (bigonDiagram false o₁ o₂)).arcSelfMeet 0 (-(Real.pi / 2)) (Real.pi / 2) = ∅ ∧
      (ofPlane (bigonDiagram false o₁ o₂)).arcMeet 1 (Real.pi / 2) (3 * Real.pi / 2) 0
        (-(Real.pi / 2)) (Real.pi / 2) = ∅ ∧
      (ofPlane (bigonDiagram true o₁' o₂')).arcSelfMeet 1 (Real.pi / 2) (3 * Real.pi / 2) = ∅ ∧
      (ofPlane (bigonDiagram true o₁' o₂')).arcSelfMeet 0 (-(Real.pi / 2)) (Real.pi / 2) = ∅ ∧
      (ofPlane (bigonDiagram true o₁' o₂')).arcMeet 1 (Real.pi / 2) (3 * Real.pi / 2) 0
        (-(Real.pi / 2)) (Real.pi / 2) =
          {(2 * Real.pi / 3, Real.pi / 3), (4 * Real.pi / 3, -(Real.pi / 3))} ∧
      ((2 * Real.pi / 3, Real.pi / 3) : ℝ × ℝ) ≠ (4 * Real.pi / 3, -(Real.pi / 3)) ∧
      ((ofPlane (bigonDiagram true o₁' o₂')).OverIn (discChart bigonCentre (5 / 3) hr) 1
        (2 * Real.pi / 3) 0 (Real.pi / 3) ↔ o₁' = true) ∧
      ((ofPlane (bigonDiagram true o₁' o₂')).OverIn (discChart bigonCentre (5 / 3) hr) 1
        (4 * Real.pi / 3) 0 (-(Real.pi / 3)) ↔ o₂' = true) := by
  have hp := Real.pi_pos
  have hr' : (0 : ℝ) < 5 / 3 := by norm_num
  have hc := bigonDiagram_changedInDisc false o₁ o₂ true o₁' o₂'
  have hl1 : Real.pi / 2 - -(Real.pi / 2) < 2 * Real.pi := by linarith
  have hl2 : 3 * Real.pi / 2 - Real.pi / 2 < 2 * Real.pi := by linarith
  have h10 : ∀ s t : ℝ, ¬ SameParam (1 : Fin 2) 0 s t := fun s t hs => absurd hs.1 (by decide)
  have hupper : bigonDiagram true o₁' o₂' 1 (2 * Real.pi / 3) =
      bigonDiagram true o₁' o₂' 0 (Real.pi / 3) :=
    ((bigonDiagram_zero_eq_one_iff_of_mem true o₁' o₂'
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).symm
  have hlower : bigonDiagram true o₁' o₂' 1 (4 * Real.pi / 3) =
      bigonDiagram true o₁' o₂' 0 (-(Real.pi / 3)) :=
    ((bigonDiagram_zero_eq_one_iff_of_mem true o₁' o₂'
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
  refine ⟨isDiscChart_discChart _ _ _, fun k u hu hu' => ⟨(hc.1 k u (not_or.2 ⟨hu, hu'⟩)).1,
      ofPlane_isAhead_iff_of_changedInDisc hc (fun x hx _ => absurd hx (by
        rw [crossings_bigonDiagram_false]
        exact Set.notMem_empty x)) (not_or.2 ⟨hu, hu'⟩)⟩,
    fun k u => ?_, fun k u => ?_,
    arcSelfMeet_ofPlane_eq_empty (bigonDiagram_arcSelfMeet _ _ _ _ hl2),
    arcSelfMeet_ofPlane_eq_empty (bigonDiagram_arcSelfMeet _ _ _ _ hl1), ?_,
    arcSelfMeet_ofPlane_eq_empty (bigonDiagram_arcSelfMeet _ _ _ _ hl2),
    arcSelfMeet_ofPlane_eq_empty (bigonDiagram_arcSelfMeet _ _ _ _ hl1), ?_, ?_, ?_, ?_⟩
  · rw [disc_discChart _ hr']
    exact hc.2.1.1 k u
  · rw [disc_discChart _ hr']
    exact hc.2.2.1 k u
  · rw [arcMeet_ofPlane, bigonDiagram_arcMeet]
    simp
  · rw [arcMeet_ofPlane, bigonDiagram_arcMeet]
    ext p
    simp
  · intro e
    have h1 : 2 * Real.pi / 3 = 4 * Real.pi / 3 := congrArg Prod.fst e
    linarith
  · rw [overIn_ofPlane_iff _ _ hupper (h10 _ _)]
    exact bigonDiagram_isOver_one_upper o₁' o₂'
  · rw [overIn_ofPlane_iff _ _ hlower (h10 _ _)]
    exact bigonDiagram_isOver_one_lower o₁' o₂'

end MarkedDiagram

end Diagram
