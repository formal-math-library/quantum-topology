/-
The explicit diagrams of `Diagram.Witness` as instances of the Reidemeister moves: the clauses of
the moves, assembled.
-/
import Canon.Lemmas.Diagram.WitnessBigon

/-!
# The kinked circles, the circle with a finger, and the clauses of the Reidemeister moves

The facts of `Canon.Lemmas.Diagram.WitnessKink` and `Canon.Lemmas.Diagram.WitnessBigon` about the
round circle with kinks and about the two circles with a finger, put together in the form in which
the first Reidemeister move, the framed first move and the second move ask for them.  The
statements are written out in terms of the curves, the discs and the intervals of parameters, and
do not mention the moves.

* `Diagram.Witness.kinkDiagram_changed`: the round circle and a kinked circle differ only inside
  the disc with centre `kinkCentre` and radius `197/100`, which meets both in the arc
  `[-kinkArc, kinkArc]`.
* `Diagram.Witness.kinkDiagram_doublePoints_false_false`, `kinkDiagram_doublePoints_true_false`,
  `kinkDiagram_doublePoints_true_true`: the double points of the arc, as pairs of parameters in
  increasing order.
* `Diagram.Witness.localWrithe_kinkDiagram_add`: the two kinks have opposite signs when the same
  side passes over at both.
* `Diagram.Witness.bigonDiagram_changed`: any two diagrams of the circle and the finger differ only
  inside the disc with centre `bigonCentre` and radius `5/3`, which meets them in the left half of
  the second curve and the right half of the first.
* `Diagram.Witness.bigonDiagram_doublePoints`, `bigonDiagram_meetingPoints`: the arcs have no
  double points, and they meet in two points if there is a finger and not at all otherwise.
-/

noncomputable section

namespace Diagram

namespace Witness

variable (a b r₁ r₂ : Bool)

/-- The round circle and a kinked circle differ only inside the disc of the kinks: off the open
arc `(-kinkArc, kinkArc)` the two curves and their overcrossings agree, and each of the two
diagrams meets the closed disc exactly in the closed arc and the open disc exactly in the open
arc. -/
theorem kinkDiagram_changed :
    (∀ (j : Fin 1) (u : ℝ),
        ¬ (j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc) →
        kinkDiagram a b r₁ r₂ j u = kinkDiagram false false r₁ r₂ j u ∧
          ((kinkDiagram a b r₁ r₂).IsOver j u ↔ (kinkDiagram false false r₁ r₂).IsOver j u)) ∧
      ((∀ (j : Fin 1) (u : ℝ),
          kinkDiagram false false r₁ r₂ j u ∈ Metric.closedBall kinkCentre (197 / 100) ↔
            j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc) ∧
        ∀ (j : Fin 1) (u : ℝ),
          kinkDiagram false false r₁ r₂ j u ∈ Metric.ball kinkCentre (197 / 100) ↔
            j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc) ∧
      (∀ (j : Fin 1) (u : ℝ),
          kinkDiagram a b r₁ r₂ j u ∈ Metric.closedBall kinkCentre (197 / 100) ↔
            j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc) ∧
        ∀ (j : Fin 1) (u : ℝ),
          kinkDiagram a b r₁ r₂ j u ∈ Metric.ball kinkCentre (197 / 100) ↔
            j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc := by
  refine ⟨fun j u hu => ?_, ⟨fun j u => ?_, fun j u => ?_⟩, fun j u => ?_, fun j u => ?_⟩
  · have hu' : ¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc :=
      fun h => hu ⟨Subsingleton.elim _ _, h⟩
    obtain ⟨h1, h2⟩ := kinkDiagram_of_not_mem a b r₁ r₂ j hu'
    obtain ⟨h3, h4⟩ := kinkDiagram_of_not_mem false false r₁ r₂ j hu'
    exact ⟨h1.trans h3.symm, ⟨fun h => absurd h h2, fun h => absurd h h4⟩⟩
  · rw [kinkDiagram_mem_closedBall_iff]
    exact ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩
  · rw [kinkDiagram_mem_ball_iff]
    exact ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩
  · rw [kinkDiagram_mem_closedBall_iff]
    exact ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩
  · rw [kinkDiagram_mem_ball_iff]
    exact ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩

/-- The arc of the round circle has no double point. -/
theorem kinkDiagram_doublePoints_false_false :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (-kinkArc) kinkArc ∧ p.2 ∈ Set.Icc (-kinkArc) kinkArc ∧
      p.1 < p.2 ∧ kinkDiagram false false r₁ r₂ 0 p.1 = kinkDiagram false false r₁ r₂ 0 p.2} =
      ∅ := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hs, ht, hst, heq⟩
  rcases (kinkDiagram_eq_iff_of_mem false false r₁ r₂ 0 0 hs ht hst).1 heq with ⟨h, -⟩ | ⟨h, -⟩ <;>
    exact Bool.false_ne_true h

/-- The arc of the circle with a kink at the top has exactly one double point, passed at the
parameters `π/6 < 5π/6`. -/
theorem kinkDiagram_doublePoints_true_false :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (-kinkArc) kinkArc ∧ p.2 ∈ Set.Icc (-kinkArc) kinkArc ∧
      p.1 < p.2 ∧ kinkDiagram true false r₁ r₂ 0 p.1 = kinkDiagram true false r₁ r₂ 0 p.2} =
      {(Real.pi / 6, 5 * Real.pi / 6)} := by
  obtain ⟨m1, m2, -, -⟩ := kink_params_mem
  have hp := Real.pi_pos
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, ht, hst, heq⟩
    rcases (kinkDiagram_eq_iff_of_mem true false r₁ r₂ 0 0 hs ht hst).1 heq with
      ⟨h, -⟩ | ⟨-, h1, h2⟩
    · exact absurd h Bool.false_ne_true
    · exact Prod.ext h1 h2
  · rintro rfl
    have hlt : Real.pi / 6 < 5 * Real.pi / 6 := by linarith
    exact ⟨m1, m2, hlt,
      (kinkDiagram_eq_iff_of_mem true false r₁ r₂ 0 0 m1 m2 hlt).2 (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- The arc of the circle with two kinks has exactly two double points: the bottom kink, passed at
the parameters `-5π/6 < -π/6`, and the top kink, passed at `π/6 < 5π/6`. -/
theorem kinkDiagram_doublePoints_true_true :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (-kinkArc) kinkArc ∧ p.2 ∈ Set.Icc (-kinkArc) kinkArc ∧
      p.1 < p.2 ∧ kinkDiagram true true r₁ r₂ 0 p.1 = kinkDiagram true true r₁ r₂ 0 p.2} =
      {(-(5 * Real.pi / 6), -(Real.pi / 6)), (Real.pi / 6, 5 * Real.pi / 6)} := by
  obtain ⟨m1, m2, m3, m4⟩ := kink_params_mem
  have hp := Real.pi_pos
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, ht, hst, heq⟩
    rcases (kinkDiagram_eq_iff_of_mem true true r₁ r₂ 0 0 hs ht hst).1 heq with
      ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (rfl | rfl)
    · have hlt : -(5 * Real.pi / 6) < -(Real.pi / 6) := by linarith
      exact ⟨m3, m4, hlt,
        (kinkDiagram_eq_iff_of_mem true true r₁ r₂ 0 0 m3 m4 hlt).2 (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · have hlt : Real.pi / 6 < 5 * Real.pi / 6 := by linarith
      exact ⟨m1, m2, hlt,
        (kinkDiagram_eq_iff_of_mem true true r₁ r₂ 0 0 m1 m2 hlt).2 (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- The two kinks of the circle with two kinks have opposite signs when the same side passes over
at both. -/
theorem localWrithe_kinkDiagram_add (r : Bool) :
    (kinkDiagram true true r r).localWrithe (kinkDiagram true true r r 0 (-(5 * Real.pi / 6))) +
      (kinkDiagram true true r r).localWrithe (kinkDiagram true true r r 0 (Real.pi / 6)) = 0 := by
  rw [kinkDiagram_neg_five_pi_div_six, kinkDiagram_pi_div_six, localWrithe_kinkDiagram_top,
    localWrithe_kinkDiagram_bottom]
  cases r <;> rfl

/-- The two loops of the circle with two kinks turn the same way. -/
theorem planeDet_deriv_kinkDiagram_neg_iff :
    planeDet (deriv (kinkDiagram true true r₁ r₂ 0) (-(5 * Real.pi / 6)))
        (deriv (kinkDiagram true true r₁ r₂ 0) (-(Real.pi / 6))) < 0 ↔
      planeDet (deriv (kinkDiagram true true r₁ r₂ 0) (Real.pi / 6))
        (deriv (kinkDiagram true true r₁ r₂ 0) (5 * Real.pi / 6)) < 0 := by
  rw [planeDet_deriv_kinkDiagram_bottom, planeDet_deriv_kinkDiagram_top]

/-! ### The circle and the finger -/

section Bigon

variable (e o₁ o₂ : Bool)

/-- Any two diagrams of the circle and the finger differ only inside the disc of the finger: off
the open left half of the second curve and the open right half of the first circle the curves and
their overcrossings agree, and each of the two diagrams meets the closed disc exactly in the two
closed arcs and the open disc exactly in the two open arcs. -/
theorem bigonDiagram_changed (e' o₁' o₂' : Bool) :
    (∀ (j : Fin 2) (u : ℝ),
        ¬ ((j = 1 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) ∨
          (j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) →
        bigonDiagram e' o₁' o₂' j u = bigonDiagram e o₁ o₂ j u ∧
          ((bigonDiagram e' o₁' o₂').IsOver j u ↔ (bigonDiagram e o₁ o₂).IsOver j u)) ∧
      ((∀ (j : Fin 2) (u : ℝ),
          bigonDiagram e o₁ o₂ j u ∈ Metric.closedBall bigonCentre (5 / 3) ↔
            (j = 1 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) ∨
            (j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))) ∧
        ∀ (j : Fin 2) (u : ℝ),
          bigonDiagram e o₁ o₂ j u ∈ Metric.ball bigonCentre (5 / 3) ↔
            (j = 1 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) ∨
            (j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) ∧
      (∀ (j : Fin 2) (u : ℝ),
          bigonDiagram e' o₁' o₂' j u ∈ Metric.closedBall bigonCentre (5 / 3) ↔
            (j = 1 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) ∨
            (j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))) ∧
        ∀ (j : Fin 2) (u : ℝ),
          bigonDiagram e' o₁' o₂' j u ∈ Metric.ball bigonCentre (5 / 3) ↔
            (j = 1 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) ∨
            (j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hmeet : ∀ e o₁ o₂ : Bool,
      (∀ (j : Fin 2) (u : ℝ),
          bigonDiagram e o₁ o₂ j u ∈ Metric.closedBall bigonCentre (5 / 3) ↔
            (j = 1 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) ∨
            (j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))) ∧
        ∀ (j : Fin 2) (u : ℝ),
          bigonDiagram e o₁ o₂ j u ∈ Metric.ball bigonCentre (5 / 3) ↔
            (j = 1 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) ∨
            (j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro e o₁ o₂
    constructor
    · refine Fin.forall_fin_two.2 ⟨fun u => ?_, fun u => ?_⟩
      · rw [bigonDiagram_zero_mem_closedBall_iff]
        exact ⟨fun h => Or.inr ⟨rfl, h⟩,
          fun h => h.elim (fun h' => absurd h'.1 h01) fun h' => h'.2⟩
      · rw [bigonDiagram_one_mem_closedBall_iff]
        exact ⟨fun h => Or.inl ⟨rfl, h⟩,
          fun h => h.elim (fun h' => h'.2) fun h' => absurd h'.1 h10⟩
    · refine Fin.forall_fin_two.2 ⟨fun u => ?_, fun u => ?_⟩
      · rw [bigonDiagram_zero_mem_ball_iff]
        exact ⟨fun h => Or.inr ⟨rfl, h⟩,
          fun h => h.elim (fun h' => absurd h'.1 h01) fun h' => h'.2⟩
      · rw [bigonDiagram_one_mem_ball_iff]
        exact ⟨fun h => Or.inl ⟨rfl, h⟩,
          fun h => h.elim (fun h' => h'.2) fun h' => absurd h'.1 h10⟩
  refine ⟨?_, hmeet e o₁ o₂, hmeet e' o₁' o₂'⟩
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
theorem bigonDiagram_doublePoints (i : Fin 2) {a b : ℝ} (hab : b - a < 2 * Real.pi) :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.1 < p.2 ∧
      bigonDiagram e o₁ o₂ i p.1 = bigonDiagram e o₁ o₂ i p.2} = ∅ := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hs, ht, hst, h⟩
  exact hst.ne (bigonDiagram_injOn e o₁ o₂ i hab hs ht h)

/-- The left half of the second curve meets the right half of the first circle in the upper
crossing, at the parameters `(2π/3, π/3)`, and in the lower crossing, at `(4π/3, -π/3)`, if there
is a finger, and not at all otherwise. -/
theorem bigonDiagram_meetingPoints :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) ∧
      p.2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      bigonDiagram e o₁ o₂ 1 p.1 = bigonDiagram e o₁ o₂ 0 p.2} =
      bif e then {(2 * Real.pi / 3, Real.pi / 3), (4 * Real.pi / 3, -(Real.pi / 3))} else ∅ := by
  have hp := Real.pi_pos
  have key : ∀ p : ℝ × ℝ, (p.1 ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) ∧
      p.2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      bigonDiagram e o₁ o₂ 1 p.1 = bigonDiagram e o₁ o₂ 0 p.2) ↔
      e = true ∧ (p = (2 * Real.pi / 3, Real.pi / 3) ∨ p = (4 * Real.pi / 3, -(Real.pi / 3))) := by
    rintro ⟨t, s⟩
    simp only [Prod.mk.injEq]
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
  ext p
  rw [Set.mem_ofPred_eq, key p]
  cases e
  · simp
  · simp

end Bigon

end Witness

end Diagram
