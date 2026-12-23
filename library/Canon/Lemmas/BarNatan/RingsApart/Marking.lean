/-
Codes of two closed curves that cross twice, one over the other, placed on a plane diagram.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.WitnessBigon

/-!
# The code of a circle and a finger over it

A code of two closed curves that cross twice, one of which passes over the other at both crossings,
is the code of the plane diagram of a circle and a finger that is pushed over it.

## Main definitions and results

* `AdditionalLemmas.Rings.fingerAngle`: the parameters of the crossings.
* `AdditionalLemmas.Rings.isMarking_finger`.
-/

open Set Diagram Diagram.Witness

noncomputable section

namespace AdditionalLemmas.Rings

/-- The parameter of the finger, if `b` is true, or of the circle, if not, at the upper crossing, if
`u` is true, or at the lower one, if not. -/
def fingerAngle : Bool → Bool → ℝ
  | true, true => 2 * Real.pi / 3
  | true, false => 4 * Real.pi / 3
  | false, true => Real.pi / 3
  | false, false => -(Real.pi / 3)

/-- The finger is the second curve and the circle is the first one. -/
def fingerCurve (b : Bool) : Fin 2 := bif b then 1 else 0

/-- The upper and the lower crossing. -/
def fingerPoint (u : Bool) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / 2, bif u then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)]

theorem fingerPoint_injective : Function.Injective fingerPoint := fun u v h => by
  have h3 := sqrt_three_pos
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  cases u <;> cases v <;> simp [fingerPoint] at h1 ⊢ <;> linarith

/-- The crossings are the upper and the lower one. -/
theorem crossings_eq_range : (bigonDiagram true true true).crossings = range fingerPoint := by
  rw [crossings_bigonDiagram_true]
  ext p
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  · rintro ⟨_ | _, rfl⟩
    exacts [.inr rfl, .inl rfl]

theorem apply_fingerAngle (b u : Bool) :
    bigonDiagram true true true (fingerCurve b) (fingerAngle b u) = fingerPoint u := by
  cases b <;> cases u
  exacts [bigonDiagram_zero_lower _ _ _, bigonDiagram_zero_upper _ _ _, bigonDiagram_one_lower _ _,
    bigonDiagram_one_upper _ _]

theorem isOver_fingerAngle (b u : Bool) :
    (bigonDiagram true true true).IsOver (fingerCurve b) (fingerAngle b u) ↔ b = true := by
  cases b <;> cases u
  · exact (bigonDiagram_isOver_zero_lower true true).trans (by decide)
  · exact (bigonDiagram_isOver_zero_upper true true).trans (by decide)
  · exact bigonDiagram_isOver_one_lower true true
  · exact bigonDiagram_isOver_one_upper true true

/-- At a crossing the parameter of the finger has the cosine `-1/2` and that of the circle has the
cosine `1/2`. -/
theorem cos_eq_of_mem_crossings {b : Bool} {t : ℝ}
    (h : bigonDiagram true true true (fingerCurve b) t ∈ (bigonDiagram true true true).crossings) :
    Real.cos t = bif b then -1 / 2 else 1 / 2 := by
  rw [crossings_eq_range] at h
  obtain ⟨u, hu⟩ := h
  rw [← apply_fingerAngle (!b) u] at hu
  have h1 := bigonCurve_crossing (e := true) hu.symm fun h' => by
    have := h'.1
    revert this
    cases b <;> decide
  cases b
  · rcases h1.2.2 with h1 | h1
    · exact h1.2.2.1
    · exact absurd h1.1 (by decide)
  · rcases h1.2.2 with h1 | h1
    · exact absurd h1.1 (by decide)
    · exact h1.2.2.1

theorem lt_cos_of_abs_lt {a x : ℝ} (ha : a ≤ Real.pi) (hx : |x| < a) : Real.cos a < Real.cos x := by
  rw [← Real.cos_abs x]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) ha hx

theorem cos_lt_of_abs_lt {a x : ℝ} (ha : 0 ≤ a) (hx : |x - Real.pi| < Real.pi - a) :
    Real.cos x < Real.cos a := by
  have h := lt_cos_of_abs_lt (a := Real.pi - a) (by linarith) hx
  rw [Real.cos_pi_sub, Real.cos_sub_pi] at h
  linarith

/-- The curve runs from one crossing to the other one. -/
theorem exists_next (b u : Bool) : ∃ δ > 0,
    SameParam (fingerCurve b) (fingerCurve b) (fingerAngle b !u) (fingerAngle b u + δ) ∧
      ∀ θ ∈ Ioo 0 δ, bigonDiagram true true true (fingerCurve b) (fingerAngle b u + θ) ∉
        (bigonDiagram true true true).crossings := by
  have hp := Real.pi_pos
  have c1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have c2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := cos_two_pi_div_three
  cases b <;> cases u
  · refine ⟨2 * Real.pi / 3, by positivity, ⟨rfl, 0, by simp [fingerAngle]; ring⟩, fun θ hθ h => ?_⟩
    have h1 := lt_cos_of_abs_lt (a := Real.pi / 3) (x := -(Real.pi / 3) + θ) (by linarith)
      (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    exact h1.ne (c1.trans (cos_eq_of_mem_crossings h).symm)
  · refine ⟨4 * Real.pi / 3, by positivity, ⟨rfl, -1, by simp [fingerAngle]; ring⟩,
      fun θ hθ h => ?_⟩
    have h1 := cos_lt_of_abs_lt (a := Real.pi / 3) (x := Real.pi / 3 + θ) (by linarith)
      (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    exact h1.ne' (c1.trans (cos_eq_of_mem_crossings h).symm)
  · refine ⟨4 * Real.pi / 3, by positivity, ⟨rfl, -1, by simp [fingerAngle]; ring⟩,
      fun θ hθ h => ?_⟩
    have h1 := lt_cos_of_abs_lt (a := 2 * Real.pi / 3) (x := 4 * Real.pi / 3 + θ - 2 * Real.pi)
      (by linarith) (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    rw [Real.cos_sub_two_pi] at h1
    exact h1.ne (c2.trans (cos_eq_of_mem_crossings h).symm)
  · refine ⟨2 * Real.pi / 3, by positivity, ⟨rfl, 0, by simp [fingerAngle]; ring⟩, fun θ hθ h => ?_⟩
    have h1 := cos_lt_of_abs_lt (a := 2 * Real.pi / 3) (x := 2 * Real.pi / 3 + θ) (by linarith)
      (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    exact h1.ne' (c2.trans (cos_eq_of_mem_crossings h).symm)

/-- The finger and the circle cross in opposite directions. -/
theorem planeDet_pos_iff (b u : Bool) :
    0 < planeDet (deriv (bigonDiagram true true true (fingerCurve !b)) (fingerAngle (!b) u))
      (deriv (bigonDiagram true true true (fingerCurve b)) (fingerAngle b u)) ↔ b = u := by
  have h3 : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have h1 := planeDet_deriv_bigonDiagram_upper true true
  have h2 := planeDet_deriv_bigonDiagram_lower true true
  cases b <;> cases u
  · show 0 < planeDet (deriv (bigonDiagram true true true 1) (4 * Real.pi / 3))
      (deriv (bigonDiagram true true true 0) (-(Real.pi / 3))) ↔ _
    rw [h2]
    simp
  · show 0 < planeDet (deriv (bigonDiagram true true true 1) (2 * Real.pi / 3))
      (deriv (bigonDiagram true true true 0) (Real.pi / 3)) ↔ _
    rw [h1]
    simpa using h3
  · show 0 < planeDet (deriv (bigonDiagram true true true 0) (-(Real.pi / 3)))
      (deriv (bigonDiagram true true true 1) (4 * Real.pi / 3)) ↔ _
    rw [planeDet_swap, h2]
    simpa using h3
  · show 0 < planeDet (deriv (bigonDiagram true true true 0) (Real.pi / 3))
      (deriv (bigonDiagram true true true 1) (2 * Real.pi / 3)) ↔ _
    rw [planeDet_swap, h1]
    simp

/-- **The code of a circle and a finger over it.**  Let a code have two crossings, the upper one and
the lower one as `up` tells, that the arcs join, and let one strand pass over at both of them. -/
theorem isMarking_finger (P : PD) (o : P.Orientation) (up : P.Crossing → Bool)
    (hup : Function.Bijective up) (hl : P.loops = 0)
    (hs : ∀ c, o.out (c, 0) = o.out (c, 1) ↔ P.isOver (c, 1) = up c)
    (he : ∀ d, P.isOver (P.edge d) = P.isOver d ∧ up (P.edge d).1 = !up d.1) :
    P.IsMarking o (bigonDiagram true true true) (fun d => fingerCurve (P.isOver d))
      fun d => fingerAngle (P.isOver d) (up d.1) := by
  have hopp : ∀ d, P.isOver (P.opp d) = P.isOver d := fun d => by
    have h := P.isOver_rot d.1 (d.2 + 1)
    rw [P.isOver_rot d.1 d.2, Bool.not_not, add_assoc] at h
    exact h
  have h01 : ∀ c, P.isOver (c, 0) = !P.isOver (c, 1) := fun c => by
    have h := P.isOver_rot c 0
    rw [zero_add] at h
    rw [h, Bool.not_not]
  have hne : ∀ b : Bool, fingerCurve (!b) ≠ fingerCurve b := by decide
  refine ⟨fun d => ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, fun d _ => ?_, ?_⟩ <;>
    beta_reduce
  · rw [hopp]
    exact ⟨rfl, rfl⟩
  · rw [h01, apply_fingerAngle, apply_fingerAngle]
    exact ⟨rfl, fun h => hne _ h.1⟩
  · exact (isOver_fingerAngle _ _).symm
  · rw [hs, h01]
    exact (planeDet_pos_iff _ _).symm
  · simp only [apply_fingerAngle, crossings_eq_range]
    exact ⟨fun c _ => ⟨up c, rfl⟩, fun c _ c' _ h => hup.1 (fingerPoint_injective h),
      fun p ⟨u, hu⟩ => (hup.2 u).imp fun c hc => ⟨mem_univ _, by rw [← hu, ← hc]⟩⟩
  · obtain ⟨δ, hδ, h1, h2⟩ := exists_next (P.isOver d) (up d.1)
    rw [(he d).1, (he d).2]
    exact ⟨δ, hδ, h1, h2⟩
  · rw [hl, eq_comm, Nat.card_eq_zero]
    refine .inl ⟨fun i => ?_⟩
    obtain ⟨b, hb⟩ : ∃ b, fingerCurve b = i.1 := by
      have : ∀ i, ∃ b, fingerCurve b = i := by decide
      exact this i.1
    refine i.2 (fingerAngle b true) ?_
    rw [← hb, apply_fingerAngle, crossings_eq_range]
    exact ⟨true, rfl⟩

end AdditionalLemmas.Rings

end
