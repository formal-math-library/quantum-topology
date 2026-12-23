/-
Two standard plane diagrams, the round circle and the circle with one kink, and the codes with
one crossing.
-/
import Canon.Diagram.Basic
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneCurves
import Canon.Lemmas.Diagram.PlaneDet

/-!
# Standard plane diagrams

Plane diagrams for use in tests, with the facts that place a code on them.  This file stays below
`Canon.Diagram.Projection`, so that examples for that module can use these diagrams; the links
over them are in `Canon.Lemmas.Diagram.PlaneTrefoil`.

* `Diagram.Example.roundPlane`: the round circle, a diagram without crossings.
* `Diagram.Example.kinkPlane`: the figure-eight curve `t ↦ (sin t, sin t * cos t)` with its one
  crossing at the origin, the branch through the parameter `0` passing over.  It is a positive
  crossing: its writhe is `1`.
* `Diagram.Example.kinkCode b`: the code with one crossing and the arcs of the figure-eight, the
  strand through the darts `1`, `3` passing over if `b` is true and under otherwise, and
  `Diagram.Example.kinkCodeOrientation b`: its orientation in which the curve runs out of the
  crossing along the darts `1` and `2`.
-/

open Set

noncomputable section

namespace Diagram

namespace Example

/-! ### The round circle -/

/-- The round circle as a plane diagram with one component and no crossing. -/
def roundPlane : PlaneDiagram 1 where
  toFun _ := roundCurve
  contDiff' _ := contDiff_roundCurve
  periodic' _ := periodic_roundCurve
  deriv_ne_zero' _ := deriv_roundCurve_ne_zero
  transversal' i j _ _ h hne := absurd ⟨Subsingleton.elim i j, roundCurve_injective h⟩ hne
  no_triple' i j _ _ _ _ h _ := Or.inl ⟨Subsingleton.elim i j, roundCurve_injective h⟩
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j _ _ h hne := absurd ⟨Subsingleton.elim i j, roundCurve_injective h⟩ hne

theorem roundPlane_apply (i : Fin 1) (t : ℝ) : roundPlane i t = roundCurve t := rfl

/-- The round circle has no crossing. -/
theorem roundPlane_crossings : roundPlane.crossings = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨i, j, s, t, h1, h2, hne⟩
  exact hne ⟨Subsingleton.elim i j, roundCurve_injective (h1.trans h2.symm)⟩

/-! ### The circle with one kink -/

/-- The figure-eight curve as a plane diagram with one component and one crossing, at the origin;
the branch through the parameter `0`, with velocity `(1, 1)`, passes over the branch through the
parameter `π`, with velocity `(-1, 1)`. -/
def kinkPlane : PlaneDiagram 1 where
  toFun _ := kinkCurve
  contDiff' _ := contDiff_kinkCurve
  periodic' _ := periodic_kinkCurve
  deriv_ne_zero' _ := deriv_kinkCurve_ne_zero
  transversal' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨hs, ht, hc, h1⟩ := kinkCurve_double_point h hne'
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [deriv_kinkCurve, deriv_kinkCurve]
    simp only [planeDet]
    rw [kinkVelocity_det hs ht hc]
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
  no_triple' i j k s t u h h' := by
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := not_or.1 hcon |>.imp_right not_or.1
    have h1' : ¬ ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun hk => h1 ⟨Subsingleton.elim i j, hk⟩
    have h2' : ¬ ∃ m : ℤ, t - u = m * (2 * Real.pi) := fun hk => h2 ⟨Subsingleton.elim j k, hk⟩
    obtain ⟨hs, -, hc, -⟩ := kinkCurve_double_point h h1'
    obtain ⟨-, hu, hc', -⟩ := kinkCurve_double_point h' h2'
    exact h3 ⟨Subsingleton.elim i k,
      Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hc, hc', neg_neg]) (hs.trans hu.symm)⟩
  IsOver _ t := Real.cos t = 1
  isOver_periodic' _ t := by rw [Real.cos_add_two_pi]
  isOver_crossing' i s h := by
    have hs : Real.sin s = 0 := by
      have h3 := Real.sin_sq_add_cos_sq s
      rw [h] at h3
      nlinarith
    refine ⟨i, s + Real.pi, ?_, ?_⟩
    · rw [(kinkCurve_eq_zero_iff s).2 hs, (kinkCurve_eq_zero_iff (s + Real.pi)).2 (by
        rw [Real.sin_add_pi, hs, neg_zero])]
    · rintro ⟨-, m, hm⟩
      have hpi := Real.pi_pos
      have h1 : (m : ℝ) * 2 = -1 := by
        have : (m : ℝ) * 2 * Real.pi = (-1) * Real.pi := by linarith
        exact mul_right_cancel₀ hpi.ne' this
      have h2 : ((2 * m : ℤ) : ℝ) = -1 := by push_cast; linarith
      have h3 : (2 * m : ℤ) = -1 := by exact_mod_cast h2
      omega
  isOver_xor' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨-, -, hc, h1⟩ := kinkCurve_double_point h hne'
    constructor
    · intro h2 h3
      rw [h2, h3] at hc
      norm_num at hc
    · intro h2
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd (by linarith) h2

theorem kinkPlane_apply (i : Fin 1) (t : ℝ) : kinkPlane i t = kinkCurve t := rfl

theorem kinkPlane_isOver_iff (i : Fin 1) (t : ℝ) : kinkPlane.IsOver i t ↔ Real.cos t = 1 :=
  Iff.rfl

/-- The parameters `0` and `π` are different points of the circle. -/
theorem not_sameParam_zero_pi (i j : Fin 1) : ¬ SameParam i j 0 Real.pi := by
  rintro ⟨-, m, hm⟩
  have hpi := Real.pi_pos
  have h1 : (m : ℝ) * 2 = -1 := by
    have : (m : ℝ) * 2 * Real.pi = (-1) * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' this
  have h2 : ((2 * m : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : (2 * m : ℤ) = -1 := by exact_mod_cast h2
  omega

/-- The parameters `π` and `0` are different points of the circle. -/
theorem not_sameParam_pi_zero (i j : Fin 1) : ¬ SameParam i j Real.pi 0 :=
  fun h => not_sameParam_zero_pi j i h.symm

/-- The figure-eight diagram passes through the origin at the parameters `0` and `π`. -/
theorem kinkPlane_zero_eq_pi (i j : Fin 1) : kinkPlane i 0 = kinkPlane j Real.pi := by
  rw [kinkPlane_apply, kinkPlane_apply, (kinkCurve_eq_zero_iff 0).2 Real.sin_zero,
    (kinkCurve_eq_zero_iff Real.pi).2 Real.sin_pi]

/-- The only crossing of the figure-eight diagram is the origin. -/
theorem kinkPlane_crossings : kinkPlane.crossings = {0} := by
  ext p
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨hs, -, -, -⟩ := kinkCurve_double_point (h1.trans h2.symm) hne'
    rw [← h1]
    exact (kinkCurve_eq_zero_iff s).2 hs
  · rintro rfl
    exact ⟨0, 0, 0, Real.pi, (kinkCurve_eq_zero_iff 0).2 Real.sin_zero,
      (kinkCurve_eq_zero_iff Real.pi).2 Real.sin_pi, not_sameParam_zero_pi 0 0⟩

/-- A point of the figure-eight diagram is a crossing exactly when its parameter is a zero of the
sine. -/
theorem kinkPlane_mem_crossings_iff (i : Fin 1) (t : ℝ) :
    kinkPlane i t ∈ kinkPlane.crossings ↔ Real.sin t = 0 := by
  rw [kinkPlane_crossings, mem_singleton_iff, kinkPlane_apply, kinkCurve_eq_zero_iff]

/-- The figure-eight diagram has one crossing. -/
theorem kinkPlane_crossingNumber : kinkPlane.crossingNumber = 1 := by
  rw [PlaneDiagram.crossingNumber, kinkPlane_crossings, ncard_singleton]

/-- The branch through the parameter `0` is the overcrossing. -/
theorem kinkPlane_isOver_zero (i : Fin 1) : kinkPlane.IsOver i 0 := Real.cos_zero

/-- The branch through the parameter `π` is the undercrossing. -/
theorem kinkPlane_not_isOver_pi (i : Fin 1) : ¬ kinkPlane.IsOver i Real.pi := by
  rw [kinkPlane_isOver_iff, Real.cos_pi]
  norm_num

/-- The velocities at the parameters `0` and `π`, in this order, form a positive pair. -/
theorem planeDet_deriv_kinkPlane_zero_pi (i j : Fin 1) :
    planeDet (deriv (kinkPlane i) 0) (deriv (kinkPlane j) Real.pi) = 2 := by
  show planeDet (deriv kinkCurve 0) (deriv kinkCurve Real.pi) = 2
  rw [deriv_kinkCurve, deriv_kinkCurve]
  simp only [planeDet]
  rw [kinkVelocity_det Real.sin_zero Real.sin_pi (by rw [Real.cos_zero, Real.cos_pi, neg_neg]),
    Real.cos_zero, mul_one]

/-- The velocities at the parameters `π` and `0`, in this order, form a negative pair. -/
theorem planeDet_deriv_kinkPlane_pi_zero (i j : Fin 1) :
    planeDet (deriv (kinkPlane i) Real.pi) (deriv (kinkPlane j) 0) = -2 := by
  rw [planeDet_swap, planeDet_deriv_kinkPlane_zero_pi]

/-- The crossing of the figure-eight diagram is positive: the writhe is `1`. -/
theorem kinkPlane_writhe : kinkPlane.writhe = 1 := by
  rw [PlaneDiagram.writhe, kinkPlane_crossings, finsum_mem_singleton]
  have h := kinkPlane.localWrithe_eq_one (kinkPlane_zero_eq_pi 0 0) (kinkPlane_isOver_zero 0)
    (kinkPlane_not_isOver_pi 0) (by rw [planeDet_deriv_kinkPlane_zero_pi]; norm_num)
  rw [kinkPlane_apply, (kinkCurve_eq_zero_iff 0).2 Real.sin_zero] at h
  exact h

/-- A point of the figure-eight diagram whose parameter is a zero `x` of the sine is the image of
the single crossing of a code with one crossing. -/
theorem bijOn_kinkPlane (i : Fin 1) {x : ℝ} (hx : Real.sin x = 0) :
    BijOn (fun _ : Fin 1 => kinkPlane i x) univ kinkPlane.crossings := by
  have h0 : kinkPlane i x = 0 := (kinkCurve_eq_zero_iff x).2 hx
  rw [kinkPlane_crossings]
  refine ⟨fun _ _ => h0, fun a _ b _ _ => Subsingleton.elim a b, fun p hp => ⟨0, mem_univ _, ?_⟩⟩
  rw [mem_singleton_iff.1 hp]
  exact h0

/-- Between two consecutive zeros of the sine the figure-eight diagram meets no crossing. -/
theorem kinkPlane_not_mem_crossings (i : Fin 1) {x : ℝ} (hx : Real.sin x = 0) :
    ∀ θ ∈ Ioo 0 Real.pi, kinkPlane i (x + θ) ∉ kinkPlane.crossings := by
  intro θ hθ
  rw [kinkPlane_mem_crossings_iff, Real.sin_add, hx, zero_mul, zero_add]
  have h1 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rcases cos_eq_one_or_neg_one_of_sin_eq_zero hx with h2 | h2 <;> rw [h2] <;> linarith

/-- The single component of the figure-eight diagram passes through a crossing. -/
theorem card_kinkPlane_free : Nat.card {i : Fin 1 // ∀ t, kinkPlane i t ∉ kinkPlane.crossings} = 0 := by
  have : IsEmpty {i : Fin 1 // ∀ t, kinkPlane i t ∉ kinkPlane.crossings} :=
    ⟨fun ⟨i, hi⟩ => hi 0 ((kinkPlane_mem_crossings_iff i 0).2 Real.sin_zero)⟩
  exact Nat.card_of_isEmpty

/-- The code with one crossing whose two arcs join the darts `0`, `1` and the darts `2`, `3`; the
strand through the darts `1` and `3` passes over if `b` is true, under if `b` is false. -/
def kinkCode (b : Bool) : PD :=
  ⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd (fun _ => b), PD.overOfOdd_rot _, 0⟩

/-- Each arc of the figure-eight has exactly one end among the darts `1` and `2`. -/
theorem kinkOut_edge : ∀ d : Fin 1 × ZMod 4,
    decide ((kinkEdge d).2 = 1 ∨ (kinkEdge d).2 = 2) = !decide (d.2 = 1 ∨ d.2 = 2) := by
  decide

/-- Each strand through the crossing has exactly one end among the darts `1` and `2`. -/
theorem kinkOut_opp : ∀ d : Fin 1 × ZMod 4,
    decide (d.2 + 2 = 1 ∨ d.2 + 2 = 2) = !decide (d.2 = 1 ∨ d.2 = 2) := by
  decide

/-- The orientation of a code with one crossing in which the curve runs out of the crossing along
the darts `1` and `2`, and arrives along the darts `0` and `3`. -/
def kinkCodeOrientation (b : Bool) : (kinkCode b).Orientation where
  out d := decide (d.2 = 1 ∨ d.2 = 2)
  out_edge := kinkOut_edge
  out_opp := kinkOut_opp
  loopDir i := i.elim0

/-- The writhe of the oriented code with one crossing: `1` if the strand through the darts `1`, `3`
passes over, `-1` otherwise. -/
theorem writhe_kinkCode :
    (kinkCode true).writhe (kinkCodeOrientation true) = 1 ∧
      (kinkCode false).writhe (kinkCodeOrientation false) = -1 := by
  decide

/-- Parameters for the four darts of a code with one crossing on the figure-eight diagram: the
darts `0` and `2` sit at the parameter `x`, the darts `1` and `3` at the parameter `y`. -/
def kinkPar (x y : ℝ) : Fin 1 × ZMod 4 → ℝ
  | (_, 0) => x
  | (_, 1) => y
  | (_, 2) => x
  | (_, 3) => y

theorem kinkPar_zero (x y : ℝ) (c : Fin 1) : kinkPar x y (c, 0) = x := rfl

theorem kinkPar_one (x y : ℝ) (c : Fin 1) : kinkPar x y (c, 1) = y := rfl

/-- Opposite darts sit at the same parameter. -/
theorem kinkPar_opp (x y : ℝ) (d : Fin 1 × ZMod 4) : kinkPar x y (d.1, d.2 + 2) = kinkPar x y d := by
  obtain ⟨c, i⟩ := d
  fin_cases i <;> rfl

/-- The arcs of a code with one crossing on the figure-eight diagram: when the strand through the
darts `0`, `2` and the strand through the darts `1`, `3` sit at the two parameters of the crossing,
half a period apart, the curve runs from the dart `1` to the dart `0` and from the dart `2` to the
dart `3` without meeting the crossing in between. -/
theorem kinkPlane_arcs {x y : ℝ} (hx : Real.sin x = 0) (hy : Real.sin y = 0)
    (hxy : SameParam (0 : Fin 1) 0 x (y + Real.pi)) (hyx : SameParam (0 : Fin 1) 0 y (x + Real.pi))
    (d : Fin 1 × ZMod 4) (hd : decide (d.2 = 1 ∨ d.2 = 2) = true) :
    ∃ δ > 0, SameParam (0 : Fin 1) 0 (kinkPar x y (kinkEdge d)) (kinkPar x y d + δ) ∧
      ∀ θ ∈ Ioo 0 δ, kinkPlane 0 (kinkPar x y d + θ) ∉ kinkPlane.crossings := by
  obtain ⟨c, i⟩ := d
  fin_cases c
  fin_cases i
  · exact absurd hd (by decide)
  · exact ⟨Real.pi, Real.pi_pos, hxy, kinkPlane_not_mem_crossings 0 hy⟩
  · exact ⟨Real.pi, Real.pi_pos, hyx, kinkPlane_not_mem_crossings 0 hx⟩
  · exact absurd hd (by decide)

/-- The parameter `π` is the parameter `0` moved by half a period. -/
theorem sameParam_pi_zero_add_pi : SameParam (0 : Fin 1) 0 Real.pi (0 + Real.pi) :=
  ⟨rfl, 0, by simp⟩

/-- The parameter `0` is the parameter `π` moved by half a period. -/
theorem sameParam_zero_pi_add_pi : SameParam (0 : Fin 1) 0 0 (Real.pi + Real.pi) :=
  ⟨rfl, -1, by push_cast; ring⟩

end Example

end Diagram
