/-
The plane diagram of the trefoil knot and the placing of the standard trefoil code on it.
-/
import Canon.Diagram.Basic
import Canon.Diagram.Projection
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Knot.TrefoilProjection

/-!
# The plane diagram of the trefoil

The vertical projection of the trefoil curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` is a plane diagram with three crossings.
The curve passes through a crossing exactly at the six parameters `π / 6 + m * (π / 3)`,
`m = 0, …, 5`, modulo `2π`: at even `m` on the upper branch and at odd `m` on the lower branch,
and the parameters `m` and `m + 3` give the same crossing.

* `Diagram.Example.trefoilPlane`: this plane diagram, the higher branch passing over.
* `Diagram.Example.trefoilPlane_isProjectionOf`: it is the vertical projection of the left trefoil
  `Knot.leftTrefoil`.
* `Diagram.Example.trefoilCode b`: the code with three crossings and the arcs of the standard
  trefoil diagram, the strands through the darts `1`, `3` passing over if `b` is true, and
  `Diagram.Example.trefoilCodeOrientation b`, its orientation in which the curve runs out of
  every crossing along the darts `2` and `3`.
* `Diagram.Example.trefoilSlot`: the index `m` of the parameter at which a dart of that code sits
  on the plane diagram, with the facts that make this a placing of the code.
-/

open Set Real

open scoped ContDiff

noncomputable section

namespace Diagram

namespace Example

open TrefoilProjection

/-! ### The round circle over the unknot -/

/-- The round circle is the vertical projection of the unknot. -/
theorem roundPlane_isProjectionOf_unknot : roundPlane.IsProjectionOf Knot.unknot := by
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · ext a
    fin_cases a <;> rfl
  · exact absurd ⟨Subsingleton.elim i j, roundCurve_injective h⟩ hne

/-! ### The projected curve -/

/-- The vertical projection of the trefoil curve. -/
def trefoilPlaneCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x t, y t]

theorem trefoilPlaneCurve_eq_iff {s t : ℝ} :
    trefoilPlaneCurve s = trefoilPlaneCurve t ↔ x s = x t ∧ y s = y t := by
  constructor
  · intro h
    exact ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1⟩
  · rintro ⟨h1, h2⟩
    simp only [trefoilPlaneCurve, h1, h2]

/-- The projected trefoil curve is smooth. -/
theorem contDiff_trefoilPlaneCurve : ContDiff ℝ ∞ trefoilPlaneCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun t : ℝ => (2 + cos (3 * t)) * cos (2 * t)
    exact (contDiff_const.add (contDiff_cos.comp (contDiff_const.mul contDiff_id))).mul
      (contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · show ContDiff ℝ ∞ fun t : ℝ => (2 + cos (3 * t)) * sin (2 * t)
    exact (contDiff_const.add (contDiff_cos.comp (contDiff_const.mul contDiff_id))).mul
      (contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- The projected trefoil curve has period `2π`. -/
theorem periodic_trefoilPlaneCurve : Function.Periodic trefoilPlaneCurve (2 * π) := by
  intro t
  simp only [trefoilPlaneCurve, x_periodic t, y_periodic t]

/-- The velocity of the projected trefoil curve. -/
theorem hasDerivAt_trefoilPlaneCurve (t : ℝ) :
    HasDerivAt trefoilPlaneCurve (!₂[dx t, dy t] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_x t
  · exact hasDerivAt_y t

theorem deriv_trefoilPlaneCurve (t : ℝ) :
    deriv trefoilPlaneCurve t = (!₂[dx t, dy t] : EuclideanSpace ℝ (Fin 2)) :=
  (hasDerivAt_trefoilPlaneCurve t).deriv

/-- The determinant of the velocities of the projected trefoil curve at two parameters. -/
theorem planeDet_deriv_trefoilPlaneCurve (s t : ℝ) :
    planeDet (deriv trefoilPlaneCurve s) (deriv trefoilPlaneCurve t) = dx s * dy t - dy s * dx t := by
  rw [deriv_trefoilPlaneCurve, deriv_trefoilPlaneCurve]
  rfl

/-- The velocity of the projected trefoil curve vanishes nowhere. -/
theorem deriv_trefoilPlaneCurve_ne_zero (t : ℝ) : deriv trefoilPlaneCurve t ≠ 0 := by
  rw [deriv_trefoilPlaneCurve]
  intro h0
  exact velocity_ne_zero t ⟨congrFun (congrArg WithLp.ofLp h0) 0, congrFun (congrArg WithLp.ofLp h0) 1⟩

/-- Two real numbers that differ by an odd multiple of `π` do not differ by a multiple of `2π`. -/
theorem not_exists_int_of_sub_eq_pi_add {a b : ℝ} {k : ℤ} (h : a - b = π + k * (2 * π)) :
    ¬ ∃ m : ℤ, a - b = m * (2 * π) := by
  rintro ⟨m, hm⟩
  have hpi := pi_pos
  have h1 : ((m - k : ℤ) : ℝ) * 2 = 1 := by
    have : ((m : ℝ) - k) * 2 * π = 1 * π := by linarith
    have := mul_right_cancel₀ hpi.ne' this
    push_cast
    linarith
  push_cast at h1
  have h2 : ((2 * (m - k) : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : (2 * (m - k) : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- Where the height is `1`, the projected trefoil curve passes through a double point. -/
theorem cos_three_mul_eq_zero_of_z_eq_one {t : ℝ} (h : z t = 1) : cos (3 * t) = 0 := by
  have h1 := sin_sq_add_cos_sq (3 * t)
  simp only [z] at h
  rw [h] at h1
  nlinarith

/-- Where the height is `-1`, the projected trefoil curve passes through a double point. -/
theorem cos_three_mul_eq_zero_of_z_eq_neg_one {t : ℝ} (h : z t = -1) : cos (3 * t) = 0 := by
  have h1 := sin_sq_add_cos_sq (3 * t)
  simp only [z] at h
  rw [h] at h1
  nlinarith

/-- The two branches through a double point of the projected trefoil curve: the parameters differ
by an odd multiple of `π` and the heights are opposite, one `1` and the other `-1`. -/
theorem trefoilPlaneCurve_double_point {s t : ℝ} (h : trefoilPlaneCurve s = trefoilPlaneCurve t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * π)) :
    cos (3 * t) = 0 ∧ (∃ k : ℤ, s - t = π + k * (2 * π)) ∧ z s = -z t ∧ (z t = 1 ∨ z t = -1) := by
  rcases (same_projection_iff s t).1 (trefoilPlaneCurve_eq_iff.1 h) with h1 | ⟨h0, k, hk⟩
  · exact absurd h1 hne
  · refine ⟨h0, ⟨k, hk⟩, ?_, height_of_cos_eq_zero h0⟩
    have hs : s = t + π + k * (2 * π) := by linarith
    rw [hs, z_add_pi]

/-! ### The plane diagram -/

/-- The plane diagram of the trefoil: the vertical projection of the trefoil curve, with the
branch of height `1` passing over the branch of height `-1` at each of the three crossings. -/
def trefoilPlane : PlaneDiagram 1 where
  toFun _ := trefoilPlaneCurve
  contDiff' _ := contDiff_trefoilPlaneCurve
  periodic' _ := periodic_trefoilPlaneCurve
  deriv_ne_zero' _ := deriv_trefoilPlaneCurve_ne_zero
  transversal' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * π) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨h0, ⟨k, hk⟩, -, -⟩ := trefoilPlaneCurve_double_point h hne'
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [planeDet_deriv_trefoilPlaneCurve]
    have h1 := transverse_of_double_point h0 hk
    intro h2
    exact h1 (by linarith)
  no_triple' i j k s t u h h' := by
    rcases no_triple_point (trefoilPlaneCurve_eq_iff.1 h) (trefoilPlaneCurve_eq_iff.1 h') with
      h1 | h1 | h1
    · exact Or.inl ⟨Subsingleton.elim i j, h1⟩
    · exact Or.inr (Or.inl ⟨Subsingleton.elim j k, h1⟩)
    · exact Or.inr (Or.inr ⟨Subsingleton.elim i k, h1⟩)
  IsOver _ t := z t = 1
  isOver_periodic' _ t := by rw [z_periodic t]
  isOver_crossing' i s h := by
    have h0 := cos_three_mul_eq_zero_of_z_eq_one h
    have hk : s + π - s = π + (0 : ℤ) * (2 * π) := by push_cast; ring
    refine ⟨i, s + π, ?_, ?_⟩
    · exact (trefoilPlaneCurve_eq_iff.2 ((same_projection_iff (s + π) s).2 (Or.inr ⟨h0, 0, hk⟩))).symm
    · rintro ⟨-, m, hm⟩
      exact not_exists_int_of_sub_eq_pi_add hk ⟨-m, by push_cast; linarith⟩
  isOver_xor' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * π) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨-, -, hz, h1⟩ := trefoilPlaneCurve_double_point h hne'
    constructor
    · intro h2 h3
      rw [h2, h3] at hz
      norm_num at hz
    · intro h2
      rcases h1 with h1 | h1
      · exact absurd h1 h2
      · rw [hz, h1, neg_neg]

theorem trefoilPlane_apply (i : Fin 1) (t : ℝ) : trefoilPlane i t = trefoilPlaneCurve t := rfl

theorem trefoilPlane_isOver_iff (i : Fin 1) (t : ℝ) : trefoilPlane.IsOver i t ↔ z t = 1 := Iff.rfl

/-- The plane diagram of the trefoil is the vertical projection of the left trefoil. -/
theorem trefoilPlane_isProjectionOf : trefoilPlane.IsProjectionOf Knot.leftTrefoil := by
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · ext a
    fin_cases a <;> rfl
  · have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * π) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨-, -, hz, h1⟩ := trefoilPlaneCurve_double_point h hne'
    show z s = 1 ↔ z t < z s
    rcases h1 with h1 | h1 <;> rw [hz, h1] <;> norm_num

/-- A point of the plane diagram of the trefoil is a crossing exactly when `cos 3t` vanishes at
its parameter. -/
theorem trefoilPlane_mem_crossings_iff (i : Fin 1) (t : ℝ) :
    trefoilPlane i t ∈ trefoilPlane.crossings ↔ cos (3 * t) = 0 := by
  constructor
  · rintro ⟨a, b, s, u, h1, h2, hne⟩
    have hne' : ¬ ∃ k : ℤ, s - u = k * (2 * π) := fun hk => hne ⟨Subsingleton.elim a b, hk⟩
    have hsu : trefoilPlaneCurve s = trefoilPlaneCurve u := h1.trans h2.symm
    obtain ⟨h0u, ⟨k, hk⟩, -, -⟩ := trefoilPlaneCurve_double_point hsu hne'
    have h0s : cos (3 * s) = 0 := by
      have hs : 3 * s = 3 * u + π + (3 * k + 1 : ℤ) * (2 * π) := by push_cast; linarith
      rw [hs, cos_add_int_mul_two_pi, cos_add_pi, h0u, neg_zero]
    have hts : trefoilPlaneCurve t = trefoilPlaneCurve s := h1.symm
    rcases (same_projection_iff t s).1 (trefoilPlaneCurve_eq_iff.1 hts) with ⟨m, hm⟩ | ⟨-, m, hm⟩
    · have ht : 3 * t = 3 * s + (3 * m : ℤ) * (2 * π) := by push_cast; linarith
      rw [ht, cos_add_int_mul_two_pi, h0s]
    · have ht : 3 * t = 3 * s + π + (3 * m + 1 : ℤ) * (2 * π) := by push_cast; linarith
      rw [ht, cos_add_int_mul_two_pi, cos_add_pi, h0s, neg_zero]
  · intro h0
    have hk : t + π - t = π + (0 : ℤ) * (2 * π) := by push_cast; ring
    refine ⟨i, i, t, t + π, rfl, ?_, ?_⟩
    · exact trefoilPlaneCurve_eq_iff.2 ((same_projection_iff (t + π) t).2 (Or.inr ⟨h0, 0, hk⟩))
    · rintro ⟨-, m, hm⟩
      exact not_exists_int_of_sub_eq_pi_add hk ⟨-m, by push_cast; linarith⟩

/-! ### The six crossing parameters -/

/-- The `m`-th crossing parameter of the plane diagram of the trefoil: `π / 6 + m * (π / 3)`. -/
def trefoilParam (m : ℕ) : ℝ := π / 6 + m * (π / 3)

theorem cos_three_mul_trefoilParam (m : ℕ) : cos (3 * trefoilParam m) = 0 := by
  have h : 3 * trefoilParam m = π / 2 + m * π := by simp only [trefoilParam]; ring
  rw [h, cos_add_nat_mul_pi, cos_pi_div_two, mul_zero]

/-- The height at the `m`-th crossing parameter is `1` for even `m` and `-1` for odd `m`. -/
theorem z_trefoilParam (m : ℕ) : z (trefoilParam m) = (-1) ^ m := by
  have h : 3 * trefoilParam m = π / 2 + m * π := by simp only [trefoilParam]; ring
  simp only [z]
  rw [h, sin_add_nat_mul_pi, sin_pi_div_two, mul_one]

theorem z_trefoilParam_of_even {m : ℕ} (h : Even m) : z (trefoilParam m) = 1 := by
  rw [z_trefoilParam, h.neg_one_pow]

theorem z_trefoilParam_of_odd {m : ℕ} (h : Odd m) : z (trefoilParam m) = -1 := by
  rw [z_trefoilParam, h.neg_one_pow]

/-- Every crossing parameter gives a crossing of the plane diagram of the trefoil. -/
theorem trefoilPlane_trefoilParam_mem (i : Fin 1) (m : ℕ) :
    trefoilPlane i (trefoilParam m) ∈ trefoilPlane.crossings :=
  (trefoilPlane_mem_crossings_iff i _).2 (cos_three_mul_trefoilParam m)

/-- The crossing parameters `a` and `b` with `a - b = 3` or `a - b = -3` are the two different
parameter points of one crossing. -/
theorem trefoilPlane_trefoilParam_eq (i j : Fin 1) {a b : ℕ}
    (h : (a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) :
    trefoilPlane i (trefoilParam a) = trefoilPlane j (trefoilParam b) ∧
      ¬ SameParam i j (trefoilParam a) (trefoilParam b) := by
  have hk : ∃ k : ℤ, trefoilParam a - trefoilParam b = π + k * (2 * π) := by
    rcases h with h | h
    · refine ⟨0, ?_⟩
      have h' : (a : ℝ) - b = 3 := by exact_mod_cast h
      simp only [trefoilParam]
      push_cast
      linear_combination (π / 3) * h'
    · refine ⟨-1, ?_⟩
      have h' : (a : ℝ) - b = -3 := by exact_mod_cast h
      simp only [trefoilParam]
      push_cast
      linear_combination (π / 3) * h'
  obtain ⟨k, hk⟩ := hk
  refine ⟨?_, fun h' => not_exists_int_of_sub_eq_pi_add hk h'.2⟩
  exact trefoilPlaneCurve_eq_iff.2
    ((same_projection_iff _ _).2 (Or.inr ⟨cos_three_mul_trefoilParam b, k, hk⟩))

/-- At a crossing, the velocity of the lower branch followed by the velocity of the upper branch
is a positive pair: the crossings of the plane diagram of the trefoil are negative. -/
theorem planeDet_deriv_trefoilPlane (i j : Fin 1) {a b : ℕ} (hb : Even b)
    (h : (a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) :
    planeDet (deriv (trefoilPlane i) (trefoilParam a)) (deriv (trefoilPlane j) (trefoilParam b)) =
      24 := by
  have hk : ∃ k : ℤ, trefoilParam a - trefoilParam b = π + k * (2 * π) := by
    rcases h with h | h
    · refine ⟨0, ?_⟩
      have h' : (a : ℝ) - b = 3 := by exact_mod_cast h
      simp only [trefoilParam]
      push_cast
      linear_combination (π / 3) * h'
    · refine ⟨-1, ?_⟩
      have h' : (a : ℝ) - b = -3 := by exact_mod_cast h
      simp only [trefoilParam]
      push_cast
      linear_combination (π / 3) * h'
  obtain ⟨k, hk⟩ := hk
  show planeDet (deriv trefoilPlaneCurve (trefoilParam a)) (deriv trefoilPlaneCurve (trefoilParam b))
    = 24
  rw [planeDet_deriv_trefoilPlaneCurve]
  have h1 := det_over_under (cos_three_mul_trefoilParam b) (z_trefoilParam_of_even hb) hk
  linarith

/-- The crossing parameter `b` is the crossing parameter `a` moved forward by `π / 3`, when
`b = a + 1` or `b = a - 5`. -/
theorem sameParam_trefoilParam {a b : ℕ} (h : (b : ℤ) - a - 1 = 0 ∨ (b : ℤ) - a - 1 = -6) :
    SameParam (0 : Fin 1) 0 (trefoilParam b) (trefoilParam a + π / 3) := by
  rcases h with h | h
  · refine ⟨rfl, 0, ?_⟩
    have h' : (b : ℝ) - a - 1 = 0 := by exact_mod_cast h
    simp only [trefoilParam]
    push_cast
    linear_combination (π / 3) * h'
  · refine ⟨rfl, -1, ?_⟩
    have h' : (b : ℝ) - a - 1 = -6 := by exact_mod_cast h
    simp only [trefoilParam]
    push_cast
    linear_combination (π / 3) * h'

/-- Between two consecutive crossing parameters the plane diagram of the trefoil meets no
crossing. -/
theorem trefoilPlane_not_mem_crossings (i : Fin 1) (m : ℕ) :
    ∀ θ ∈ Ioo 0 (π / 3), trefoilPlane i (trefoilParam m + θ) ∉ trefoilPlane.crossings := by
  intro θ hθ
  rw [trefoilPlane_mem_crossings_iff]
  have h : 3 * (trefoilParam m + θ) = π / 2 + 3 * θ + m * π := by simp only [trefoilParam]; ring
  rw [h, cos_add_nat_mul_pi, add_comm (π / 2), cos_add_pi_div_two]
  have h1 : 0 < sin (3 * θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have h2 : ((-1 : ℝ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero h2 (by linarith)

/-- A parameter of a crossing of the plane diagram of the trefoil is one of the six crossing
parameters, up to a multiple of `2π`. -/
theorem exists_trefoilParam_of_cos_eq_zero {t : ℝ} (h : cos (3 * t) = 0) :
    ∃ r : ℕ, r < 6 ∧ ∃ q : ℤ, t = trefoilParam r + q * (2 * π) := by
  obtain ⟨m, hm⟩ := (cos_three_mul_eq_zero_iff t).1 h
  refine ⟨(m % 6).toNat, ?_, m / 6, ?_⟩
  · have h1 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 6)
    have h2 := Int.emod_nonneg m (by norm_num : (6 : ℤ) ≠ 0)
    omega
  · have h2 := Int.emod_nonneg m (by norm_num : (6 : ℤ) ≠ 0)
    have h3 : ((m % 6).toNat : ℤ) = m % 6 := Int.toNat_of_nonneg h2
    have h4 : (((m % 6).toNat : ℕ) : ℝ) = ((m % 6 : ℤ) : ℝ) := by exact_mod_cast h3
    have h5 : (m : ℝ) = ((m % 6 : ℤ) : ℝ) + 6 * ((m / 6 : ℤ) : ℝ) := by
      have := Int.emod_add_mul_ediv m 6
      exact_mod_cast this.symm
    simp only [trefoilParam]
    rw [hm, h4, h5]
    ring

/-- The plane diagram of the trefoil takes the same value at parameters that differ by a multiple
of `2π`. -/
theorem trefoilPlane_add_int_mul (i : Fin 1) (t : ℝ) (q : ℤ) :
    trefoilPlane i (t + q * (2 * π)) = trefoilPlane i t :=
  periodic_trefoilPlaneCurve.int_mul q t

/-! ### The trefoil code on the plane diagram -/

/-- The code with three crossings and the arcs of the standard diagram of the trefoil; the
strands through the darts `1` and `3` pass over if `b` is true, under if `b` is false. -/
def trefoilCode (b : Bool) : PD :=
  ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd (fun _ => b),
    PD.overOfOdd_rot _, 0⟩

/-- Each arc of the standard trefoil diagram has exactly one end among the darts `2` and `3`. -/
theorem trefoilOut_edge : ∀ d : Fin 3 × ZMod 4,
    decide ((trefoilEdge d).2 = 2 ∨ (trefoilEdge d).2 = 3) = !decide (d.2 = 2 ∨ d.2 = 3) := by
  decide

/-- Each strand through a crossing has exactly one end among the darts `2` and `3`. -/
theorem trefoilOut_opp : ∀ d : Fin 3 × ZMod 4,
    decide (d.2 + 2 = 2 ∨ d.2 + 2 = 3) = !decide (d.2 = 2 ∨ d.2 = 3) := by
  decide

/-- The orientation of a trefoil code in which the curve runs out of every crossing along the
darts `2` and `3`, and arrives along the darts `0` and `1`. -/
def trefoilCodeOrientation (b : Bool) : (trefoilCode b).Orientation where
  out d := decide (d.2 = 2 ∨ d.2 = 3)
  out_edge := trefoilOut_edge
  out_opp := trefoilOut_opp
  loopDir i := i.elim0

/-- The writhe of the oriented trefoil code: `-3` if the strands through the darts `1`, `3` pass
over, and `3` otherwise. -/
theorem writhe_trefoilCode :
    (trefoilCode true).writhe (trefoilCodeOrientation true) = -3 ∧
      (trefoilCode false).writhe (trefoilCodeOrientation false) = 3 := by
  decide

/-- Whatever direction is given to the standard trefoil diagram, the darts `0` and `1` of each
crossing are directed alike: both strands run out of the crossing or both run into it. -/
theorem trefoilEdge_out_zero_eq_out_one (f : Fin 3 × ZMod 4 → Bool)
    (he : ∀ d, f (trefoilEdge d) = !f d) (hp : ∀ d : Fin 3 × ZMod 4, f (d.1, d.2 + 2) = !f d)
    (c : Fin 3) : f (c, 0) = f (c, 1) := by
  have h1 : f (1, 3) = !f (0, 0) := he (0, 0)
  have h2 : f (1, 1) = !f (1, 3) := hp (1, 3)
  have h3 : f (2, 2) = !f (1, 1) := he (1, 1)
  have h4 : f (2, 0) = !f (2, 2) := hp (2, 2)
  have h5 : f (0, 3) = !f (2, 0) := he (2, 0)
  have h6 : f (0, 1) = !f (0, 3) := hp (0, 3)
  have h7 : f (1, 2) = !f (0, 1) := he (0, 1)
  have h8 : f (1, 0) = !f (1, 2) := hp (1, 2)
  have h9 : f (2, 3) = !f (1, 0) := he (1, 0)
  have h10 : f (2, 1) = !f (2, 3) := hp (2, 3)
  fin_cases c
  · show f (0, 0) = f (0, 1)
    rw [h6, h5, h4, h3, h2, h1]
    simp
  · show f (1, 0) = f (1, 1)
    rw [h8, h7, h6, h5, h4, h3, h2, h1]
    simp
  · show f (2, 0) = f (2, 1)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    simp

/-- The writhe of a trefoil code is the same for all its orientations: `-3` if the strands
through the darts `1`, `3` pass over, and `3` otherwise. -/
theorem writhe_trefoilCode_eq (b : Bool) (o : (trefoilCode b).Orientation) :
    (trefoilCode b).writhe o = if b then -3 else 3 := by
  have h : ∀ c : Fin 3, (trefoilCode b).sign o c = if b then -1 else 1 := by
    intro c
    have hc : o.out (c, 0) = o.out (c, 1) :=
      trefoilEdge_out_zero_eq_out_one o.out o.out_edge o.out_opp c
    show (if (o.out (c, 0) == o.out (c, 1)) != (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == b)
      then (1 : ℤ) else -1) = _
    rw [hc]
    cases b <;> simp
  refine (Fin.sum_univ_three fun c : Fin 3 => (trefoilCode b).sign o c).trans ?_
  rw [h, h, h]
  cases b <;> norm_num

/-- The index of the crossing parameter at which a dart of the trefoil code sits. -/
def trefoilSlot : Fin 3 × ZMod 4 → ℕ
  | (0, 0) => 1
  | (0, 1) => 4
  | (0, 2) => 1
  | (0, 3) => 4
  | (1, 0) => 3
  | (1, 1) => 0
  | (1, 2) => 3
  | (1, 3) => 0
  | (2, 0) => 5
  | (2, 1) => 2
  | (2, 2) => 5
  | (2, 3) => 2

/-- Opposite darts sit at the same crossing parameter. -/
theorem trefoilSlot_opp : ∀ d : Fin 3 × ZMod 4, trefoilSlot (d.1, d.2 + 2) = trefoilSlot d := by
  decide

/-- The darts `0` and `1` of a crossing sit at the two parameters of one crossing, the dart `1` on
the upper branch. -/
theorem trefoilSlot_zero_one : ∀ c : Fin 3,
    ((trefoilSlot (c, 0) : ℤ) - trefoilSlot (c, 1) = 3 ∨
      (trefoilSlot (c, 0) : ℤ) - trefoilSlot (c, 1) = -3) ∧ Even (trefoilSlot (c, 1)) := by
  decide

/-- An arc leads from a dart `2` or `3` to the dart at the next crossing parameter. -/
theorem trefoilSlot_edge : ∀ d : Fin 3 × ZMod 4, decide (d.2 = 2 ∨ d.2 = 3) = true →
    ((trefoilSlot (trefoilEdge d) : ℤ) - trefoilSlot d - 1 = 0 ∨
      (trefoilSlot (trefoilEdge d) : ℤ) - trefoilSlot d - 1 = -6) := by
  decide

/-- The darts `0` of the three crossings sit at the parameters `1`, `3`, `5`. -/
theorem trefoilSlot_zero : ∀ c : Fin 3, trefoilSlot (c, 0) = 2 * c.val + 1 := by
  decide

/-- The indices below six of the crossing parameters never exceed five. -/
theorem trefoilSlot_lt : ∀ d : Fin 3 × ZMod 4, trefoilSlot d < 6 := by
  decide

/-- Two of the six crossing parameters give the same point of the plane diagram of the trefoil
only if their indices agree or differ by three. -/
theorem eq_or_sub_eq_of_trefoilPlane_eq (i j : Fin 1) {a b : ℕ} (ha : a < 6) (hb : b < 6)
    (h : trefoilPlane i (trefoilParam a) = trefoilPlane j (trefoilParam b)) :
    a = b ∨ (a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3 := by
  have hpi := pi_pos
  rcases (same_projection_iff _ _).1 (trefoilPlaneCurve_eq_iff.1 h) with ⟨k, hk⟩ | ⟨-, k, hk⟩
  · left
    have h1 : ((a : ℝ) - b - 6 * k) * π = 0 := by
      simp only [trefoilParam] at hk
      linarith
    have h2 : (a : ℝ) - b - 6 * k = 0 := by
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 hpi.ne'
    have h3 : (a : ℤ) - b - 6 * k = 0 := by exact_mod_cast h2
    omega
  · right
    have h1 : ((a : ℝ) - b - 3 - 6 * k) * π = 0 := by
      simp only [trefoilParam] at hk
      linarith
    have h2 : (a : ℝ) - b - 3 - 6 * k = 0 := by
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 hpi.ne'
    have h3 : (a : ℤ) - b - 3 - 6 * k = 0 := by exact_mod_cast h2
    omega

/-- The points of the plane diagram of the trefoil at the parameters of the darts `0` of the three
crossings of the code are exactly the three crossings of the diagram, each once. -/
theorem bijOn_trefoilPlane (i : Fin 1) :
    BijOn (fun c : Fin 3 => trefoilPlane i (trefoilParam (trefoilSlot (c, 0)))) univ
      trefoilPlane.crossings := by
  refine ⟨fun c _ => trefoilPlane_trefoilParam_mem i _, fun c _ c' _ h => ?_, fun p hp => ?_⟩
  · have h1 := eq_or_sub_eq_of_trefoilPlane_eq i i (trefoilSlot_lt _) (trefoilSlot_lt _) h
    rw [trefoilSlot_zero, trefoilSlot_zero] at h1
    have hc := c.isLt
    have hc' := c'.isLt
    ext
    push_cast at h1
    omega
  · obtain ⟨a, b, s, u, h1, h2, hne⟩ := hp
    have hmem : trefoilPlane a s ∈ trefoilPlane.crossings := ⟨a, b, s, u, rfl, h2.trans h1.symm, hne⟩
    obtain ⟨r, hr, q, hq⟩ := exists_trefoilParam_of_cos_eq_zero
      ((trefoilPlane_mem_crossings_iff a s).1 hmem)
    have hp' : p = trefoilPlane i (trefoilParam r) := by
      rw [← h1, hq, trefoilPlane_add_int_mul]
      rfl
    have key : ∀ m : ℕ, ((r : ℤ) - m = 3 ∨ (r : ℤ) - m = -3) →
        p = trefoilPlane i (trefoilParam m) := fun m hm =>
      hp'.trans (trefoilPlane_trefoilParam_eq i i hm).1
    interval_cases r
    · exact ⟨1, mem_univ _, (key 3 (by norm_num)).symm⟩
    · exact ⟨0, mem_univ _, hp'.symm⟩
    · exact ⟨2, mem_univ _, (key 5 (by norm_num)).symm⟩
    · exact ⟨1, mem_univ _, hp'.symm⟩
    · exact ⟨0, mem_univ _, (key 1 (by norm_num)).symm⟩
    · exact ⟨2, mem_univ _, hp'.symm⟩

/-- The single component of the plane diagram of the trefoil passes through a crossing. -/
theorem card_trefoilPlane_free :
    Nat.card {i : Fin 1 // ∀ t, trefoilPlane i t ∉ trefoilPlane.crossings} = 0 := by
  have : IsEmpty {i : Fin 1 // ∀ t, trefoilPlane i t ∉ trefoilPlane.crossings} :=
    ⟨fun ⟨i, hi⟩ => hi _ (trefoilPlane_trefoilParam_mem i 0)⟩
  exact Nat.card_of_isEmpty

/-- The plane diagram of the trefoil has three crossings. -/
theorem trefoilPlane_crossingNumber : trefoilPlane.crossingNumber = 3 := by
  have h := (bijOn_trefoilPlane 0).image_eq
  rw [PlaneDiagram.crossingNumber, ← h, image_univ]
  have hinj : Function.Injective
      (fun c : Fin 3 => trefoilPlane 0 (trefoilParam (trefoilSlot (c, 0)))) := fun c c' hcc =>
    (bijOn_trefoilPlane 0).injOn (mem_univ c) (mem_univ c') hcc
  rw [ncard_eq_toFinset_card', toFinset_range, Finset.card_image_of_injective _ hinj]
  rfl

end Example

end Diagram
