/-
Plane curves for examples of marked diagrams.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Plane curves for examples of diagrams on surfaces

Explicit closed curves in the plane with the facts that make them components of a diagram:
smoothness, period `2π`, nowhere vanishing velocity, the list of their double points and the
transversality of the branches there.

* `Diagram.circleCurve`: the round circle `t ↦ (cos t, sin t)`, without double points.
* `Diagram.eightCurve`: the figure-eight curve `t ↦ (sin t, sin 2t)`, with one double point.
* `Diagram.doubleCircleCurve`: the round circle run through twice, which is not generic.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- For a curve in a normed space, seen as a manifold over itself, the manifold derivative applied
to the unit vector of the line is the ordinary derivative. -/
theorem mfderiv_curve_apply_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ → V)
    (t : ℝ) : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) c t (1 : ℝ) : V) = deriv c t := by
  rw [mfderiv_eq_fderiv]
  rfl

/-- A curve in a normed space with non-zero derivative has non-zero manifold derivative. -/
theorem mfderiv_curve_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : ℝ → V}
    {t : ℝ} (h : deriv c t ≠ 0) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) c t ≠ 0 := by
  intro h0
  refine h ?_
  rw [← mfderiv_curve_apply_one, h0]
  rfl

/-- Linear independence of the derivatives of two curves in a normed space, stated with manifold
derivatives. -/
theorem linearIndependent_mfderiv_curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c c' : ℝ → V} {s t : ℝ} (h : LinearIndependent ℝ ![deriv c s, deriv c' t]) :
    LinearIndependent ℝ
      (![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) c s (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) c' t (1 : ℝ)] :
        Fin 2 → V) := by
  rwa [mfderiv_curve_apply_one, mfderiv_curve_apply_one]

/-- Two points of one circle `ℝ / 2π` whose parameters differ by `π` are different. -/
theorem not_sameParam_add_pi {n : ℕ} (i j : Fin n) (s : ℝ) : ¬ SameParam i j s (s + Real.pi) := by
  rintro ⟨-, k, hk⟩
  have hpi := Real.pi_pos
  have h1 : (k : ℝ) * 2 = -1 := by
    have : (k : ℝ) * 2 * Real.pi = (-1) * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' this
  have h2 : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : (2 * k : ℤ) = -1 := by exact_mod_cast h2
  omega


/-! ### The round circle -/

/-- The round unit circle of the plane, run counterclockwise: `t ↦ (cos t, sin t)`. -/
noncomputable def circleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin t]

/-- The round circle is a smooth curve. -/
theorem contDiff_circleCurve : ContDiff ℝ ∞ circleCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

/-- The round circle has period `2π`. -/
theorem periodic_circleCurve : Function.Periodic circleCurve (2 * Real.pi) := by
  intro t
  simp only [circleCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the round circle at `t` is `(-sin t, cos t)`. -/
theorem hasDerivAt_circleCurve (t : ℝ) :
    HasDerivAt circleCurve (!₂[-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t

/-- The velocity of the round circle vanishes nowhere. -/
theorem deriv_circleCurve_ne_zero (t : ℝ) : deriv circleCurve t ≠ 0 := by
  rw [(hasDerivAt_circleCurve t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have := Real.sin_sq_add_cos_sq t
  nlinarith

/-- The round circle is injective modulo its period. -/
theorem circleCurve_injective {s t : ℝ} (h : circleCurve s = circleCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1

/-! ### The figure-eight curve -/

/-- The figure-eight curve of the plane: `t ↦ (sin t, sin 2t)`.  It passes through the origin at
the parameters `0` and `π` and has no other double point. -/
noncomputable def eightCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin t, Real.sin (2 * t)]

/-- The figure-eight curve is smooth. -/
theorem contDiff_eightCurve : ContDiff ℝ ∞ eightCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The figure-eight curve has period `2π`. -/
theorem periodic_eightCurve : Function.Periodic eightCurve (2 * Real.pi) := by
  intro t
  have h : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
  simp only [eightCurve, Real.sin_add_two_pi, h]

/-- The velocity of the figure-eight curve at `t` is `(cos t, 2 cos 2t)`. -/
theorem hasDerivAt_eightCurve (t : ℝ) :
    HasDerivAt eightCurve (!₂[Real.cos t, 2 * Real.cos (2 * t)] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_sin t
  · exact Knot.hasDerivAt_sin_mul 2 t

/-- The velocity of the figure-eight curve vanishes nowhere. -/
theorem deriv_eightCurve_ne_zero (t : ℝ) : deriv eightCurve t ≠ 0 := by
  rw [(hasDerivAt_eightCurve t).deriv]
  intro h
  have h0 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 2 * Real.cos (2 * t) = 0 := congrFun (congrArg WithLp.ofLp h) 1
  rw [Real.cos_two_mul, h0] at h1
  norm_num at h1

/-- Two parameters of the figure-eight curve with the same image either differ by a multiple of
`2π` or are both parameters of the origin: both have sine zero, and their cosines are `1` and
`-1` in some order. -/
theorem eightCurve_eq {s t : ℝ} (h : eightCurve s = eightCurve t) :
    (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
      Real.sin s = 0 ∧ Real.sin t = 0 ∧ Real.cos s = -Real.cos t := by
  have h0 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin (2 * s) = Real.sin (2 * t) := congrFun (congrArg WithLp.ofLp h) 1
  rw [Real.sin_two_mul, Real.sin_two_mul, h0] at h1
  by_cases hc : Real.cos s = Real.cos t
  · exact Or.inl (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc h0)
  · have ht : Real.sin t = 0 := by
      have : Real.sin t * (Real.cos s - Real.cos t) = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h2
      · exact (hc (by linarith)).elim
    refine Or.inr ⟨by rw [h0, ht], ht, ?_⟩
    have hs2 := Real.sin_sq_add_cos_sq s
    have ht2 := Real.sin_sq_add_cos_sq t
    rw [h0, ht] at hs2
    rw [ht] at ht2
    have : (Real.cos s - Real.cos t) * (Real.cos s + Real.cos t) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact (hc (by linarith)).elim
    · linarith

/-- The figure-eight curve passes through the origin at every parameter with sine zero. -/
theorem eightCurve_of_sin_eq_zero {s : ℝ} (h : Real.sin s = 0) : eightCurve s = 0 := by
  ext i
  fin_cases i
  · simpa [eightCurve] using h
  · simp [eightCurve, Real.sin_two_mul, h]

/-- At a parameter of the origin the velocity of the figure-eight curve is `(cos s, 2)`. -/
theorem deriv_eightCurve_of_sin_eq_zero {s : ℝ} (h : Real.sin s = 0) :
    deriv eightCurve s = !₂[Real.cos s, 2] := by
  rw [(hasDerivAt_eightCurve s).deriv, Real.cos_two_mul]
  have h2 := Real.sin_sq_add_cos_sq s
  rw [h] at h2
  have : 2 * (2 * Real.cos s ^ 2 - 1) = 2 := by nlinarith
  rw [this]

/-- Two different points of the circle `ℝ / 2π` with the same image under the figure-eight curve
are parameters of the origin with opposite cosines. -/
theorem eightCurve_eq_of_not_sameParam {n : ℕ} {i j : Fin n} (hij : i = j) {s t : ℝ}
    (h : eightCurve s = eightCurve t) (hne : ¬ SameParam i j s t) :
    Real.sin s = 0 ∧ Real.sin t = 0 ∧ Real.cos s = -Real.cos t := by
  rcases eightCurve_eq h with hk | h1
  · exact (hne ⟨hij, hk⟩).elim
  · exact h1

/-- The two branches of the figure-eight curve at the origin are transversal. -/
theorem eightCurve_transversal {s t : ℝ} (hs : Real.sin s = 0) (ht : Real.sin t = 0)
    (hc : Real.cos s = -Real.cos t) :
    LinearIndependent ℝ ![deriv eightCurve s, deriv eightCurve t] := by
  rw [deriv_eightCurve_of_sin_eq_zero hs, deriv_eightCurve_of_sin_eq_zero ht]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have e0 := congrFun (congrArg WithLp.ofLp hab) 0
  have e1 := congrFun (congrArg WithLp.ofLp hab) 1
  simp at e0 e1
  have h2 := Real.sin_sq_add_cos_sq t
  rw [ht] at h2
  rw [hc] at e0
  have hab' : a = -b := by linarith
  subst hab'
  have h3 : b * Real.cos t = 0 := by linarith
  have h4 : Real.cos t ≠ 0 := by
    intro h0
    rw [h0] at h2
    norm_num at h2
  have hb : b = 0 := (mul_eq_zero.1 h3).resolve_right h4
  simp [hb]

/-- No three different points of the circle have the same image under the figure-eight curve. -/
theorem eightCurve_no_triple {s t u : ℝ} (h : eightCurve s = eightCurve t)
    (h' : eightCurve t = eightCurve u) :
    (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨ (∃ k : ℤ, t - u = k * (2 * Real.pi)) ∨
      ∃ k : ℤ, s - u = k * (2 * Real.pi) := by
  rcases eightCurve_eq h with h1 | ⟨hs, -, h1⟩
  · exact Or.inl h1
  rcases eightCurve_eq h' with h2 | ⟨-, -, h2⟩
  · exact Or.inr (Or.inl h2)
  rcases eightCurve_eq (h.trans h') with h3 | ⟨-, -, h3⟩
  · exact Or.inr (Or.inr h3)
  have h4 := Real.sin_sq_add_cos_sq s
  rw [hs] at h4
  have h5 : Real.cos s = 0 := by linarith
  rw [h5] at h4
  norm_num at h4

/-- A real number with sine zero is a multiple of `2π` (and then its cosine is `1`) or `π` plus a
multiple of `2π` (and then its cosine is `-1`). -/
theorem exists_int_of_sin_eq_zero {s : ℝ} (h : Real.sin s = 0) :
    (Real.cos s = 1 ∧ ∃ m : ℤ, s = m * (2 * Real.pi)) ∨
      (Real.cos s = -1 ∧ ∃ m : ℤ, s = Real.pi + m * (2 * Real.pi)) := by
  obtain ⟨a, ha⟩ := Real.sin_eq_zero_iff.1 h
  rcases Int.even_or_odd' a with ⟨m, rfl | rfl⟩
  · left
    have hs : s = m * (2 * Real.pi) := by rw [← ha]; push_cast; ring
    exact ⟨by rw [hs, Real.cos_int_mul_two_pi], m, hs⟩
  · right
    have hs : s = Real.pi + m * (2 * Real.pi) := by rw [← ha]; push_cast; ring
    refine ⟨?_, m, hs⟩
    rw [hs, add_comm, Real.cos_add_pi, Real.cos_int_mul_two_pi]

/-- The parameters of the double point of the figure-eight curve: of two different points of the
circle with the same image, one is `0` and the other is `π`, modulo `2π`. -/
theorem eightCurve_param_cases {s t : ℝ} (h : eightCurve s = eightCurve t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    (∃ m n : ℤ, s = m * (2 * Real.pi) ∧ t = Real.pi + n * (2 * Real.pi)) ∨
      ∃ m n : ℤ, s = Real.pi + m * (2 * Real.pi) ∧ t = n * (2 * Real.pi) := by
  rcases eightCurve_eq h with hk | ⟨hs, ht, hc⟩
  · exact (hne hk).elim
  rcases exists_int_of_sin_eq_zero hs with ⟨h1, m, hm⟩ | ⟨h1, m, hm⟩ <;>
    rcases exists_int_of_sin_eq_zero ht with ⟨h2, n, hn⟩ | ⟨h2, n, hn⟩
  · rw [h1, h2] at hc
    norm_num at hc
  · exact Or.inl ⟨m, n, hm, hn⟩
  · exact Or.inr ⟨m, n, hm, hn⟩
  · rw [h1, h2] at hc
    norm_num at hc

/-- The figure-eight curve satisfies the transversality condition of a diagram with one
component. -/
theorem eightCurve_transversal_fin (i j : Fin 1) (s t : ℝ) (h : eightCurve s = eightCurve t)
    (hne : ¬ SameParam i j s t) :
    LinearIndependent ℝ ![deriv eightCurve s, deriv eightCurve t] := by
  obtain ⟨hs, ht, hc⟩ := eightCurve_eq_of_not_sameParam (Subsingleton.elim i j) h hne
  exact eightCurve_transversal hs ht hc

/-- The figure-eight curve satisfies the condition on triple points of a diagram with one
component. -/
theorem eightCurve_no_triple_fin (i j k : Fin 1) (s t u : ℝ) (h : eightCurve s = eightCurve t)
    (h' : eightCurve t = eightCurve u) :
    SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  rcases eightCurve_no_triple h h' with h1 | h1 | h1
  · exact Or.inl ⟨Subsingleton.elim i j, h1⟩
  · exact Or.inr (Or.inl ⟨Subsingleton.elim j k, h1⟩)
  · exact Or.inr (Or.inr ⟨Subsingleton.elim i k, h1⟩)

/-- Every parameter of the figure-eight curve with sine zero is a parameter of its double
point. -/
theorem eightCurve_vertex_fin (i : Fin 1) {s : ℝ} (h : Real.sin s = 0) :
    ∃ (j : Fin 1) (t : ℝ), eightCurve s = eightCurve t ∧ ¬ SameParam i j s t :=
  ⟨i, s + Real.pi, by
    rw [eightCurve_of_sin_eq_zero h, eightCurve_of_sin_eq_zero (by simp [h])],
    not_sameParam_add_pi i i s⟩

/-- The figure-eight curve passes through the origin at the parameters `0` and `π`, which are
different points of the circle. -/
theorem eightCurve_zero_pi (i j : Fin 1) :
    eightCurve 0 = 0 ∧ eightCurve Real.pi = 0 ∧ ¬ SameParam i j 0 Real.pi := by
  refine ⟨eightCurve_of_sin_eq_zero Real.sin_zero, eightCurve_of_sin_eq_zero Real.sin_pi, ?_⟩
  have h := not_sameParam_add_pi i j 0
  rwa [zero_add] at h

/-! ### The circle run through twice -/

/-- The round circle run through twice: `t ↦ (cos 2t, sin 2t)`.  Opposite points of the circle
`ℝ / 2π` have the same image and parallel velocities. -/
noncomputable def doubleCircleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (2 * t), Real.sin (2 * t)]

/-- The doubled circle takes the same value at `s` and at `s + π`. -/
theorem doubleCircleCurve_add_pi (s : ℝ) : doubleCircleCurve (s + Real.pi) = doubleCircleCurve s := by
  have h : 2 * (s + Real.pi) = 2 * s + 2 * Real.pi := by ring
  simp only [doubleCircleCurve, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the doubled circle at `t` is `(-2 sin 2t, 2 cos 2t)`. -/
theorem hasDerivAt_doubleCircleCurve (t : ℝ) :
    HasDerivAt doubleCircleCurve
      (!₂[-(2 * Real.sin (2 * t)), 2 * Real.cos (2 * t)] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Knot.hasDerivAt_cos_mul 2 t
  · exact Knot.hasDerivAt_sin_mul 2 t

/-- The velocities of the doubled circle at `s` and at `s + π` are equal, hence not linearly
independent. -/
theorem not_linearIndependent_deriv_doubleCircleCurve (s : ℝ) :
    ¬ LinearIndependent ℝ ![deriv doubleCircleCurve s, deriv doubleCircleCurve (s + Real.pi)] := by
  have h : 2 * (s + Real.pi) = 2 * s + 2 * Real.pi := by ring
  rw [(hasDerivAt_doubleCircleCurve s).deriv, (hasDerivAt_doubleCircleCurve (s + Real.pi)).deriv,
    h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  intro hli
  have := LinearIndependent.pair_iff.1 hli 1 (-1) (by simp)
  norm_num at this

/-- The doubled circle is a smooth curve. -/
theorem contDiff_doubleCircleCurve : ContDiff ℝ ∞ doubleCircleCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The doubled circle has period `2π`. -/
theorem periodic_doubleCircleCurve : Function.Periodic doubleCircleCurve (2 * Real.pi) := by
  intro t
  have h : t + 2 * Real.pi = t + Real.pi + Real.pi := by ring
  rw [h, doubleCircleCurve_add_pi, doubleCircleCurve_add_pi]

/-- The velocity of the doubled circle vanishes nowhere. -/
theorem deriv_doubleCircleCurve_ne_zero (t : ℝ) : deriv doubleCircleCurve t ≠ 0 := by
  rw [(hasDerivAt_doubleCircleCurve t).deriv]
  intro h
  have h0 : -(2 * Real.sin (2 * t)) = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 2 * Real.cos (2 * t) = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have := Real.sin_sq_add_cos_sq (2 * t)
  nlinarith

/-- Two parameters of the doubled circle with the same image differ by a multiple of `π`. -/
theorem doubleCircleCurve_eq {s t : ℝ} (h : doubleCircleCurve s = doubleCircleCurve t) :
    ∃ k : ℤ, s - t = k * Real.pi := by
  have h0 : Real.cos (2 * s) = Real.cos (2 * t) := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin (2 * s) = Real.sin (2 * t) := congrFun (congrArg WithLp.ofLp h) 1
  obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1
  exact ⟨k, by linarith⟩

/-- Of three points of the circle with the same image under the doubled circle, two coincide: the
doubled circle has no triple point although each of its points is a double point. -/
theorem doubleCircleCurve_no_triple_fin (i j k : Fin 1) (s t u : ℝ)
    (h : doubleCircleCurve s = doubleCircleCurve t)
    (h' : doubleCircleCurve t = doubleCircleCurve u) :
    SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  obtain ⟨a, ha⟩ := doubleCircleCurve_eq h
  obtain ⟨b, hb⟩ := doubleCircleCurve_eq h'
  rcases Int.even_or_odd' a with ⟨m, rfl | rfl⟩
  · exact Or.inl ⟨Subsingleton.elim i j, m, by rw [ha]; push_cast; ring⟩
  rcases Int.even_or_odd' b with ⟨n, rfl | rfl⟩
  · exact Or.inr (Or.inl ⟨Subsingleton.elim j k, n, by rw [hb]; push_cast; ring⟩)
  · refine Or.inr (Or.inr ⟨Subsingleton.elim i k, m + n + 1, ?_⟩)
    have : s - u = (s - t) + (t - u) := by ring
    rw [this, ha, hb]
    push_cast
    ring

end Diagram
