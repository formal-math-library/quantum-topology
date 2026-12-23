/-
Explicit three-component diagrams for the third Reidemeister move: two circles and a strand moved
across their crossing.
-/
import Canon.Lemmas.Diagram.WitnessKink

/-!
# Two circles and a strand moved across their crossing

The diagrams `Diagram.Witness.triDiagram e σ` have three components: the unit circle with centre
the origin (index `0`), the unit circle with centre `(6/5, 0)` (index `1`), both parametrized from
their common point `(3/5, 4/5)`, and a closed curve (index `2`) whose lower part is the horizontal
line of height `3/5`.  If `e` is true the middle of this flat part is raised to the height `24/25`,
so that it passes above the common point of the two circles instead of below it.  The three curves
lie at three constant heights, in the order given by the permutation `σ`: the curve `i` passes
over the curve `j` at each of their crossings exactly if `σ j < σ i`.  All crossing points have
rational coordinates.

The closed disc with centre `triCentre = (3/5, 4/5)` and radius `√(2/5)` meets each of these
diagrams in the arcs `[-arcsin (3/5), arcsin (3/5)]` of the two circles and
`[-arcsin (3/10), arcsin (3/10)]` of the third curve.  Everything a third Reidemeister move asks of
the pair `triDiagram false σ`, `triDiagram true σ` is proved here in coordinates:

* `triDiagram_eq_of_not_mem_ball`, `triDiagram_isOver_iff_of_not_mem_ball`: outside the open disc
  the two diagrams agree, with their overcrossings;
* `triDiagram_zero_mem_closedBall_iff` and its five companions: the disc and the arcs;
* `triDiagram_injOn`: no arc has a double point;
* `triDiagram_zero_eq_one_iff_of_mem`, `triDiagram_zero_eq_two_iff_of_mem`,
  `triDiagram_one_eq_two_iff_of_mem`: the three crossings in the disc, with their parameters;
* `triDiagram_isOver_iff_of_eq`: the overcrossings;
* `planeDet_deriv_triDiagram_zero_one`, `planeDet_deriv_triDiagram_zero_two_neg`,
  `planeDet_deriv_triDiagram_one_two_pos`: the signs of the three crossings.
-/

open scoped ContDiff Topology

noncomputable section

namespace Diagram

namespace Witness

/-! ### The three curves -/

/-- The first curve: the unit circle with centre the origin, parametrized from the point
`(3/5, 4/5)`. -/
def triA : ℝ → EuclideanSpace ℝ (Fin 2) :=
  planeCurve (fun s => 3 / 5 * Real.cos s - 4 / 5 * Real.sin s)
    (fun s => 4 / 5 * Real.cos s + 3 / 5 * Real.sin s)

/-- The second curve: the unit circle with centre `(6/5, 0)`, parametrized from the point
`(3/5, 4/5)`. -/
def triB : ℝ → EuclideanSpace ℝ (Fin 2) :=
  planeCurve (fun t => 6 / 5 - 3 / 5 * Real.cos t - 4 / 5 * Real.sin t)
    (fun t => 4 / 5 * Real.cos t - 3 / 5 * Real.sin t)

/-- The height of the third curve as a function of the cosine `c` of its parameter: `3/5` on
`3/5 ≤ c` (the flat part), raised to `24/25` on `49/50 ≤ c` if `e` is true (the bump, which
begins at `c = 39/40`), and `6/5 - c` on `c ≤ 2/5` (the far part). -/
def triY (e : Bool) (c : ℝ) : ℝ :=
  3 / 5 + (bif e then 9 / 25 * Real.smoothTransition (200 * c - 195) else 0) +
    (3 / 5 - c) * Real.smoothTransition (3 - 5 * c)

/-- The third curve: a closed curve with a flat lower part on the line of height `3/5`, which
crosses the two circles; if `e` is true its middle is raised to the height `24/25`, above the
common point `(3/5, 4/5)` of the two circles. -/
def triC (e : Bool) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  planeCurve (fun u => 3 / 5 + 2 * Real.sin u) (fun u => triY e (Real.cos u))

/-- The coordinates of the first curve. -/
theorem triA_apply (s : ℝ) :
    triA s = !₂[3 / 5 * Real.cos s - 4 / 5 * Real.sin s,
      4 / 5 * Real.cos s + 3 / 5 * Real.sin s] := rfl

/-- The coordinates of the second curve. -/
theorem triB_apply (t : ℝ) :
    triB t = !₂[6 / 5 - 3 / 5 * Real.cos t - 4 / 5 * Real.sin t,
      4 / 5 * Real.cos t - 3 / 5 * Real.sin t] := rfl

/-- The coordinates of the third curve. -/
theorem triC_apply (e : Bool) (u : ℝ) :
    triC e u = !₂[3 / 5 + 2 * Real.sin u, triY e (Real.cos u)] := rfl

/-- The height function of the third curve is smooth. -/
theorem contDiff_triY (e : Bool) : ContDiff ℝ ∞ (triY e) := by
  have h1 : ContDiff ℝ ∞ fun c : ℝ =>
      bif e then 9 / 25 * Real.smoothTransition (200 * c - 195) else 0 := by
    cases e
    · exact contDiff_const
    · exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have h2 : ContDiff ℝ ∞ fun c : ℝ => (3 / 5 - c) * Real.smoothTransition (3 - 5 * c) :=
    (contDiff_const.sub contDiff_id).mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  exact (contDiff_const.add h1).add h2

/-- On `c ≤ 2/5` the height of the third curve is `6/5 - c`. -/
theorem triY_of_le (e : Bool) {c : ℝ} (h : c ≤ 2 / 5) : triY e c = 6 / 5 - c := by
  have h1 : Real.smoothTransition (200 * c - 195) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition (3 - 5 * c) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  cases e <;> simp only [triY, h1, h2, cond_true, cond_false] <;> ring

/-- On `3/5 ≤ c ≤ 39/40` the height of the third curve is `3/5`. -/
theorem triY_of_ge_of_le (e : Bool) {c : ℝ} (h : 3 / 5 ≤ c) (h' : c ≤ 39 / 40) :
    triY e c = 3 / 5 := by
  have h1 : Real.smoothTransition (200 * c - 195) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition (3 - 5 * c) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  cases e <;> simp only [triY, h1, h2, cond_true, cond_false] <;> ring

/-- Without the bump the height of the third curve is `3/5` on `3/5 ≤ c`. -/
theorem triY_false_of_ge {c : ℝ} (h : 3 / 5 ≤ c) : triY false c = 3 / 5 := by
  have h2 : Real.smoothTransition (3 - 5 * c) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [triY, h2, cond_false]
  ring

/-- On `49/50 ≤ c` the height of the bump is `24/25`. -/
theorem triY_true_of_ge {c : ℝ} (h : 49 / 50 ≤ c) : triY true c = 24 / 25 := by
  have h1 : Real.smoothTransition (200 * c - 195) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (3 - 5 * c) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [triY, h1, h2, cond_true]
  ring

/-- On `3/5 ≤ c` the height of the third curve lies between `3/5` and `24/25`. -/
theorem triY_mem_of_ge (e : Bool) {c : ℝ} (h : 3 / 5 ≤ c) :
    3 / 5 ≤ triY e c ∧ triY e c ≤ 24 / 25 := by
  have h0 := Real.smoothTransition.nonneg (200 * c - 195)
  have h1 := Real.smoothTransition.le_one (200 * c - 195)
  have h2 : Real.smoothTransition (3 - 5 * c) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  cases e <;> simp only [triY, h2, cond_true, cond_false] <;> constructor <;> linarith

/-- The height of the third curve at a positive `c` is less than `6/5 + c`, its height at
`-c`. -/
theorem triY_lt (e : Bool) {c : ℝ} (hc : 0 < c) : triY e c < 6 / 5 + c := by
  rcases le_or_gt c (3 / 5) with h | h
  · have h1 : Real.smoothTransition (200 * c - 195) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have h0 := Real.smoothTransition.nonneg (3 - 5 * c)
    have h2 := Real.smoothTransition.le_one (3 - 5 * c)
    cases e <;> simp only [triY, h1, cond_true, cond_false] <;> nlinarith
  · have := (triY_mem_of_ge e h.le).2
    linarith

/-- The three curves of the diagrams for the third move. -/
def triCurve (e : Bool) : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := ![triA, triB, triC e]

/-- The three curves are smooth. -/
theorem contDiff_triCurve (e : Bool) : ∀ i, ContDiff ℝ ∞ (triCurve e i) := by
  have hc : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos
  have hs : ContDiff ℝ ∞ Real.sin := Real.contDiff_sin
  intro i
  fin_cases i
  · exact contDiff_planeCurve ((contDiff_const.mul hc).sub (contDiff_const.mul hs))
      ((contDiff_const.mul hc).add (contDiff_const.mul hs))
  · exact contDiff_planeCurve (((contDiff_const.sub (contDiff_const.mul hc))).sub
      (contDiff_const.mul hs)) ((contDiff_const.mul hc).sub (contDiff_const.mul hs))
  · exact contDiff_planeCurve (contDiff_const.add (contDiff_const.mul hs))
      ((contDiff_triY e).comp hc)

/-- The three curves have period `2π`. -/
theorem periodic_triCurve (e : Bool) : ∀ i, Function.Periodic (triCurve e i) (2 * Real.pi) := by
  intro i
  fin_cases i
  · exact periodic_planeCurve
      (fun s => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi])
      (fun s => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi])
  · exact periodic_planeCurve
      (fun s => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi])
      (fun s => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi])
  · exact periodic_planeCurve
      (fun s => by simp only [Real.sin_add_two_pi])
      (fun s => by simp only [Real.cos_add_two_pi])

/-! ### Velocities -/

/-- The velocity of the first curve: the position turned by a right angle. -/
theorem deriv_triA (s : ℝ) :
    deriv triA s = !₂[-(4 / 5 * Real.cos s + 3 / 5 * Real.sin s),
      3 / 5 * Real.cos s - 4 / 5 * Real.sin s] := by
  have h1 : HasDerivAt (fun s => 3 / 5 * Real.cos s - 4 / 5 * Real.sin s)
      (-(4 / 5 * Real.cos s + 3 / 5 * Real.sin s)) s := by
    have h := ((Real.hasDerivAt_cos s).const_mul (3 / 5 : ℝ)).sub
      ((Real.hasDerivAt_sin s).const_mul (4 / 5 : ℝ))
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => 4 / 5 * Real.cos s + 3 / 5 * Real.sin s)
      (3 / 5 * Real.cos s - 4 / 5 * Real.sin s) s := by
    have h := ((Real.hasDerivAt_cos s).const_mul (4 / 5 : ℝ)).add
      ((Real.hasDerivAt_sin s).const_mul (3 / 5 : ℝ))
    exact h.congr_deriv (by ring)
  exact deriv_planeCurve h1 h2

/-- The velocity of the second curve. -/
theorem deriv_triB (t : ℝ) :
    deriv triB t = !₂[-(4 / 5 * Real.cos t - 3 / 5 * Real.sin t),
      -(3 / 5 * Real.cos t + 4 / 5 * Real.sin t)] := by
  have h1 : HasDerivAt (fun t => 6 / 5 - 3 / 5 * Real.cos t - 4 / 5 * Real.sin t)
      (-(4 / 5 * Real.cos t - 3 / 5 * Real.sin t)) t := by
    have h := (((Real.hasDerivAt_cos t).const_mul (3 / 5 : ℝ)).const_sub (6 / 5 : ℝ)).sub
      ((Real.hasDerivAt_sin t).const_mul (4 / 5 : ℝ))
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => 4 / 5 * Real.cos t - 3 / 5 * Real.sin t)
      (-(3 / 5 * Real.cos t + 4 / 5 * Real.sin t)) t := by
    have h := ((Real.hasDerivAt_cos t).const_mul (4 / 5 : ℝ)).sub
      ((Real.hasDerivAt_sin t).const_mul (3 / 5 : ℝ))
    exact h.congr_deriv (by ring)
  exact deriv_planeCurve h1 h2

/-- On the flat part and on the top of the bump the height function of the third curve has
derivative zero. -/
theorem deriv_triY_of_flat (e : Bool) {c : ℝ} (h : 3 / 5 < c)
    (h' : e = false ∨ c < 39 / 40 ∨ 49 / 50 < c) : deriv (triY e) c = 0 := by
  have key : ∀ a : ℝ, triY e =ᶠ[𝓝 c] (fun _ => a) → deriv (triY e) c = 0 := fun a ha => by
    rw [ha.deriv_eq]
    exact deriv_const c a
  rcases h' with rfl | h' | h'
  · refine key (3 / 5) ?_
    filter_upwards [lt_mem_nhds h] with x hx
    exact triY_false_of_ge hx.le
  · refine key (3 / 5) ?_
    filter_upwards [lt_mem_nhds h, gt_mem_nhds h'] with x hx hx'
    exact triY_of_ge_of_le e hx.le hx'.le
  · cases e
    · refine key (3 / 5) ?_
      filter_upwards [lt_mem_nhds h] with x hx
      exact triY_false_of_ge hx.le
    · refine key (24 / 25) ?_
      filter_upwards [lt_mem_nhds h'] with x hx
      exact triY_true_of_ge hx.le

/-- On the far part the height function of the third curve has derivative `-1`. -/
theorem deriv_triY_of_lt (e : Bool) {c : ℝ} (h : c < 2 / 5) : deriv (triY e) c = -1 := by
  have he : triY e =ᶠ[𝓝 c] fun x => 6 / 5 - x := by
    filter_upwards [gt_mem_nhds h] with x hx
    exact triY_of_le e hx.le
  rw [he.deriv_eq]
  have hd : HasDerivAt (fun x : ℝ => 6 / 5 - x) (-1) c := (hasDerivAt_id' c).const_sub (6 / 5)
  exact hd.deriv

/-- The velocity of the third curve. -/
theorem deriv_triC (e : Bool) (u : ℝ) :
    deriv (triC e) u = !₂[2 * Real.cos u, deriv (triY e) (Real.cos u) * -Real.sin u] := by
  have h1 : HasDerivAt (fun u => 3 / 5 + 2 * Real.sin u) (2 * Real.cos u) u :=
    ((Real.hasDerivAt_sin u).const_mul (2 : ℝ)).const_add (3 / 5)
  have hY : HasDerivAt (triY e) (deriv (triY e) (Real.cos u)) (Real.cos u) :=
    ((contDiff_triY e).differentiable (by simp)).differentiableAt.hasDerivAt
  exact deriv_planeCurve h1 (hY.comp u (Real.hasDerivAt_cos u))

/-- The velocity of the third curve on the flat part and on the top of the bump is horizontal. -/
theorem deriv_triC_of_flat (e : Bool) {u : ℝ} (h : 3 / 5 < Real.cos u)
    (h' : e = false ∨ Real.cos u < 39 / 40 ∨ 49 / 50 < Real.cos u) :
    deriv (triC e) u = !₂[2 * Real.cos u, 0] := by
  rw [deriv_triC, deriv_triY_of_flat e h h', zero_mul]

/-- The velocities of the three curves vanish nowhere. -/
theorem deriv_triCurve_ne_zero (e : Bool) : ∀ i t, deriv (triCurve e i) t ≠ 0 := by
  intro i t
  have hsq := Real.sin_sq_add_cos_sq t
  fin_cases i
  · show deriv triA t ≠ 0
    rw [deriv_triA]
    by_cases h : 3 / 5 * Real.cos t - 4 / 5 * Real.sin t = 0
    · refine mk_ne_zero (Or.inl fun h0 => ?_)
      nlinarith
    · exact mk_ne_zero (Or.inr h)
  · show deriv triB t ≠ 0
    rw [deriv_triB]
    by_cases h : -(3 / 5 * Real.cos t + 4 / 5 * Real.sin t) = 0
    · refine mk_ne_zero (Or.inl fun h0 => ?_)
      nlinarith
    · exact mk_ne_zero (Or.inr h)
  · show deriv (triC e) t ≠ 0
    rw [deriv_triC]
    by_cases h : Real.cos t = 0
    · refine mk_ne_zero (Or.inr ?_)
      rw [h, deriv_triY_of_lt e (by norm_num)]
      intro h0
      have h1 : Real.sin t = 0 := by linarith
      rw [h, h1] at hsq
      norm_num at hsq
    · exact mk_ne_zero (Or.inl (mul_ne_zero two_ne_zero h))

/-! ### Coincidences of the three curves -/

/-- Two points of the first curve coincide exactly if the parameters have the same sine and
cosine. -/
theorem triA_eq_iff {s t : ℝ} :
    triA s = triA t ↔ Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  rw [triA, planeCurve_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩

/-- Two points of the second curve coincide exactly if the parameters have the same sine and
cosine. -/
theorem triB_eq_iff {s t : ℝ} :
    triB s = triB t ↔ Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  rw [triB, planeCurve_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩

/-- Two points of the third curve coincide exactly if the parameters have the same sine and
cosine. -/
theorem triC_eq_iff (e : Bool) {s t : ℝ} :
    triC e s = triC e t ↔ Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  rw [triC, planeCurve_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hs : Real.sin s = Real.sin t := by linarith
    refine ⟨hs, ?_⟩
    have hsq : Real.cos s ^ 2 = Real.cos t ^ 2 := by
      have e1 := Real.sin_sq_add_cos_sq s
      have e2 := Real.sin_sq_add_cos_sq t
      rw [hs] at e1
      linarith
    have hcc : (Real.cos s - Real.cos t) * (Real.cos s + Real.cos t) = 0 := by nlinarith
    rcases mul_eq_zero.1 hcc with h | h
    · linarith
    · -- opposite cosines: the point with positive cosine is lower than the other one
      have ht : Real.cos t = -Real.cos s := by linarith
      rcases lt_trichotomy (Real.cos s) 0 with hc | hc | hc
      · have h3 := triY_lt e (c := Real.cos t) (by linarith)
        have h4 := triY_of_le e (c := Real.cos s) (by linarith)
        linarith
      · linarith
      · have h3 := triY_lt e hc
        have h4 := triY_of_le e (c := Real.cos t) (by linarith)
        linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩

/-- The two circles meet at the point `(3/5, 4/5)`, where both parameters are `0`, and at the
point `(3/5, -4/5)`. -/
theorem triA_eq_triB_iff {s t : ℝ} :
    triA s = triB t ↔
      Real.cos s = 1 ∧ Real.sin s = 0 ∧ Real.cos t = 1 ∧ Real.sin t = 0 ∨
        Real.cos s = -7 / 25 ∧ Real.sin s = -24 / 25 ∧ Real.cos t = -7 / 25 ∧
          Real.sin t = 24 / 25 := by
  rw [triA, triB, planeCurve_eq_iff]
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  constructor
  · rintro ⟨h1, h2⟩
    have hct : Real.cos t = 3 / 5 * (6 / 5 - (3 / 5 * Real.cos s - 4 / 5 * Real.sin s)) +
        4 / 5 * (4 / 5 * Real.cos s + 3 / 5 * Real.sin s) := by linarith
    have hst : Real.sin t = 4 / 5 * (6 / 5 - (3 / 5 * Real.cos s - 4 / 5 * Real.sin s)) -
        3 / 5 * (4 / 5 * Real.cos s + 3 / 5 * Real.sin s) := by linarith
    rw [hct, hst] at ht
    have hx : 3 / 5 * Real.cos s - 4 / 5 * Real.sin s = 3 / 5 := by nlinarith
    have hy : (4 / 5 * Real.cos s + 3 / 5 * Real.sin s - 4 / 5) *
        (4 / 5 * Real.cos s + 3 / 5 * Real.sin s + 4 / 5) = 0 := by nlinarith
    rcases mul_eq_zero.1 hy with hy | hy
    · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · rw [h1, h2, h3, h4]
      exact ⟨by norm_num, by norm_num⟩
    · rw [h1, h2, h3, h4]
      exact ⟨by norm_num, by norm_num⟩

/-- The coordinates of a point of the unit circle lie between `-1` and `1`. -/
theorem abs_le_one_of_sq_add_sq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : -1 ≤ a ∧ a ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a - 1), sq_nonneg (a + 1)]

/-- A point of the third curve on the unit circle lies on its flat part. -/
theorem triC_flat_of_unit (e : Bool) {σ c : ℝ} (h : σ ^ 2 + c ^ 2 = 1)
    (hXY : (3 / 5 + 2 * σ) ^ 2 + triY e c ^ 2 = 1) : 3 / 5 ≤ c := by
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt c (-3 / 5) with hneg | hpos
  · have hY := triY_of_le e (c := c) (by linarith)
    have hY1 := (abs_le_one_of_sq_add_sq (by rw [add_comm]; exact hXY)).2
    linarith
  · obtain ⟨hX1, hX2⟩ := abs_le_one_of_sq_add_sq hXY
    have hc2 : c ^ 2 < 9 / 25 := by
      nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < c + 3 / 5)]
    have hσ2 : σ ^ 2 ≤ 16 / 25 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ σ + 4 / 5) (by linarith : 0 ≤ 4 / 5 - σ)]
    linarith

/-- A point of the third curve with the bump, on the unit circle and to the right of the axis
`x = 0`, lies on the top of the bump. -/
theorem triC_top_of_unit {σ c X Y : ℝ} (h : σ ^ 2 + c ^ 2 = 1) (hc : 0 < c)
    (hX : X = 3 / 5 + 2 * σ) (hX0 : 0 ≤ X) (hY1 : 3 / 5 ≤ Y) (hY2 : Y ≤ 24 / 25)
    (hXY : X ^ 2 + Y ^ 2 = 1) : 49 / 50 ≤ c := by
  have hYa : Y ^ 2 ≤ 576 / 625 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hY2) (by linarith : 0 ≤ 24 / 25 + Y)]
  have hYb : 9 / 25 ≤ Y ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hY1) (by linarith : 0 ≤ Y + 3 / 5)]
  have hXlo : 7 / 25 ≤ X := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_nonneg hX0 (sub_nonneg.2 hlt.le)]
  have hXhi : X ≤ 4 / 5 := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < X + 4 / 5)]
  have hσ2 : σ ^ 2 ≤ 16 / 625 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ σ + 4 / 25) (by linarith : 0 ≤ 4 / 25 - σ)]
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_pos hc (sub_pos.2 hlt)]

/-- A point of the third curve with the bump, on the unit circle and to the left of the axis
`x = 0`, lies off the bump. -/
theorem triC_off_of_unit {σ c X Y : ℝ} (h : σ ^ 2 + c ^ 2 = 1) (hc : 0 < c)
    (hX : X = 3 / 5 + 2 * σ) (hX0 : X < 0) (hY2 : Y ≤ 24 / 25) (hY1 : 3 / 5 ≤ Y)
    (hXY : X ^ 2 + Y ^ 2 = 1) : c ≤ 39 / 40 := by
  have hYa : Y ^ 2 ≤ 576 / 625 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hY2) (by linarith : 0 ≤ 24 / 25 + Y)]
  have hXhi : X ≤ -7 / 25 := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_pos (neg_pos.2 hX0) (by linarith : 0 < X + 7 / 25)]
  have hσ2 : 121 / 625 ≤ σ ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ -11 / 25 - σ) (by linarith : 0 ≤ 11 / 25 - σ)]
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < c + 39 / 40)]

/-- The first circle meets the third curve at the point `(4/5, 3/5)` if there is no bump, at the
point `(7/25, 24/25)` if there is one, and in both cases at the point `(-4/5, 3/5)`. -/
theorem triA_eq_triC_iff (e : Bool) {s u : ℝ} :
    triA s = triC e u ↔
      e = false ∧ Real.cos s = 24 / 25 ∧ Real.sin s = -7 / 25 ∧ Real.sin u = 1 / 10 ∧
          0 < Real.cos u ∨
        e = true ∧ Real.cos s = 117 / 125 ∧ Real.sin s = 44 / 125 ∧ Real.sin u = -4 / 25 ∧
          0 < Real.cos u ∨
        Real.cos s = 0 ∧ Real.sin s = 1 ∧ Real.sin u = -7 / 10 ∧ 0 < Real.cos u := by
  rw [triA, triC, planeCurve_eq_iff]
  have hs := Real.sin_sq_add_cos_sq s
  have hu := Real.sin_sq_add_cos_sq u
  constructor
  · rintro ⟨h1, h2⟩
    have hcs : Real.cos s = 3 / 5 * (3 / 5 + 2 * Real.sin u) + 4 / 5 * triY e (Real.cos u) := by
      linarith
    have hss : Real.sin s = -(4 / 5) * (3 / 5 + 2 * Real.sin u) + 3 / 5 * triY e (Real.cos u) := by
      linarith
    have hXY : (3 / 5 + 2 * Real.sin u) ^ 2 + triY e (Real.cos u) ^ 2 = 1 := by
      rw [hcs, hss] at hs
      linear_combination hs
    have hcu : 3 / 5 ≤ Real.cos u := triC_flat_of_unit e hu hXY
    obtain ⟨hY1, hY2⟩ := triY_mem_of_ge e hcu
    have hcu0 : 0 < Real.cos u := by linarith
    clear h1 h2 hs
    cases e
    · have hY := triY_false_of_ge hcu
      rw [hY] at hXY hcs hss
      have hX : (3 / 5 + 2 * Real.sin u - 4 / 5) * (3 / 5 + 2 * Real.sin u + 4 / 5) = 0 := by
        linear_combination hXY
      rcases mul_eq_zero.1 hX with hX | hX
      · exact Or.inl ⟨rfl, by linarith, by linarith, by linarith, hcu0⟩
      · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, hcu0⟩)
    · rcases le_or_gt 0 (3 / 5 + 2 * Real.sin u) with hX0 | hX0
      · have hcu' := triC_top_of_unit hu hcu0 rfl hX0 hY1 hY2 hXY
        have hY := triY_true_of_ge hcu'
        rw [hY] at hXY hcs hss
        have hX : (3 / 5 + 2 * Real.sin u - 7 / 25) * (3 / 5 + 2 * Real.sin u + 7 / 25) = 0 := by
          linear_combination hXY
        rcases mul_eq_zero.1 hX with hX | hX
        · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith, by linarith, hcu0⟩)
        · linarith
      · have hcu' := triC_off_of_unit hu hcu0 rfl hX0 hY2 hY1 hXY
        have hY := triY_of_ge_of_le true hcu hcu'
        rw [hY] at hXY hcs hss
        have hX : (3 / 5 + 2 * Real.sin u - 4 / 5) * (3 / 5 + 2 * Real.sin u + 4 / 5) = 0 := by
          linear_combination hXY
        rcases mul_eq_zero.1 hX with hX | hX
        · linarith
        · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, hcu0⟩)
  · rintro (⟨rfl, h1, h2, h3, h4⟩ | ⟨rfl, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · have hcu : 3 / 5 ≤ Real.cos u := by
        rw [h3] at hu
        clear hs h1 h2 h3
        nlinarith
      rw [triY_false_of_ge hcu, h1, h2, h3]
      exact ⟨by norm_num, by norm_num⟩
    · have hcu : 49 / 50 ≤ Real.cos u := by
        rw [h3] at hu
        clear hs h1 h2 h3
        nlinarith
      rw [triY_true_of_ge hcu, h1, h2, h3]
      exact ⟨by norm_num, by norm_num⟩
    · have hcu : 3 / 5 ≤ Real.cos u := by
        rw [h3] at hu
        clear hs h1 h2 h3
        nlinarith
      have hcu' : Real.cos u ≤ 39 / 40 := by
        rw [h3] at hu
        clear hs h1 h2 h3
        nlinarith
      rw [triY_of_ge_of_le e hcu hcu', h1, h2, h3]
      exact ⟨by norm_num, by norm_num⟩

/-- The reflection in the line `x = 3/5` exchanges the two circles and preserves the third
curve. -/
theorem triB_eq_triC_iff_neg (e : Bool) {t u : ℝ} :
    triB t = triC e u ↔ triA (-t) = triC e (-u) := by
  rw [triA, triB, triC, planeCurve_eq_iff, planeCurve_eq_iff]
  simp only [Real.cos_neg, Real.sin_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The second circle meets the third curve at the point `(2/5, 3/5)` if there is no bump, at the
point `(23/25, 24/25)` if there is one, and in both cases at the point `(2, 3/5)`. -/
theorem triB_eq_triC_iff (e : Bool) {t u : ℝ} :
    triB t = triC e u ↔
      e = false ∧ Real.cos t = 24 / 25 ∧ Real.sin t = 7 / 25 ∧ Real.sin u = -1 / 10 ∧
          0 < Real.cos u ∨
        e = true ∧ Real.cos t = 117 / 125 ∧ Real.sin t = -44 / 125 ∧ Real.sin u = 4 / 25 ∧
          0 < Real.cos u ∨
        Real.cos t = 0 ∧ Real.sin t = -1 ∧ Real.sin u = 7 / 10 ∧ 0 < Real.cos u := by
  rw [triB_eq_triC_iff_neg, triA_eq_triC_iff]
  simp only [Real.cos_neg, Real.sin_neg]
  constructor
  · rintro (⟨he, h1, h2, h3, h4⟩ | ⟨he, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl ⟨he, h1, by linarith, by linarith, h4⟩
    · exact Or.inr (Or.inl ⟨he, h1, by linarith, by linarith, h4⟩)
    · exact Or.inr (Or.inr ⟨h1, by linarith, by linarith, h4⟩)
  · rintro (⟨he, h1, h2, h3, h4⟩ | ⟨he, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl ⟨he, h1, by linarith, by linarith, h4⟩
    · exact Or.inr (Or.inl ⟨he, h1, by linarith, by linarith, h4⟩)
    · exact Or.inr (Or.inr ⟨h1, by linarith, by linarith, h4⟩)

/-! ### Crossings of the three curves -/

/-- Two points of the same curve coincide only if they are the same point of the circle. -/
theorem triCurve_eq_self_iff (e : Bool) (i : Fin 3) (s t : ℝ) :
    triCurve e i s = triCurve e i t ↔ Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  fin_cases i
  · exact triA_eq_iff
  · exact triB_eq_iff
  · exact triC_eq_iff e

/-- Two different parameter points with the same image lie on different curves. -/
theorem triCurve_ne_of_crossing {e : Bool} {i j : Fin 3} {s t : ℝ}
    (h : triCurve e i s = triCurve e j t) (hne : ¬ SameParam i j s t) : i ≠ j := by
  rintro rfl
  exact hne (sameParam_iff_sin_cos.2 ⟨rfl, (triCurve_eq_self_iff e i s t).1 h⟩)

/-- No point lies on all three curves. -/
theorem triCurve_no_common (e : Bool) (s t u : ℝ) (h1 : triA s = triB t)
    (h2 : triB t = triC e u) : False := by
  have h3 := (triA_eq_triC_iff e).1 (h1.trans h2)
  rcases triA_eq_triB_iff.1 h1 with ⟨a, -⟩ | ⟨a, -⟩ <;>
    rcases h3 with ⟨-, b, -⟩ | ⟨-, b, -⟩ | ⟨b, -⟩ <;> rw [a] at b <;> norm_num at b

/-- The three curves have no triple point. -/
theorem triCurve_no_triple (e : Bool) (i j k : Fin 3) (s t u : ℝ)
    (h1 : triCurve e i s = triCurve e j t) (h2 : triCurve e j t = triCurve e k u) :
    SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  by_contra hcon
  rw [not_or, not_or] at hcon
  have hij := triCurve_ne_of_crossing h1 hcon.1
  have hjk := triCurve_ne_of_crossing h2 hcon.2.1
  have hik := triCurve_ne_of_crossing (h1.trans h2) hcon.2.2
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact hij rfl | exact hjk rfl | exact hik rfl | skip
  · exact triCurve_no_common e s t u h1 h2
  · exact triCurve_no_common e s u t (h1.trans h2) h2.symm
  · exact triCurve_no_common e t s u h1.symm (h1.trans h2)
  · exact triCurve_no_common e u s t (h1.trans h2).symm h1
  · exact triCurve_no_common e t u s h2 (h1.trans h2).symm
  · exact triCurve_no_common e u t s h2.symm h1.symm

/-- At the parameters of its crossings with the two circles the third curve is horizontal. -/
theorem deriv_triC_of_sin (e : Bool) {u : ℝ} (hc : 0 < Real.cos u)
    (h : e = false ∧ Real.sin u ^ 2 = 1 / 100 ∨ e = true ∧ Real.sin u ^ 2 = 16 / 625 ∨
      Real.sin u ^ 2 = 49 / 100) :
    deriv (triC e) u = !₂[2 * Real.cos u, 0] := by
  have hu := Real.sin_sq_add_cos_sq u
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · exact deriv_triC_of_flat false (by nlinarith) (Or.inl rfl)
  · exact deriv_triC_of_flat true (by nlinarith) (Or.inr (Or.inr (by nlinarith)))
  · exact deriv_triC_of_flat e (by nlinarith) (Or.inr (Or.inl (by nlinarith)))

/-- The two circles cross transversally. -/
theorem planeDet_deriv_triA_triB_ne_zero {s t : ℝ} (h : triA s = triB t) :
    planeDet (deriv triA s) (deriv triB t) ≠ 0 := by
  rcases triA_eq_triB_iff.1 h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
    rw [deriv_triA, deriv_triB, planeDet_mk, a, b, c, d] <;> norm_num

/-- The determinant of the velocities of the first circle and of the third curve at a crossing. -/
theorem planeDet_deriv_triA_triC {e : Bool} {s u : ℝ} (h : triA s = triC e u) :
    planeDet (deriv triA s) (deriv (triC e) u) =
      -(2 * Real.cos u * (3 / 5 * Real.cos s - 4 / 5 * Real.sin s)) := by
  have hd : deriv (triC e) u = !₂[2 * Real.cos u, 0] := by
    rcases (triA_eq_triC_iff e).1 h with ⟨he, -, -, h3, h4⟩ | ⟨he, -, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
    · exact deriv_triC_of_sin e h4 (Or.inl ⟨he, by rw [h3]; norm_num⟩)
    · exact deriv_triC_of_sin e h4 (Or.inr (Or.inl ⟨he, by rw [h3]; norm_num⟩))
    · exact deriv_triC_of_sin e h4 (Or.inr (Or.inr (by rw [h3]; norm_num)))
  rw [deriv_triA, hd, planeDet_mk]
  ring

/-- The determinant of the velocities of the second circle and of the third curve at a
crossing. -/
theorem planeDet_deriv_triB_triC {e : Bool} {t u : ℝ} (h : triB t = triC e u) :
    planeDet (deriv triB t) (deriv (triC e) u) =
      2 * Real.cos u * (3 / 5 * Real.cos t + 4 / 5 * Real.sin t) := by
  have hd : deriv (triC e) u = !₂[2 * Real.cos u, 0] := by
    rcases (triB_eq_triC_iff e).1 h with ⟨he, -, -, h3, h4⟩ | ⟨he, -, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
    · exact deriv_triC_of_sin e h4 (Or.inl ⟨he, by rw [h3]; norm_num⟩)
    · exact deriv_triC_of_sin e h4 (Or.inr (Or.inl ⟨he, by rw [h3]; norm_num⟩))
    · exact deriv_triC_of_sin e h4 (Or.inr (Or.inr (by rw [h3]; norm_num)))
  rw [deriv_triB, hd, planeDet_mk]
  ring

/-- The first circle and the third curve cross transversally. -/
theorem planeDet_deriv_triA_triC_ne_zero {e : Bool} {s u : ℝ} (h : triA s = triC e u) :
    planeDet (deriv triA s) (deriv (triC e) u) ≠ 0 := by
  rw [planeDet_deriv_triA_triC h]
  rcases (triA_eq_triC_iff e).1 h with ⟨-, a, b, -, c⟩ | ⟨-, a, b, -, c⟩ | ⟨a, b, -, c⟩ <;>
    rw [a, b] <;> norm_num <;> exact c.ne'

/-- The second circle and the third curve cross transversally. -/
theorem planeDet_deriv_triB_triC_ne_zero {e : Bool} {t u : ℝ} (h : triB t = triC e u) :
    planeDet (deriv triB t) (deriv (triC e) u) ≠ 0 := by
  rw [planeDet_deriv_triB_triC h]
  rcases (triB_eq_triC_iff e).1 h with ⟨-, a, b, -, c⟩ | ⟨-, a, b, -, c⟩ | ⟨a, b, -, c⟩ <;>
    rw [a, b] <;> norm_num <;> exact c.ne'

/-- The crossings of the three curves are transversal. -/
theorem triCurve_transversal (e : Bool) (i j : Fin 3) (s t : ℝ)
    (h : triCurve e i s = triCurve e j t) (hne : ¬ SameParam i j s t) :
    planeDet (deriv (triCurve e i) s) (deriv (triCurve e j) t) ≠ 0 := by
  have hij := triCurve_ne_of_crossing h hne
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  · exact planeDet_deriv_triA_triB_ne_zero h
  · exact planeDet_deriv_triA_triC_ne_zero h
  · show planeDet (deriv triB s) (deriv triA t) ≠ 0
    rw [planeDet_swap]
    exact neg_ne_zero.2 (planeDet_deriv_triA_triB_ne_zero h.symm)
  · exact planeDet_deriv_triB_triC_ne_zero h
  · show planeDet (deriv (triC e) s) (deriv triA t) ≠ 0
    rw [planeDet_swap]
    exact neg_ne_zero.2 (planeDet_deriv_triA_triC_ne_zero h.symm)
  · show planeDet (deriv (triC e) s) (deriv triB t) ≠ 0
    rw [planeDet_swap]
    exact neg_ne_zero.2 (planeDet_deriv_triB_triC_ne_zero h.symm)

/-! ### The diagrams -/

/-- The heights that decide the overcrossings: each curve lies at a constant height, and the
curves are stacked in the order given by a permutation `σ` of their indices. -/
def triHeight (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (_ : ℝ) : ℝ := ((σ i : ℕ) : ℝ)

/-- Different curves lie at different heights. -/
theorem triHeight_ne (e : Bool) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) (s t : ℝ)
    (h : triCurve e i s = triCurve e j t) (hne : ¬ SameParam i j s t) :
    triHeight σ i s ≠ triHeight σ j t := fun h' =>
  triCurve_ne_of_crossing h hne (σ.injective (Fin.ext (Nat.cast_injective h')))

/-- The three-component diagram made of the unit circle with centre the origin (index `0`), the
unit circle with centre `(6/5, 0)` (index `1`), and a closed curve whose flat lower part crosses
both circles (index `2`): below their common point `(3/5, 4/5)` if `e` is false, above it if `e`
is true.  The curves are stacked: at a crossing of the curves `i` and `j` the curve `i` passes over
exactly if `σ j < σ i`. -/
def triDiagram (e : Bool) (σ : Equiv.Perm (Fin 3)) : PlaneDiagram 3 :=
  ofHeight (triCurve e) (triHeight σ) (contDiff_triCurve e) (periodic_triCurve e)
    (deriv_triCurve_ne_zero e) (triCurve_transversal e) (triCurve_no_triple e)
    (fun _ _ => rfl) (triHeight_ne e σ)

section

variable (e : Bool) (σ : Equiv.Perm (Fin 3))

/-- The first curve of the diagram. -/
theorem triDiagram_zero_apply (s : ℝ) : triDiagram e σ 0 s = triA s := rfl

/-- The second curve of the diagram. -/
theorem triDiagram_one_apply (t : ℝ) : triDiagram e σ 1 t = triB t := rfl

/-- The third curve of the diagram. -/
theorem triDiagram_two_apply (u : ℝ) : triDiagram e σ 2 u = triC e u := rfl

/-- Each curve of the diagram is injective on every arc shorter than the whole circle. -/
theorem triDiagram_injOn (i : Fin 3) {a b s t : ℝ} (hab : b - a < 2 * Real.pi)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (h : triDiagram e σ i s = triDiagram e σ i t) : s = t := by
  obtain ⟨h1, h2⟩ := (triCurve_eq_self_iff e i s t).1 h
  exact eq_of_sin_eq_of_cos_eq_of_mem hab hs ht h1 h2

/-- At a crossing of two different curves of the diagram, the curve `i` passes over exactly if
it is higher in the stacking order. -/
theorem triDiagram_isOver_iff_of_eq {i j : Fin 3} {s t : ℝ}
    (h : triDiagram e σ i s = triDiagram e σ j t) (hij : i ≠ j) :
    (triDiagram e σ).IsOver i s ↔ σ j < σ i := by
  have hne : ¬ SameParam i j s t := fun h' => hij h'.1
  have key := ofHeight_isOver_iff_lt (triCurve e) (triHeight σ) (contDiff_triCurve e)
    (periodic_triCurve e) (deriv_triCurve_ne_zero e) (triCurve_transversal e)
    (triCurve_no_triple e) (fun _ _ => rfl) (triHeight_ne e σ) h hne
  rw [triDiagram, key, triHeight, triHeight, Nat.cast_lt, Fin.lt_def]

/-- The overcrossings of the diagram: the curve `i` passes over at a parameter where it meets a
curve that is lower in the stacking order. -/
theorem triDiagram_isOver_iff (i : Fin 3) (s : ℝ) :
    (triDiagram e σ).IsOver i s ↔
      ∃ j t, triDiagram e σ i s = triDiagram e σ j t ∧ i ≠ j ∧ σ j < σ i := by
  constructor
  · rintro ⟨j, t, h, hne, hlt⟩
    have hij := triCurve_ne_of_crossing h hne
    exact ⟨j, t, h, hij, (triDiagram_isOver_iff_of_eq e σ h hij).1 ⟨j, t, h, hne, hlt⟩⟩
  · rintro ⟨j, t, h, hij, hlt⟩
    exact (triDiagram_isOver_iff_of_eq e σ h hij).2 hlt

end

/-! ### The arcs and the disc of the move -/

/-- The centre of the disc of the third move: the common point `(3/5, 4/5)` of the two circles.
The radius of the disc is `√(2/5)`. -/
def triCentre : EuclideanSpace ℝ (Fin 2) := !₂[3 / 5, 4 / 5]

/-- The square of the radius of the disc. -/
theorem sq_sqrt_two_fifths : Real.sqrt (2 / 5) ^ 2 = 2 / 5 :=
  Real.sq_sqrt (by norm_num)

/-- A parameter has cosine at least `4/5` exactly if its cosine is nonnegative and its sine is at
most `3/5` in absolute value. -/
theorem four_fifths_le_cos_iff {x : ℝ} :
    4 / 5 ≤ Real.cos x ↔ 0 ≤ Real.cos x ∧ |Real.sin x| ≤ 3 / 5 := by
  have h := Real.sin_sq_add_cos_sq x
  constructor
  · intro hc
    refine ⟨by linarith, abs_le_of_sq_le_sq ?_ (by norm_num)⟩
    nlinarith
  · rintro ⟨hc, hs⟩
    have hs2 : Real.sin x ^ 2 ≤ (3 / 5) ^ 2 := by
      rw [← sq_abs (Real.sin x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    exact le_of_sq_le_sq (by nlinarith) hc

/-- A parameter has cosine more than `4/5` exactly if its cosine is positive and its sine is less
than `3/5` in absolute value. -/
theorem four_fifths_lt_cos_iff {x : ℝ} :
    4 / 5 < Real.cos x ↔ 0 < Real.cos x ∧ |Real.sin x| < 3 / 5 := by
  have h := Real.sin_sq_add_cos_sq x
  constructor
  · intro hc
    refine ⟨by linarith, abs_lt_of_sq_lt_sq ?_ (by norm_num)⟩
    nlinarith
  · rintro ⟨hc, hs⟩
    have hs2 : Real.sin x ^ 2 < (3 / 5) ^ 2 := by
      rw [← sq_abs (Real.sin x)]
      exact pow_lt_pow_left₀ hs (abs_nonneg _) two_ne_zero
    exact lt_of_pow_lt_pow_left₀ 2 hc.le (by nlinarith)

section

variable (e : Bool) (σ : Equiv.Perm (Fin 3))

/-- The first circle meets the closed disc exactly in the closed arc
`[-arcsin (3/5), arcsin (3/5)]`. -/
theorem triDiagram_zero_mem_closedBall_iff (s : ℝ) :
    triDiagram e σ 0 s ∈ Metric.closedBall triCentre (Real.sqrt (2 / 5)) ↔
      ∃ k : ℤ, s + k * (2 * Real.pi) ∈
        Set.Icc (-Real.arcsin (3 / 5)) (Real.arcsin (3 / 5)) := by
  rw [exists_int_add_mem_Icc_arcsin_iff (by norm_num) (by norm_num), ← four_fifths_le_cos_iff,
    triDiagram_zero_apply, triA_apply, triCentre, mk_mem_closedBall_iff (Real.sqrt_nonneg _),
    sq_sqrt_two_fifths]
  have h := Real.sin_sq_add_cos_sq s
  constructor <;> intro h' <;> nlinarith

/-- The first circle meets the open disc exactly in the open arc
`(-arcsin (3/5), arcsin (3/5))`. -/
theorem triDiagram_zero_mem_ball_iff (s : ℝ) :
    triDiagram e σ 0 s ∈ Metric.ball triCentre (Real.sqrt (2 / 5)) ↔
      ∃ k : ℤ, s + k * (2 * Real.pi) ∈
        Set.Ioo (-Real.arcsin (3 / 5)) (Real.arcsin (3 / 5)) := by
  rw [exists_int_add_mem_Ioo_arcsin_iff (by norm_num) (by norm_num), ← four_fifths_lt_cos_iff,
    triDiagram_zero_apply, triA_apply, triCentre, mk_mem_ball_iff (Real.sqrt_nonneg _),
    sq_sqrt_two_fifths]
  have h := Real.sin_sq_add_cos_sq s
  constructor <;> intro h' <;> nlinarith

/-- The second circle meets the closed disc exactly in the closed arc
`[-arcsin (3/5), arcsin (3/5)]`. -/
theorem triDiagram_one_mem_closedBall_iff (t : ℝ) :
    triDiagram e σ 1 t ∈ Metric.closedBall triCentre (Real.sqrt (2 / 5)) ↔
      ∃ k : ℤ, t + k * (2 * Real.pi) ∈
        Set.Icc (-Real.arcsin (3 / 5)) (Real.arcsin (3 / 5)) := by
  rw [exists_int_add_mem_Icc_arcsin_iff (by norm_num) (by norm_num), ← four_fifths_le_cos_iff,
    triDiagram_one_apply, triB_apply, triCentre, mk_mem_closedBall_iff (Real.sqrt_nonneg _),
    sq_sqrt_two_fifths]
  have h := Real.sin_sq_add_cos_sq t
  constructor <;> intro h' <;> nlinarith

/-- The second circle meets the open disc exactly in the open arc
`(-arcsin (3/5), arcsin (3/5))`. -/
theorem triDiagram_one_mem_ball_iff (t : ℝ) :
    triDiagram e σ 1 t ∈ Metric.ball triCentre (Real.sqrt (2 / 5)) ↔
      ∃ k : ℤ, t + k * (2 * Real.pi) ∈
        Set.Ioo (-Real.arcsin (3 / 5)) (Real.arcsin (3 / 5)) := by
  rw [exists_int_add_mem_Ioo_arcsin_iff (by norm_num) (by norm_num), ← four_fifths_lt_cos_iff,
    triDiagram_one_apply, triB_apply, triCentre, mk_mem_ball_iff (Real.sqrt_nonneg _),
    sq_sqrt_two_fifths]
  have h := Real.sin_sq_add_cos_sq t
  constructor <;> intro h' <;> nlinarith

end

/-- Off the bump the two versions of the height function of the third curve agree. -/
theorem triY_true_eq_false {c : ℝ} (h : c ≤ 39 / 40) : triY true c = triY false c := by
  have h1 : Real.smoothTransition (200 * c - 195) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [triY, h1, cond_true, cond_false, mul_zero]

/-- The squared distance from the third curve to the centre of the disc, in terms of the sine
`S` and the cosine `c` of the parameter: the point lies in the closed (open) disc exactly if
`c` is nonnegative (positive) and `S` is at most (less than) `3/10` in absolute value. -/
theorem triC_disc_real (e : Bool) {S c : ℝ} (h : S ^ 2 + c ^ 2 = 1) :
    ((3 / 5 + 2 * S - 3 / 5) ^ 2 + (triY e c - 4 / 5) ^ 2 ≤ 2 / 5 ↔ 0 ≤ c ∧ |S| ≤ 3 / 10) ∧
      ((3 / 5 + 2 * S - 3 / 5) ^ 2 + (triY e c - 4 / 5) ^ 2 < 2 / 5 ↔ 0 < c ∧ |S| < 3 / 10) := by
  have e1 : |S| ≤ 3 / 10 ↔ S ^ 2 ≤ 9 / 100 := by
    constructor
    · intro h'
      obtain ⟨h1, h2⟩ := abs_le.1 h'
      nlinarith
    · intro h'
      exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have e2 : |S| < 3 / 10 ↔ S ^ 2 < 9 / 100 := by
    constructor
    · intro h'
      obtain ⟨h1, h2⟩ := abs_lt.1 h'
      nlinarith
    · intro h'
      exact abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
  have hX : (3 / 5 + 2 * S - 3 / 5) ^ 2 = 4 * S ^ 2 := by ring
  rw [e1, e2, hX]
  rcases lt_or_ge c (3 / 5) with hc | hc
  · -- the far part of the curve lies outside the disc
    have hout : 2 / 5 < 4 * S ^ 2 + (triY e c - 4 / 5) ^ 2 := by
      rcases le_or_gt c (-3 / 5) with hneg | hpos
      · have hY := triY_of_le e (c := c) (by linarith)
        nlinarith [sq_nonneg S]
      · have hc2 : c ^ 2 < 9 / 25 := by
          nlinarith [mul_pos (sub_pos.2 hc) (by linarith : 0 < c + 3 / 5)]
        nlinarith [sq_nonneg (triY e c - 4 / 5)]
    have hno : ¬ (0 ≤ c ∧ S ^ 2 ≤ 9 / 100) := by
      rintro ⟨h0, h1⟩
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hc.le)]
    have hno' : ¬ (0 < c ∧ S ^ 2 < 9 / 100) := fun h' => hno ⟨h'.1.le, h'.2.le⟩
    exact ⟨iff_of_false (by linarith) hno, iff_of_false (by linarith) hno'⟩
  · have hc0 : 0 < c := by linarith
    by_cases hb : e = false ∨ c ≤ 39 / 40
    · have hY : triY e c = 3 / 5 := by
        rcases hb with rfl | hb
        · exact triY_false_of_ge hc
        · exact triY_of_ge_of_le e hc hb
      rw [hY]
      constructor
      · constructor
        · intro h'
          exact ⟨hc0.le, by linarith⟩
        · rintro ⟨-, h'⟩
          linarith
      · constructor
        · intro h'
          exact ⟨hc0, by linarith⟩
        · rintro ⟨-, h'⟩
          linarith
    · rw [not_or, not_le] at hb
      obtain ⟨hY1, hY2⟩ := triY_mem_of_ge e hc
      have hS : S ^ 2 < 79 / 1600 := by
        nlinarith [mul_pos (sub_pos.2 hb.2) (by linarith : 0 < c + 39 / 40)]
      have hY : (triY e c - 4 / 5) ^ 2 ≤ 1 / 25 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ triY e c - 3 / 5)
          (by linarith : 0 ≤ 1 - triY e c)]
      exact ⟨iff_of_true (by linarith) ⟨hc0.le, by linarith⟩,
        iff_of_true (by linarith) ⟨hc0, by linarith⟩⟩

section

variable (e : Bool) (σ : Equiv.Perm (Fin 3))

/-- The third curve meets the closed disc exactly in the closed arc
`[-arcsin (3/10), arcsin (3/10)]`. -/
theorem triDiagram_two_mem_closedBall_iff (u : ℝ) :
    triDiagram e σ 2 u ∈ Metric.closedBall triCentre (Real.sqrt (2 / 5)) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈
        Set.Icc (-Real.arcsin (3 / 10)) (Real.arcsin (3 / 10)) := by
  rw [exists_int_add_mem_Icc_arcsin_iff (by norm_num) (by norm_num), triDiagram_two_apply,
    triC_apply, triCentre, mk_mem_closedBall_iff (Real.sqrt_nonneg _), sq_sqrt_two_fifths]
  exact (triC_disc_real e (Real.sin_sq_add_cos_sq u)).1

/-- The third curve meets the open disc exactly in the open arc
`(-arcsin (3/10), arcsin (3/10))`. -/
theorem triDiagram_two_mem_ball_iff (u : ℝ) :
    triDiagram e σ 2 u ∈ Metric.ball triCentre (Real.sqrt (2 / 5)) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈
        Set.Ioo (-Real.arcsin (3 / 10)) (Real.arcsin (3 / 10)) := by
  rw [exists_int_add_mem_Ioo_arcsin_iff (by norm_num) (by norm_num), triDiagram_two_apply,
    triC_apply, triCentre, mk_mem_ball_iff (Real.sqrt_nonneg _), sq_sqrt_two_fifths]
  exact (triC_disc_real e (Real.sin_sq_add_cos_sq u)).2

/-- Whether a point of the circles is mapped into the open disc does not depend on the bump. -/
theorem triDiagram_mem_ball_iff (i : Fin 3) (v : ℝ) :
    triDiagram true σ i v ∈ Metric.ball triCentre (Real.sqrt (2 / 5)) ↔
      triDiagram false σ i v ∈ Metric.ball triCentre (Real.sqrt (2 / 5)) := by
  fin_cases i
  · exact Iff.rfl
  · exact Iff.rfl
  · exact (triDiagram_two_mem_ball_iff true σ v).trans (triDiagram_two_mem_ball_iff false σ v).symm

/-- At the points of the circles which are not mapped into the open disc, the diagrams with and
without the bump have the same curves. -/
theorem triDiagram_eq_of_not_mem_ball {i : Fin 3} {v : ℝ}
    (h : triDiagram false σ i v ∉ Metric.ball triCentre (Real.sqrt (2 / 5))) :
    triDiagram true σ i v = triDiagram false σ i v := by
  fin_cases i
  · rfl
  · rfl
  · have h' : ¬ (0 < Real.cos v ∧ |Real.sin v| < 3 / 10) := by
      rw [← exists_int_add_mem_Ioo_arcsin_iff (by norm_num) (by norm_num)]
      exact fun hk => h ((triDiagram_two_mem_ball_iff false σ v).2 hk)
    have hc : Real.cos v ≤ 39 / 40 := by
      by_contra hlt
      rw [not_le] at hlt
      have hv := Real.sin_sq_add_cos_sq v
      refine h' ⟨by linarith, abs_lt_of_sq_lt_sq ?_ (by norm_num)⟩
      nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < Real.cos v + 39 / 40)]
    show triC true v = triC false v
    rw [triC_apply, triC_apply, triY_true_eq_false hc]

/-- At the points of the circles which are not mapped into the open disc, the diagrams with and
without the bump have the same overcrossings. -/
theorem triDiagram_isOver_iff_of_not_mem_ball {i : Fin 3} {v : ℝ}
    (h : triDiagram false σ i v ∉ Metric.ball triCentre (Real.sqrt (2 / 5))) :
    (triDiagram true σ).IsOver i v ↔ (triDiagram false σ).IsOver i v := by
  have hv := triDiagram_eq_of_not_mem_ball σ h
  rw [triDiagram_isOver_iff, triDiagram_isOver_iff]
  constructor
  · rintro ⟨j, t, h1, hij, hlt⟩
    have h2 : triDiagram false σ j t ∉ Metric.ball triCentre (Real.sqrt (2 / 5)) := by
      rw [← triDiagram_mem_ball_iff, ← h1, hv]
      exact h
    exact ⟨j, t, by rw [← hv, h1, triDiagram_eq_of_not_mem_ball σ h2], hij, hlt⟩
  · rintro ⟨j, t, h1, hij, hlt⟩
    have h2 : triDiagram false σ j t ∉ Metric.ball triCentre (Real.sqrt (2 / 5)) := by
      rw [← h1]
      exact h
    exact ⟨j, t, by rw [hv, h1, triDiagram_eq_of_not_mem_ball σ h2], hij, hlt⟩

end

/-! ### The crossings in the disc -/

/-- The cosine of the arcsine of `v` is `w`, if `w` is nonnegative and `v² + w² = 1`. -/
theorem cos_arcsin_eq {v w : ℝ} (hw : 0 ≤ w) (h : v ^ 2 + w ^ 2 = 1) :
    Real.cos (Real.arcsin v) = w := by
  rw [Real.cos_arcsin, show 1 - v ^ 2 = w ^ 2 by linarith, Real.sqrt_sq hw]

/-- A parameter of the arc `[-arcsin σ, arcsin σ]` has nonnegative cosine and sine at most `σ` in
absolute value. -/
theorem cos_nonneg_of_mem_Icc_arcsin {σ s : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (hs : s ∈ Set.Icc (-Real.arcsin σ) (Real.arcsin σ)) :
    0 ≤ Real.cos s ∧ |Real.sin s| ≤ σ :=
  (exists_int_add_mem_Icc_arcsin_iff h0 h1).1 ⟨0, by simpa using hs⟩

/-- The four arcsines that are parameters of crossings are positive. -/
theorem tri_params_pos :
    0 < Real.arcsin (7 / 25) ∧ 0 < Real.arcsin (44 / 125) ∧ 0 < Real.arcsin (1 / 10) ∧
      0 < Real.arcsin (4 / 25) :=
  ⟨Real.arcsin_pos.2 (by norm_num), Real.arcsin_pos.2 (by norm_num),
    Real.arcsin_pos.2 (by norm_num), Real.arcsin_pos.2 (by norm_num)⟩

section

variable (e : Bool) (σ : Equiv.Perm (Fin 3))

/-- In the disc the two circles meet exactly at the parameters `0` and `0`. -/
theorem triDiagram_zero_eq_one_iff_of_mem {s t : ℝ}
    (hs : s ∈ Set.Icc (-Real.arcsin (3 / 5)) (Real.arcsin (3 / 5)))
    (ht : t ∈ Set.Icc (-Real.arcsin (3 / 5)) (Real.arcsin (3 / 5))) :
    triDiagram e σ 0 s = triDiagram e σ 1 t ↔ s = 0 ∧ t = 0 := by
  have hs' := (cos_nonneg_of_mem_Icc_arcsin (by norm_num) (by norm_num) hs).1
  constructor
  · intro h
    rcases triA_eq_triB_iff.1 h with ⟨-, h2, -, h4⟩ | ⟨h1, -⟩
    · exact ⟨by rw [eq_arcsin_of_mem_Icc (by norm_num) hs h2, Real.arcsin_zero],
        by rw [eq_arcsin_of_mem_Icc (by norm_num) ht h4, Real.arcsin_zero]⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    exact triA_eq_triB_iff.2 (Or.inl ⟨Real.cos_zero, Real.sin_zero, Real.cos_zero, Real.sin_zero⟩)

/-- In the disc the first circle meets the third curve exactly at the parameters
`(-arcsin (7/25), arcsin (1/10))` if there is no bump, and `(arcsin (44/125), -arcsin (4/25))`
if there is one. -/
theorem triDiagram_zero_eq_two_iff_of_mem {s u : ℝ}
    (hs : s ∈ Set.Icc (-Real.arcsin (3 / 5)) (Real.arcsin (3 / 5)))
    (hu : u ∈ Set.Icc (-Real.arcsin (3 / 10)) (Real.arcsin (3 / 10))) :
    triDiagram e σ 0 s = triDiagram e σ 2 u ↔
      e = false ∧ s = -Real.arcsin (7 / 25) ∧ u = Real.arcsin (1 / 10) ∨
        e = true ∧ s = Real.arcsin (44 / 125) ∧ u = -Real.arcsin (4 / 25) := by
  have hs' := (cos_nonneg_of_mem_Icc_arcsin (by norm_num) (by norm_num) hs).2
  constructor
  · intro h
    rcases (triA_eq_triC_iff e).1 h with ⟨he, -, h2, h3, -⟩ | ⟨he, -, h2, h3, -⟩ | ⟨-, h2, -⟩
    · refine Or.inl ⟨he, ?_, eq_arcsin_of_mem_Icc (by norm_num) hu h3⟩
      rw [eq_arcsin_of_mem_Icc (by norm_num) hs h2, show (-7 : ℝ) / 25 = -(7 / 25) by norm_num,
        Real.arcsin_neg]
    · refine Or.inr ⟨he, eq_arcsin_of_mem_Icc (by norm_num) hs h2, ?_⟩
      rw [eq_arcsin_of_mem_Icc (by norm_num) hu h3, show (-4 : ℝ) / 25 = -(4 / 25) by norm_num,
        Real.arcsin_neg]
    · rw [h2] at hs'
      norm_num at hs'
  · rintro (⟨he, rfl, rfl⟩ | ⟨he, rfl, rfl⟩)
    · refine (triA_eq_triC_iff e).2 (Or.inl ⟨he, ?_, ?_, ?_, ?_⟩)
      · rw [Real.cos_neg, cos_arcsin_eq (w := 24 / 25) (by norm_num) (by norm_num)]
      · rw [Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)]
        norm_num
      · exact Real.sin_arcsin (by norm_num) (by norm_num)
      · exact cos_arcsin_pos (by norm_num) (by norm_num)
    · refine (triA_eq_triC_iff e).2 (Or.inr (Or.inl ⟨he, ?_, ?_, ?_, ?_⟩))
      · exact cos_arcsin_eq (by norm_num) (by norm_num)
      · exact Real.sin_arcsin (by norm_num) (by norm_num)
      · rw [Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)]
        norm_num
      · rw [Real.cos_neg]
        exact cos_arcsin_pos (by norm_num) (by norm_num)

/-- In the disc the second circle meets the third curve exactly at the parameters
`(arcsin (7/25), -arcsin (1/10))` if there is no bump, and `(-arcsin (44/125), arcsin (4/25))`
if there is one. -/
theorem triDiagram_one_eq_two_iff_of_mem {t u : ℝ}
    (ht : t ∈ Set.Icc (-Real.arcsin (3 / 5)) (Real.arcsin (3 / 5)))
    (hu : u ∈ Set.Icc (-Real.arcsin (3 / 10)) (Real.arcsin (3 / 10))) :
    triDiagram e σ 1 t = triDiagram e σ 2 u ↔
      e = false ∧ t = Real.arcsin (7 / 25) ∧ u = -Real.arcsin (1 / 10) ∨
        e = true ∧ t = -Real.arcsin (44 / 125) ∧ u = Real.arcsin (4 / 25) := by
  have ht' := (cos_nonneg_of_mem_Icc_arcsin (by norm_num) (by norm_num) ht).2
  constructor
  · intro h
    rcases (triB_eq_triC_iff e).1 h with ⟨he, -, h2, h3, -⟩ | ⟨he, -, h2, h3, -⟩ | ⟨-, h2, -⟩
    · refine Or.inl ⟨he, eq_arcsin_of_mem_Icc (by norm_num) ht h2, ?_⟩
      rw [eq_arcsin_of_mem_Icc (by norm_num) hu h3, show (-1 : ℝ) / 10 = -(1 / 10) by norm_num,
        Real.arcsin_neg]
    · refine Or.inr ⟨he, ?_, eq_arcsin_of_mem_Icc (by norm_num) hu h3⟩
      rw [eq_arcsin_of_mem_Icc (by norm_num) ht h2,
        show (-44 : ℝ) / 125 = -(44 / 125) by norm_num, Real.arcsin_neg]
    · rw [h2] at ht'
      norm_num at ht'
  · rintro (⟨he, rfl, rfl⟩ | ⟨he, rfl, rfl⟩)
    · refine (triB_eq_triC_iff e).2 (Or.inl ⟨he, ?_, ?_, ?_, ?_⟩)
      · exact cos_arcsin_eq (by norm_num) (by norm_num)
      · exact Real.sin_arcsin (by norm_num) (by norm_num)
      · rw [Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)]
        norm_num
      · rw [Real.cos_neg]
        exact cos_arcsin_pos (by norm_num) (by norm_num)
    · refine (triB_eq_triC_iff e).2 (Or.inr (Or.inl ⟨he, ?_, ?_, ?_, ?_⟩))
      · rw [Real.cos_neg, cos_arcsin_eq (w := 117 / 125) (by norm_num) (by norm_num)]
      · rw [Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)]
        norm_num
      · exact Real.sin_arcsin (by norm_num) (by norm_num)
      · exact cos_arcsin_pos (by norm_num) (by norm_num)

/-- The crossing of the two circles in the disc is positive for the pair (first, second). -/
theorem planeDet_deriv_triDiagram_zero_one :
    planeDet (deriv (triDiagram e σ 0) 0) (deriv (triDiagram e σ 1) 0) = 24 / 25 := by
  show planeDet (deriv triA 0) (deriv triB 0) = 24 / 25
  rw [deriv_triA, deriv_triB, planeDet_mk, Real.cos_zero, Real.sin_zero]
  norm_num

/-- At a crossing of the first circle with the third curve where the parameter of the circle has
positive cosine (the crossings in the disc), the determinant of the velocities (first, third) is
negative. -/
theorem planeDet_deriv_triDiagram_zero_two_neg {s u : ℝ}
    (h : triDiagram e σ 0 s = triDiagram e σ 2 u) (hs : 0 < Real.cos s) :
    planeDet (deriv (triDiagram e σ 0) s) (deriv (triDiagram e σ 2) u) < 0 := by
  have h' : triA s = triC e u := h
  show planeDet (deriv triA s) (deriv (triC e) u) < 0
  rw [planeDet_deriv_triA_triC h']
  rcases (triA_eq_triC_iff e).1 h' with ⟨-, a, b, -, c⟩ | ⟨-, a, b, -, c⟩ | ⟨a, -⟩
  · rw [a, b]
    nlinarith
  · rw [a, b]
    nlinarith
  · linarith

/-- At a crossing of the second circle with the third curve where the parameter of the circle has
positive cosine (the crossings in the disc), the determinant of the velocities (second, third) is
positive. -/
theorem planeDet_deriv_triDiagram_one_two_pos {t u : ℝ}
    (h : triDiagram e σ 1 t = triDiagram e σ 2 u) (ht : 0 < Real.cos t) :
    0 < planeDet (deriv (triDiagram e σ 1) t) (deriv (triDiagram e σ 2) u) := by
  have h' : triB t = triC e u := h
  show 0 < planeDet (deriv triB t) (deriv (triC e) u)
  rw [planeDet_deriv_triB_triC h']
  rcases (triB_eq_triC_iff e).1 h' with ⟨-, a, b, -, c⟩ | ⟨-, a, b, -, c⟩ | ⟨a, -⟩
  · rw [a, b]
    nlinarith
  · rw [a, b]
    nlinarith
  · linarith

end

end Witness

end Diagram
