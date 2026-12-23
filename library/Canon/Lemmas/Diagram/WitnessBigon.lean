/-
Explicit two-component diagrams for the second Reidemeister move: a circle and a finger pushed
over it.
-/
import Canon.Lemmas.Diagram.WitnessKink

/-!
# A circle and a finger

The diagrams `Diagram.Witness.bigonDiagram e o₁ o₂` have two components: the unit circle with
centre the origin, and the unit circle with centre `(8/3, 0)`, whose left part is pushed to the
left by `5/3` if `e` is true (the finger), so that it crosses the first circle at the points
`(1/2, √3/2)` and `(1/2, -√3/2)`.  The finger passes over the first circle at the upper crossing
exactly if `o₁` is true and at the lower crossing exactly if `o₂` is true; so `o₁ = o₂` gives the
two pictures of a second Reidemeister move, and `o₁ ≠ o₂` gives a clasp, a diagram of the Hopf
link.

The closed disc with centre `bigonCentre = (4/3, 0)` and radius `5/3` meets each of these diagrams
in the right half `[-π/2, π/2]` of the first circle and the left half `[π/2, 3π/2]` of the second
curve.  Everything a second Reidemeister move asks of a pair of these diagrams is proved here in
coordinates:

* `bigonDiagram_one_of_not_mem`, `bigonDiagram_zero_of_not_mem`: off the open arcs the diagrams
  agree and have no overcrossing;
* `bigonDiagram_zero_mem_closedBall_iff`, `bigonDiagram_one_mem_closedBall_iff` and the versions
  for the open disc;
* `bigonDiagram_injOn`: no arc has a double point;
* `bigonDiagram_zero_eq_one_iff_of_mem`: the two arcs meet exactly at the parameter pairs
  `(π/3, 2π/3)` and `(-π/3, 4π/3)`, if there is a finger;
* `bigonDiagram_isOver_one_iff`, `bigonDiagram_isOver_zero_iff` and their special cases: the
  overcrossings;
* the velocities at the crossings, the crossings, their signs, the crossing number and the writhe.
-/

open scoped ContDiff Topology

noncomputable section

namespace Diagram

namespace Witness

/-! ### The finger -/

/-- The smooth step of the finger: `0` at the parameters with `cos t ≥ -1/8`, `1` at those with
`cos t ≤ -1/4`. -/
def fingerStep (t : ℝ) : ℝ := Real.smoothTransition (-8 * Real.cos t - 1)

/-- The step of the finger is smooth. -/
theorem contDiff_fingerStep : ContDiff ℝ ∞ fingerStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul Real.contDiff_cos).sub contDiff_const)

/-- The step of the finger is nonnegative. -/
theorem fingerStep_nonneg (t : ℝ) : 0 ≤ fingerStep t := Real.smoothTransition.nonneg _

/-- The step of the finger is at most `1`. -/
theorem fingerStep_le_one (t : ℝ) : fingerStep t ≤ 1 := Real.smoothTransition.le_one _

/-- The step of the finger vanishes where `cos t ≥ -1/8`. -/
theorem fingerStep_of_ge {t : ℝ} (h : -1 / 8 ≤ Real.cos t) : fingerStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step of the finger is `1` where `cos t ≤ -1/4`. -/
theorem fingerStep_of_le {t : ℝ} (h : Real.cos t ≤ -1 / 4) : fingerStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The first coordinate of the second curve: the unit circle with centre `(8/3, 0)`, and, if `e` is
true, its left part pushed to the left by `5/3` (the finger), so that where `cos t ≤ -1/4` it is the
unit circle with centre `(1, 0)`. -/
def fingerX (e : Bool) (t : ℝ) : ℝ := 8 / 3 + Real.cos t - bif e then 5 / 3 * fingerStep t else 0

/-- The first coordinate of the second curve is smooth. -/
theorem contDiff_fingerX (e : Bool) : ContDiff ℝ ∞ (fingerX e) := by
  have h : ContDiff ℝ ∞ fun t => bif e then 5 / 3 * fingerStep t else 0 := by
    cases e
    · exact contDiff_const
    · exact contDiff_const.mul contDiff_fingerStep
  exact (contDiff_const.add Real.contDiff_cos).sub h

/-- The finger is pushed to the left. -/
theorem fingerX_le (e : Bool) (t : ℝ) : fingerX e t ≤ 8 / 3 + Real.cos t := by
  have h := fingerStep_nonneg t
  cases e <;> simp only [fingerX, cond_true, cond_false] <;> linarith

/-- The finger is pushed by at most `5/3`. -/
theorem le_fingerX (e : Bool) (t : ℝ) : 1 + Real.cos t ≤ fingerX e t := by
  have h := fingerStep_le_one t
  cases e <;> simp only [fingerX, cond_true, cond_false] <;> linarith

/-- Where `cos t ≥ -1/8` the second curve is the circle with centre `(8/3, 0)`. -/
theorem fingerX_of_ge (e : Bool) {t : ℝ} (h : -1 / 8 ≤ Real.cos t) :
    fingerX e t = 8 / 3 + Real.cos t := by
  cases e <;> simp [fingerX, fingerStep_of_ge h]

/-- Without the finger the second curve is the circle with centre `(8/3, 0)`. -/
theorem fingerX_false (t : ℝ) : fingerX false t = 8 / 3 + Real.cos t := by
  simp [fingerX]

/-- Where `cos t ≤ -1/4` the finger is the circle with centre `(1, 0)`. -/
theorem fingerX_true_of_le {t : ℝ} (h : Real.cos t ≤ -1 / 4) : fingerX true t = 1 + Real.cos t := by
  simp only [fingerX, cond_true, fingerStep_of_le h]
  ring

/-- The first coordinate of the second curve depends only on the cosine of the parameter. -/
theorem fingerX_congr (e : Bool) {s t : ℝ} (h : Real.cos s = Real.cos t) :
    fingerX e s = fingerX e t := by
  simp only [fingerX, fingerStep, h]

/-- The first coordinate of the second curve has period `2π`. -/
theorem periodic_fingerX (e : Bool) : Function.Periodic (fingerX e) (2 * Real.pi) := fun t =>
  fingerX_congr e (Real.cos_add_two_pi t)

/-- Away from the zone where the step varies, the first coordinate of the second curve has the
derivative `-sin t` of the cosine. -/
theorem hasDerivAt_fingerX (e : Bool) {t : ℝ}
    (h : e = false ∨ -1 / 8 < Real.cos t ∨ Real.cos t < -1 / 4) :
    HasDerivAt (fingerX e) (-Real.sin t) t := by
  rcases h with rfl | h | h
  · have hd : HasDerivAt (fun u => 8 / 3 + Real.cos u) (-Real.sin t) t :=
      (Real.hasDerivAt_cos t).const_add (8 / 3)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fingerX_false)
  · have hd : HasDerivAt (fun u => 8 / 3 + Real.cos u) (-Real.sin t) t :=
      (Real.hasDerivAt_cos t).const_add (8 / 3)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Real.continuous_cos.continuousAt.eventually (lt_mem_nhds h)] with u hu
    exact fingerX_of_ge e hu.le
  · have hd : HasDerivAt (fun u => 1 + Real.cos u) (-Real.sin t) t :=
      (Real.hasDerivAt_cos t).const_add 1
    cases e
    · exact ((Real.hasDerivAt_cos t).const_add (8 / 3)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fingerX_false)
    · refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Real.continuous_cos.continuousAt.eventually (gt_mem_nhds h)] with u hu
      exact fingerX_true_of_le hu.le

/-! ### The two curves -/

/-- The two curves of the diagrams for the second move: the unit circle with centre the origin,
and the circle with centre `(8/3, 0)`, with a finger reaching over the first circle if `e` is
true. -/
def bigonCurve (e : Bool) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![planeCurve Real.cos Real.sin, planeCurve (fingerX e) Real.sin]

/-- The first curve is the unit circle. -/
theorem bigonCurve_zero (e : Bool) (s : ℝ) : bigonCurve e 0 s = !₂[Real.cos s, Real.sin s] := rfl

/-- The second curve. -/
theorem bigonCurve_one (e : Bool) (t : ℝ) : bigonCurve e 1 t = !₂[fingerX e t, Real.sin t] := rfl

/-- The two curves are smooth. -/
theorem contDiff_bigonCurve (e : Bool) : ∀ i, ContDiff ℝ ∞ (bigonCurve e i) :=
  Fin.forall_fin_two.2 ⟨contDiff_planeCurve Real.contDiff_cos Real.contDiff_sin,
    contDiff_planeCurve (contDiff_fingerX e) Real.contDiff_sin⟩

/-- The two curves have period `2π`. -/
theorem periodic_bigonCurve (e : Bool) : ∀ i, Function.Periodic (bigonCurve e i) (2 * Real.pi) :=
  Fin.forall_fin_two.2 ⟨periodic_planeCurve Real.cos_periodic Real.sin_periodic,
    periodic_planeCurve (periodic_fingerX e) Real.sin_periodic⟩

/-- The velocity of the first curve. -/
theorem deriv_bigonCurve_zero (e : Bool) (s : ℝ) :
    deriv (bigonCurve e 0) s = !₂[-Real.sin s, Real.cos s] :=
  deriv_planeCurve (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)

/-- The velocity of the second curve away from the zone where the step varies. -/
theorem deriv_bigonCurve_one (e : Bool) {t : ℝ}
    (h : e = false ∨ -1 / 8 < Real.cos t ∨ Real.cos t < -1 / 4) :
    deriv (bigonCurve e 1) t = !₂[-Real.sin t, Real.cos t] :=
  deriv_planeCurve (hasDerivAt_fingerX e h) (Real.hasDerivAt_sin t)

/-- The velocities of the two curves vanish nowhere. -/
theorem deriv_bigonCurve_ne_zero (e : Bool) : ∀ i t, deriv (bigonCurve e i) t ≠ 0 := by
  refine Fin.forall_fin_two.2 ⟨fun s => ?_, fun t => ?_⟩
  · rw [deriv_bigonCurve_zero]
    by_cases hc : Real.cos s = 0
    · refine mk_ne_zero (Or.inl ?_)
      have h := Real.sin_sq_add_cos_sq s
      rw [hc] at h
      intro h0
      rw [neg_eq_zero] at h0
      rw [h0] at h
      norm_num at h
    · exact mk_ne_zero (Or.inr hc)
  · by_cases hc : Real.cos t = 0
    · rw [deriv_bigonCurve_one e (Or.inr (Or.inl (by rw [hc]; norm_num)))]
      refine mk_ne_zero (Or.inl ?_)
      have h := Real.sin_sq_add_cos_sq t
      rw [hc] at h
      intro h0
      rw [neg_eq_zero] at h0
      rw [h0] at h
      norm_num at h
    · have hx := ((contDiff_fingerX e).differentiable (by simp)).differentiableAt.hasDerivAt
        (x := t)
      have hd : deriv (bigonCurve e 1) t = !₂[deriv (fingerX e) t, Real.cos t] :=
        deriv_planeCurve hx (Real.hasDerivAt_sin t)
      rw [hd]
      exact mk_ne_zero (Or.inr hc)

/-- Two points of the first curve coincide exactly if the parameters have the same sine and
cosine. -/
theorem bigonCurve_zero_eq_iff (e : Bool) {s t : ℝ} :
    bigonCurve e 0 s = bigonCurve e 0 t ↔ Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  rw [show bigonCurve e 0 = planeCurve Real.cos Real.sin from rfl, planeCurve_eq_iff]
  exact and_comm

/-- Two points of the second curve coincide exactly if the parameters have the same sine and
cosine. -/
theorem bigonCurve_one_eq_iff (e : Bool) {s t : ℝ} :
    bigonCurve e 1 s = bigonCurve e 1 t ↔ Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  rw [show bigonCurve e 1 = planeCurve (fingerX e) Real.sin from rfl, planeCurve_eq_iff]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨hy, ?_⟩
    have hsq : Real.cos s ^ 2 = Real.cos t ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq s
      have h2 := Real.sin_sq_add_cos_sq t
      rw [hy] at h1
      linarith
    have hcc : (Real.cos s - Real.cos t) * (Real.cos s + Real.cos t) = 0 := by nlinarith
    rcases mul_eq_zero.1 hcc with h | h
    · linarith
    · -- opposite cosines: the point with positive cosine lies to the right of the other one
      rcases lt_trichotomy (Real.cos s) 0 with hs | hs | hs
      · have h1 := fingerX_le e s
        have h2 := fingerX_of_ge e (t := t) (by linarith)
        linarith
      · linarith
      · have h1 := fingerX_le e t
        have h2 := fingerX_of_ge e (t := s) (by linarith)
        linarith
  · rintro ⟨hy, hx⟩
    exact ⟨fingerX_congr e hx, hy⟩

/-- A point of the first curve and a point of the second curve coincide exactly if there is a
finger, the parameter of the first curve has cosine `1/2`, the parameter of the second curve has
cosine `-1/2`, and the sines agree. -/
theorem bigonCurve_zero_eq_one_iff (e : Bool) {s t : ℝ} :
    bigonCurve e 0 s = bigonCurve e 1 t ↔
      e = true ∧ Real.sin s = Real.sin t ∧ Real.cos s = 1 / 2 ∧ Real.cos t = -1 / 2 := by
  rw [show bigonCurve e 0 = planeCurve Real.cos Real.sin from rfl,
    show bigonCurve e 1 = planeCurve (fingerX e) Real.sin from rfl, planeCurve_eq_iff]
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 := Real.sin_sq_add_cos_sq t
  constructor
  · rintro ⟨hx, hy⟩
    have hle := Real.cos_le_one s
    have hge := Real.neg_one_le_cos t
    -- the second curve reaches the unit disc only where the finger is fully pushed
    rcases le_or_gt (-1 / 8) (Real.cos t) with hc | hc
    · have := fingerX_of_ge e hc
      linarith
    · cases e
      · have := fingerX_false t
        linarith
      · rcases le_or_gt (Real.cos t) (-1 / 4) with hc' | hc'
        · have hx' := fingerX_true_of_le hc'
          rw [hy, hx, hx'] at h1
          have hct : Real.cos t = -1 / 2 := by nlinarith
          exact ⟨rfl, hy, by rw [hx, hx', hct]; norm_num, hct⟩
        · exfalso
          have hlow := le_fingerX true t
          rw [hy, hx] at h1
          nlinarith
  · rintro ⟨rfl, hy, hs, ht⟩
    refine ⟨?_, hy⟩
    rw [fingerX_true_of_le (by rw [ht]; norm_num), hs, ht]
    norm_num

/-- The coincidences of the two curves: two parameter points have the same image exactly if they
are the same point of the circles, or there is a finger and they are the two parameter points of
one of its two crossings with the first circle. -/
theorem bigonCurve_eq_iff (e : Bool) : ∀ (i j : Fin 2) (s t : ℝ),
    bigonCurve e i s = bigonCurve e j t ↔
      SameParam i j s t ∨ e = true ∧ Real.sin s = Real.sin t ∧
        (i = 0 ∧ j = 1 ∧ Real.cos s = 1 / 2 ∧ Real.cos t = -1 / 2 ∨
          i = 1 ∧ j = 0 ∧ Real.cos s = -1 / 2 ∧ Real.cos t = 1 / 2) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun s t => ?_, fun s t => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun s t => ?_, fun s t => ?_⟩⟩
  · rw [bigonCurve_zero_eq_iff, sameParam_iff_sin_cos]
    constructor
    · intro h
      exact Or.inl ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨-, -, ⟨-, h, -⟩ | ⟨h, -⟩⟩)
      · exact h
      · exact absurd h h01
      · exact absurd h h01
  · rw [bigonCurve_zero_eq_one_iff, sameParam_iff_sin_cos]
    constructor
    · rintro ⟨he, hs, h1, h2⟩
      exact Or.inr ⟨he, hs, Or.inl ⟨rfl, rfl, h1, h2⟩⟩
    · rintro (⟨h, -⟩ | ⟨he, hs, ⟨-, -, h1, h2⟩ | ⟨h, -⟩⟩)
      · exact absurd h h01
      · exact ⟨he, hs, h1, h2⟩
      · exact absurd h h01
  · rw [eq_comm, bigonCurve_zero_eq_one_iff, sameParam_iff_sin_cos]
    constructor
    · rintro ⟨he, hs, h1, h2⟩
      exact Or.inr ⟨he, hs.symm, Or.inr ⟨rfl, rfl, h2, h1⟩⟩
    · rintro (⟨h, -⟩ | ⟨he, hs, ⟨h, -⟩ | ⟨-, -, h1, h2⟩⟩)
      · exact absurd h h10
      · exact absurd h h10
      · exact ⟨he, hs.symm, h2, h1⟩
  · rw [bigonCurve_one_eq_iff, sameParam_iff_sin_cos]
    constructor
    · intro h
      exact Or.inl ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨-, -, ⟨h, -⟩ | ⟨-, h, -⟩⟩)
      · exact h
      · exact absurd h h10
      · exact absurd h h10

/-- Two different parameter points with the same image are the two parameter points of a crossing
of the finger with the first circle. -/
theorem bigonCurve_crossing {e : Bool} {i j : Fin 2} {s t : ℝ}
    (h : bigonCurve e i s = bigonCurve e j t) (hne : ¬ SameParam i j s t) :
    e = true ∧ Real.sin s = Real.sin t ∧
      (i = 0 ∧ j = 1 ∧ Real.cos s = 1 / 2 ∧ Real.cos t = -1 / 2 ∨
        i = 1 ∧ j = 0 ∧ Real.cos s = -1 / 2 ∧ Real.cos t = 1 / 2) :=
  ((bigonCurve_eq_iff e i j s t).1 h).resolve_left hne

/-- The crossings of the finger with the first circle are transversal. -/
theorem bigonCurve_transversal (e : Bool) (i j : Fin 2) (s t : ℝ)
    (h : bigonCurve e i s = bigonCurve e j t) (hne : ¬ SameParam i j s t) :
    planeDet (deriv (bigonCurve e i) s) (deriv (bigonCurve e j) t) ≠ 0 := by
  obtain ⟨rfl, hs, ⟨rfl, rfl, hcs, hct⟩ | ⟨rfl, rfl, hcs, hct⟩⟩ := bigonCurve_crossing h hne
  · rw [deriv_bigonCurve_zero,
      deriv_bigonCurve_one true (Or.inr (Or.inr (by rw [hct]; norm_num))), planeDet_mk, hcs, hct,
      ← hs]
    have h1 := Real.sin_sq_add_cos_sq s
    rw [hcs] at h1
    intro h0
    have h2 : Real.sin s = 0 := by linarith
    rw [h2] at h1
    norm_num at h1
  · rw [deriv_bigonCurve_zero,
      deriv_bigonCurve_one true (Or.inr (Or.inr (by rw [hcs]; norm_num))), planeDet_mk, hcs, hct,
      ← hs]
    have h1 := Real.sin_sq_add_cos_sq s
    rw [hcs] at h1
    intro h0
    have h2 : Real.sin s = 0 := by linarith
    rw [h2] at h1
    norm_num at h1

/-- The two curves have no triple point. -/
theorem bigonCurve_no_triple (e : Bool) (i j k : Fin 2) (s t u : ℝ)
    (h1 : bigonCurve e i s = bigonCurve e j t) (h2 : bigonCurve e j t = bigonCurve e k u) :
    SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  by_contra hcon
  rw [not_or, not_or] at hcon
  have ne_of : ∀ {a b : Fin 2} {x y : ℝ},
      (a = 0 ∧ b = 1 ∧ Real.cos x = 1 / 2 ∧ Real.cos y = -1 / 2 ∨
        a = 1 ∧ b = 0 ∧ Real.cos x = -1 / 2 ∧ Real.cos y = 1 / 2) → a ≠ b := by
    rintro a b x y (⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩) <;> decide
  exact (by decide : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a ≠ c → False) i j k
    (ne_of (bigonCurve_crossing h1 hcon.1).2.2) (ne_of (bigonCurve_crossing h2 hcon.2.1).2.2)
    (ne_of (bigonCurve_crossing (h1.trans h2) hcon.2.2).2.2)

/-! ### The heights -/

/-- The height functions that decide the overcrossings: the first circle lies at height `0`; the
finger lies above it at its upper crossing exactly if `o₁` is true, and at its lower crossing
exactly if `o₂` is true. -/
def bigonHeight (o₁ o₂ : Bool) : Fin 2 → ℝ → ℝ :=
  ![fun _ => 0,
    fun t => (boolSign o₁ + boolSign o₂) / 2 + (boolSign o₁ - boolSign o₂) * Real.sin t]

/-- The height of the first circle. -/
theorem bigonHeight_zero (o₁ o₂ : Bool) (s : ℝ) : bigonHeight o₁ o₂ 0 s = 0 := rfl

/-- The height of the second curve. -/
theorem bigonHeight_one (o₁ o₂ : Bool) (t : ℝ) :
    bigonHeight o₁ o₂ 1 t =
      (boolSign o₁ + boolSign o₂) / 2 + (boolSign o₁ - boolSign o₂) * Real.sin t := rfl

/-- The heights have period `2π`. -/
theorem periodic_bigonHeight (o₁ o₂ : Bool) :
    ∀ i, Function.Periodic (bigonHeight o₁ o₂ i) (2 * Real.pi) := by
  refine Fin.forall_fin_two.2 ⟨fun s => rfl, fun t => ?_⟩
  rw [bigonHeight_one, bigonHeight_one, Real.sin_add_two_pi]

/-- The height of the second curve depends only on the sine of the parameter. -/
theorem bigonHeight_one_congr (o₁ o₂ : Bool) {s t : ℝ} (h : Real.sin s = Real.sin t) :
    bigonHeight o₁ o₂ 1 s = bigonHeight o₁ o₂ 1 t := by
  rw [bigonHeight_one, bigonHeight_one, h]

/-- At the upper crossing the finger lies above the first circle exactly if `o₁` is true. -/
theorem bigonHeight_pos_iff_upper (o₁ o₂ : Bool) {t : ℝ} (h : Real.sin t = Real.sqrt 3 / 2) :
    0 < bigonHeight o₁ o₂ 1 t ↔ o₁ = true := by
  have h3 := sqrt_three_pos
  rw [bigonHeight_one, h]
  cases o₁ <;> cases o₂ <;> simp only [boolSign, cond_true, cond_false] <;>
    constructor <;> intro h' <;> first | trivial | rfl | nlinarith

/-- At the upper crossing the finger lies below the first circle exactly if `o₁` is false. -/
theorem bigonHeight_neg_iff_upper (o₁ o₂ : Bool) {t : ℝ} (h : Real.sin t = Real.sqrt 3 / 2) :
    bigonHeight o₁ o₂ 1 t < 0 ↔ o₁ = false := by
  have h3 := sqrt_three_pos
  rw [bigonHeight_one, h]
  cases o₁ <;> cases o₂ <;> simp only [boolSign, cond_true, cond_false] <;>
    constructor <;> intro h' <;> first | trivial | rfl | nlinarith

/-- At the lower crossing the finger lies above the first circle exactly if `o₂` is true. -/
theorem bigonHeight_pos_iff_lower (o₁ o₂ : Bool) {t : ℝ} (h : Real.sin t = -(Real.sqrt 3 / 2)) :
    0 < bigonHeight o₁ o₂ 1 t ↔ o₂ = true := by
  have h3 := sqrt_three_pos
  rw [bigonHeight_one, h]
  cases o₁ <;> cases o₂ <;> simp only [boolSign, cond_true, cond_false] <;>
    constructor <;> intro h' <;> first | trivial | rfl | nlinarith

/-- At the lower crossing the finger lies below the first circle exactly if `o₂` is false. -/
theorem bigonHeight_neg_iff_lower (o₁ o₂ : Bool) {t : ℝ} (h : Real.sin t = -(Real.sqrt 3 / 2)) :
    bigonHeight o₁ o₂ 1 t < 0 ↔ o₂ = false := by
  have h3 := sqrt_three_pos
  rw [bigonHeight_one, h]
  cases o₁ <;> cases o₂ <;> simp only [boolSign, cond_true, cond_false] <;>
    constructor <;> intro h' <;> first | trivial | rfl | nlinarith

/-- A parameter with cosine `1/2` or `-1/2` has sine `√3/2` or `-√3/2`. -/
theorem sin_eq_of_cos_sq_eq {t : ℝ} (h : Real.cos t ^ 2 = 1 / 4) :
    Real.sin t = Real.sqrt 3 / 2 ∨ Real.sin t = -(Real.sqrt 3 / 2) := by
  have h1 := Real.sin_sq_add_cos_sq t
  have h3 := sqrt_three_mul_self
  have hcc : (Real.sin t - Real.sqrt 3 / 2) * (Real.sin t + Real.sqrt 3 / 2) = 0 := by nlinarith
  rcases mul_eq_zero.1 hcc with h' | h'
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- At the crossings the finger and the first circle lie at different heights. -/
theorem bigonHeight_one_ne_zero (o₁ o₂ : Bool) {t : ℝ} (h : Real.cos t ^ 2 = 1 / 4) :
    bigonHeight o₁ o₂ 1 t ≠ 0 := by
  rcases sin_eq_of_cos_sq_eq h with h' | h'
  · rcases Bool.eq_false_or_eq_true o₁ with ho | ho
    · exact ((bigonHeight_pos_iff_upper o₁ o₂ h').2 ho).ne'
    · exact ((bigonHeight_neg_iff_upper o₁ o₂ h').2 ho).ne
  · rcases Bool.eq_false_or_eq_true o₂ with ho | ho
    · exact ((bigonHeight_pos_iff_lower o₁ o₂ h').2 ho).ne'
    · exact ((bigonHeight_neg_iff_lower o₁ o₂ h').2 ho).ne

/-- At every double point of the two curves the two branches lie at different heights. -/
theorem bigonHeight_ne (e o₁ o₂ : Bool) (i j : Fin 2) (s t : ℝ)
    (h : bigonCurve e i s = bigonCurve e j t) (hne : ¬ SameParam i j s t) :
    bigonHeight o₁ o₂ i s ≠ bigonHeight o₁ o₂ j t := by
  obtain ⟨-, hs, ⟨rfl, rfl, hcs, hct⟩ | ⟨rfl, rfl, hcs, hct⟩⟩ := bigonCurve_crossing h hne
  · rw [bigonHeight_zero]
    exact (bigonHeight_one_ne_zero o₁ o₂ (by rw [hct]; norm_num)).symm
  · rw [bigonHeight_zero]
    exact bigonHeight_one_ne_zero o₁ o₂ (by rw [hcs]; norm_num)

/-! ### The diagrams -/

/-- The two-component diagram made of the unit circle with centre the origin and of the circle
with centre `(8/3, 0)`.  If `e` is false the two circles are disjoint.  If `e` is true a finger of
the second circle reaches over the first one and crosses it at the points `(1/2, √3/2)` and
`(1/2, -√3/2)`; the finger passes over the first circle at the upper crossing exactly if `o₁` is
true, and at the lower crossing exactly if `o₂` is true. -/
def bigonDiagram (e o₁ o₂ : Bool) : PlaneDiagram 2 :=
  ofHeight (bigonCurve e) (bigonHeight o₁ o₂) (contDiff_bigonCurve e) (periodic_bigonCurve e)
    (deriv_bigonCurve_ne_zero e) (bigonCurve_transversal e) (bigonCurve_no_triple e)
    (periodic_bigonHeight o₁ o₂) (bigonHeight_ne e o₁ o₂)

section

variable (e o₁ o₂ : Bool)

/-- The first curve of the diagram is the unit circle. -/
theorem bigonDiagram_zero_apply (s : ℝ) :
    bigonDiagram e o₁ o₂ 0 s = !₂[Real.cos s, Real.sin s] := rfl

/-- The second curve of the diagram. -/
theorem bigonDiagram_one_apply (t : ℝ) :
    bigonDiagram e o₁ o₂ 1 t = !₂[fingerX e t, Real.sin t] := rfl

/-- Two points of the same curve of the diagram coincide only if they are the same point of the
circle. -/
theorem bigonDiagram_eq_self_iff (i : Fin 2) (s t : ℝ) :
    bigonDiagram e o₁ o₂ i s = bigonDiagram e o₁ o₂ i t ↔
      Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  have h := bigonCurve_eq_iff e i i s t
  rw [sameParam_iff_sin_cos] at h
  constructor
  · intro h'
    rcases h.1 h' with ⟨-, h''⟩ | ⟨-, -, ⟨rfl, h0, -⟩ | ⟨rfl, h0, -⟩⟩
    · exact h''
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  · intro h'
    exact h.2 (Or.inl ⟨rfl, h'⟩)

/-- Each curve of the diagram is injective on every arc shorter than the whole circle. -/
theorem bigonDiagram_injOn (i : Fin 2) {a b s t : ℝ} (hab : b - a < 2 * Real.pi)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (h : bigonDiagram e o₁ o₂ i s = bigonDiagram e o₁ o₂ i t) : s = t := by
  obtain ⟨h1, h2⟩ := (bigonDiagram_eq_self_iff e o₁ o₂ i s t).1 h
  exact eq_of_sin_eq_of_cos_eq_of_mem hab hs ht h1 h2

/-- A point of the first curve and a point of the second curve coincide exactly if there is a
finger, the first parameter has cosine `1/2`, the second has cosine `-1/2`, and the sines agree. -/
theorem bigonDiagram_zero_eq_one_iff (s t : ℝ) :
    bigonDiagram e o₁ o₂ 0 s = bigonDiagram e o₁ o₂ 1 t ↔
      e = true ∧ Real.sin s = Real.sin t ∧ Real.cos s = 1 / 2 ∧ Real.cos t = -1 / 2 :=
  bigonCurve_zero_eq_one_iff e

/-- The overcrossings of the second curve: it passes over at the parameters of cosine `-1/2` at
which its height is positive. -/
theorem bigonDiagram_isOver_one_iff (t : ℝ) :
    (bigonDiagram e o₁ o₂).IsOver 1 t ↔
      e = true ∧ Real.cos t = -1 / 2 ∧ 0 < bigonHeight o₁ o₂ 1 t := by
  constructor
  · rintro ⟨j, u, h, hne, hlt⟩
    obtain ⟨he, hs, ⟨h0, -⟩ | ⟨-, rfl, hct, hcu⟩⟩ := bigonCurve_crossing h hne
    · exact absurd h0 (by decide)
    · exact ⟨he, hct, hlt⟩
  · rintro ⟨rfl, hct, hpos⟩
    refine ⟨0, Real.pi - t, ?_, ?_, hpos⟩
    · exact ((bigonCurve_zero_eq_one_iff true).2
        ⟨rfl, by rw [Real.sin_pi_sub], by rw [Real.cos_pi_sub, hct]; norm_num, hct⟩).symm
    · intro h
      exact absurd h.1 (by decide)

/-- The overcrossings of the first curve: it passes over at the parameters of cosine `1/2` at
which the height of the finger is negative. -/
theorem bigonDiagram_isOver_zero_iff (s : ℝ) :
    (bigonDiagram e o₁ o₂).IsOver 0 s ↔
      e = true ∧ Real.cos s = 1 / 2 ∧ bigonHeight o₁ o₂ 1 s < 0 := by
  constructor
  · rintro ⟨j, u, h, hne, hlt⟩
    obtain ⟨he, hs, ⟨-, rfl, hcs, hcu⟩ | ⟨h0, -⟩⟩ := bigonCurve_crossing h hne
    · refine ⟨he, hcs, ?_⟩
      rw [bigonHeight_one_congr o₁ o₂ hs]
      exact hlt
    · exact absurd h0 (by decide)
  · rintro ⟨rfl, hcs, hneg⟩
    refine ⟨1, Real.pi - s, ?_, ?_, ?_⟩
    · exact (bigonCurve_zero_eq_one_iff true).2
        ⟨rfl, by rw [Real.sin_pi_sub], hcs, by rw [Real.cos_pi_sub, hcs]; norm_num⟩
    · intro h
      exact absurd h.1 (by decide)
    · show bigonHeight o₁ o₂ 1 (Real.pi - s) < 0
      rw [bigonHeight_one_congr o₁ o₂ (Real.sin_pi_sub s)]
      exact hneg

end

/-! ### The arcs and the disc of the move -/

/-- The centre of the disc in which the finger is pushed over the first circle; its radius is
`5/3`. -/
def bigonCentre : EuclideanSpace ℝ (Fin 2) := !₂[4 / 3, 0]

/-- The cosine of `2π/3`. -/
theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- The sine of `2π/3`. -/
theorem sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The cosine of `4π/3`. -/
theorem cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  norm_num

/-- The sine of `4π/3`. -/
theorem sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

/-- The cosine of `-π/3`. -/
theorem cos_neg_pi_div_three : Real.cos (-(Real.pi / 3)) = 1 / 2 := by
  rw [Real.cos_neg, Real.cos_pi_div_three]

/-- The sine of `-π/3`. -/
theorem sin_neg_pi_div_three : Real.sin (-(Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
  rw [Real.sin_neg, Real.sin_pi_div_three]

/-- A point of the circle lies on the closed right half `[-π/2, π/2]` exactly if its cosine is
nonnegative. -/
theorem exists_mem_Icc_right_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ↔
      0 ≤ Real.cos u := by
  rw [exists_int_add_mem_Icc_iff (by positivity) (by linarith [Real.pi_pos]), Real.cos_pi_div_two]

/-- A point of the circle lies on the open right half `(-π/2, π/2)` exactly if its cosine is
positive. -/
theorem exists_mem_Ioo_right_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ↔
      0 < Real.cos u := by
  rw [exists_int_add_mem_Ioo_iff (by positivity) (by linarith [Real.pi_pos]), Real.cos_pi_div_two]

/-- A point of the circle lies on the closed left half `[π/2, 3π/2]` exactly if its cosine is
nonpositive. -/
theorem exists_mem_Icc_left_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) ↔
      Real.cos u ≤ 0 := by
  have key := exists_int_add_mem_Icc_sub_add_iff (α := Real.pi / 2) (θ := Real.pi) (u := u)
    (by positivity) (by linarith [Real.pi_pos])
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
    show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring, Real.cos_pi_div_two, Real.cos_sub_pi,
    neg_nonneg] at key
  exact key

/-- A point of the circle lies on the open left half `(π/2, 3π/2)` exactly if its cosine is
negative. -/
theorem exists_mem_Ioo_left_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) ↔
      Real.cos u < 0 := by
  have key := exists_int_add_mem_Ioo_sub_add_iff (α := Real.pi / 2) (θ := Real.pi) (u := u)
    (by positivity) (by linarith [Real.pi_pos])
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
    show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring, Real.cos_pi_div_two, Real.cos_sub_pi,
    neg_pos] at key
  exact key

section

variable (e o₁ o₂ : Bool)

/-- The first circle meets the closed disc exactly in its closed right half. -/
theorem bigonDiagram_zero_mem_closedBall_iff (u : ℝ) :
    bigonDiagram e o₁ o₂ 0 u ∈ Metric.closedBall bigonCentre (5 / 3) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [exists_mem_Icc_right_iff, bigonDiagram_zero_apply, bigonCentre,
    mk_mem_closedBall_iff (by norm_num)]
  have h := Real.sin_sq_add_cos_sq u
  constructor <;> intro h' <;> nlinarith

/-- The first circle meets the open disc exactly in its open right half. -/
theorem bigonDiagram_zero_mem_ball_iff (u : ℝ) :
    bigonDiagram e o₁ o₂ 0 u ∈ Metric.ball bigonCentre (5 / 3) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [exists_mem_Ioo_right_iff, bigonDiagram_zero_apply, bigonCentre,
    mk_mem_ball_iff (by norm_num)]
  have h := Real.sin_sq_add_cos_sq u
  constructor <;> intro h' <;> nlinarith

/-- Where the step of the finger is not zero, the second curve lies in the open disc. -/
theorem fingerX_mem_ball (u : ℝ) (hc : Real.cos u < -1 / 8) :
    (fingerX e u - 4 / 3) ^ 2 + (Real.sin u - 0) ^ 2 < (5 / 3) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq u
  have h1 := fingerX_le e u
  have h2 := le_fingerX e u
  have h3 := Real.neg_one_le_cos u
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hc.le),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hc.le),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]

/-- The second curve meets the closed disc exactly in its closed left half. -/
theorem bigonDiagram_one_mem_closedBall_iff (u : ℝ) :
    bigonDiagram e o₁ o₂ 1 u ∈ Metric.closedBall bigonCentre (5 / 3) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
  rw [exists_mem_Icc_left_iff, bigonDiagram_one_apply, bigonCentre,
    mk_mem_closedBall_iff (by norm_num)]
  have h := Real.sin_sq_add_cos_sq u
  rcases le_or_gt (-1 / 8) (Real.cos u) with hc | hc
  · rw [fingerX_of_ge e hc]
    constructor <;> intro h' <;> nlinarith
  · exact iff_of_true (fingerX_mem_ball e u hc).le (by linarith)

/-- The second curve meets the open disc exactly in its open left half. -/
theorem bigonDiagram_one_mem_ball_iff (u : ℝ) :
    bigonDiagram e o₁ o₂ 1 u ∈ Metric.ball bigonCentre (5 / 3) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
  rw [exists_mem_Ioo_left_iff, bigonDiagram_one_apply, bigonCentre,
    mk_mem_ball_iff (by norm_num)]
  have h := Real.sin_sq_add_cos_sq u
  rcases le_or_gt (-1 / 8) (Real.cos u) with hc | hc
  · rw [fingerX_of_ge e hc]
    constructor <;> intro h' <;> nlinarith
  · exact iff_of_true (fingerX_mem_ball e u hc) (by linarith)

/-- Off its open left half the second curve is the circle with centre `(8/3, 0)` and has no
overcrossing. -/
theorem bigonDiagram_one_of_not_mem {u : ℝ}
    (hu : ¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) :
    bigonDiagram e o₁ o₂ 1 u = !₂[8 / 3 + Real.cos u, Real.sin u] ∧
      ¬ (bigonDiagram e o₁ o₂).IsOver 1 u := by
  rw [exists_mem_Ioo_left_iff, not_lt] at hu
  constructor
  · rw [bigonDiagram_one_apply, fingerX_of_ge e (by linarith)]
  · rw [bigonDiagram_isOver_one_iff]
    rintro ⟨-, h, -⟩
    linarith

/-- Off its open right half the first circle has no overcrossing. -/
theorem bigonDiagram_zero_of_not_mem {u : ℝ}
    (hu : ¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ¬ (bigonDiagram e o₁ o₂).IsOver 0 u := by
  rw [exists_mem_Ioo_right_iff, not_lt] at hu
  rw [bigonDiagram_isOver_zero_iff]
  rintro ⟨-, h, -⟩
  linarith

/-- The crossings of the two arcs: a parameter `s` of the right half of the first circle and a
parameter `t` of the left half of the second curve have the same image exactly if there is a
finger and `(s, t)` is `(π/3, 2π/3)`, the upper crossing, or `(-π/3, 4π/3)`, the lower one. -/
theorem bigonDiagram_zero_eq_one_iff_of_mem {s t : ℝ}
    (hs : s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (ht : t ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) :
    bigonDiagram e o₁ o₂ 0 s = bigonDiagram e o₁ o₂ 1 t ↔
      e = true ∧ (s = Real.pi / 3 ∧ t = 2 * Real.pi / 3 ∨
        s = -(Real.pi / 3) ∧ t = 4 * Real.pi / 3) := by
  have hp := Real.pi_pos
  have hl1 : Real.pi / 2 - -(Real.pi / 2) < 2 * Real.pi := by linarith
  have hl2 : 3 * Real.pi / 2 - Real.pi / 2 < 2 * Real.pi := by linarith
  rw [bigonDiagram_zero_eq_one_iff]
  constructor
  · rintro ⟨he, hsin, hcs, hct⟩
    refine ⟨he, ?_⟩
    rcases sin_eq_of_cos_sq_eq (t := s) (by rw [hcs]; norm_num) with h | h
    · left
      constructor
      · exact eq_of_sin_eq_of_cos_eq_of_mem hl1 hs ⟨by linarith, by linarith⟩
          (by rw [h, Real.sin_pi_div_three]) (by rw [hcs, Real.cos_pi_div_three])
      · exact eq_of_sin_eq_of_cos_eq_of_mem hl2 ht ⟨by linarith, by linarith⟩
          (by rw [← hsin, h, sin_two_pi_div_three]) (by rw [hct, cos_two_pi_div_three])
    · right
      constructor
      · exact eq_of_sin_eq_of_cos_eq_of_mem hl1 hs ⟨by linarith, by linarith⟩
          (by rw [h, sin_neg_pi_div_three]) (by rw [hcs, cos_neg_pi_div_three])
      · exact eq_of_sin_eq_of_cos_eq_of_mem hl2 ht ⟨by linarith, by linarith⟩
          (by rw [← hsin, h, sin_four_pi_div_three]) (by rw [hct, cos_four_pi_div_three])
  · rintro ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨he, by rw [Real.sin_pi_div_three, sin_two_pi_div_three], Real.cos_pi_div_three,
        cos_two_pi_div_three⟩
    · exact ⟨he, by rw [sin_neg_pi_div_three, sin_four_pi_div_three], cos_neg_pi_div_three,
        cos_four_pi_div_three⟩

/-- At the upper crossing the finger passes over exactly if `o₁` is true. -/
theorem bigonDiagram_isOver_one_upper :
    (bigonDiagram true o₁ o₂).IsOver 1 (2 * Real.pi / 3) ↔ o₁ = true := by
  rw [bigonDiagram_isOver_one_iff, bigonHeight_pos_iff_upper o₁ o₂ sin_two_pi_div_three]
  exact ⟨fun h => h.2.2, fun h => ⟨rfl, cos_two_pi_div_three, h⟩⟩

/-- At the lower crossing the finger passes over exactly if `o₂` is true. -/
theorem bigonDiagram_isOver_one_lower :
    (bigonDiagram true o₁ o₂).IsOver 1 (4 * Real.pi / 3) ↔ o₂ = true := by
  rw [bigonDiagram_isOver_one_iff, bigonHeight_pos_iff_lower o₁ o₂ sin_four_pi_div_three]
  exact ⟨fun h => h.2.2, fun h => ⟨rfl, cos_four_pi_div_three, h⟩⟩

/-- At the upper crossing the first circle passes over exactly if `o₁` is false. -/
theorem bigonDiagram_isOver_zero_upper :
    (bigonDiagram true o₁ o₂).IsOver 0 (Real.pi / 3) ↔ o₁ = false := by
  rw [bigonDiagram_isOver_zero_iff, bigonHeight_neg_iff_upper o₁ o₂ Real.sin_pi_div_three]
  exact ⟨fun h => h.2.2, fun h => ⟨rfl, Real.cos_pi_div_three, h⟩⟩

/-- At the lower crossing the first circle passes over exactly if `o₂` is false. -/
theorem bigonDiagram_isOver_zero_lower :
    (bigonDiagram true o₁ o₂).IsOver 0 (-(Real.pi / 3)) ↔ o₂ = false := by
  rw [bigonDiagram_isOver_zero_iff, bigonHeight_neg_iff_lower o₁ o₂ sin_neg_pi_div_three]
  exact ⟨fun h => h.2.2, fun h => ⟨rfl, cos_neg_pi_div_three, h⟩⟩

end

/-! ### Tangents, crossings and writhe -/

section

variable (e o₁ o₂ : Bool)

/-- The velocity of the first circle. -/
theorem deriv_bigonDiagram_zero (s : ℝ) :
    deriv (bigonDiagram e o₁ o₂ 0) s = !₂[-Real.sin s, Real.cos s] :=
  deriv_bigonCurve_zero e s

/-- The velocity of the first circle at the upper crossing. -/
theorem deriv_bigonDiagram_zero_upper :
    deriv (bigonDiagram e o₁ o₂ 0) (Real.pi / 3) = !₂[-(Real.sqrt 3 / 2), 1 / 2] := by
  rw [deriv_bigonDiagram_zero, Real.sin_pi_div_three, Real.cos_pi_div_three]

/-- The velocity of the first circle at the lower crossing. -/
theorem deriv_bigonDiagram_zero_lower :
    deriv (bigonDiagram e o₁ o₂ 0) (-(Real.pi / 3)) = !₂[Real.sqrt 3 / 2, 1 / 2] := by
  rw [deriv_bigonDiagram_zero, sin_neg_pi_div_three, cos_neg_pi_div_three, neg_neg]

/-- The velocity of the finger at the upper crossing. -/
theorem deriv_bigonDiagram_one_upper :
    deriv (bigonDiagram true o₁ o₂ 1) (2 * Real.pi / 3) = !₂[-(Real.sqrt 3 / 2), -1 / 2] := by
  have h := deriv_bigonCurve_one true (t := 2 * Real.pi / 3)
    (Or.inr (Or.inr (by rw [cos_two_pi_div_three]; norm_num)))
  rw [sin_two_pi_div_three, cos_two_pi_div_three] at h
  exact h

/-- The velocity of the finger at the lower crossing. -/
theorem deriv_bigonDiagram_one_lower :
    deriv (bigonDiagram true o₁ o₂ 1) (4 * Real.pi / 3) = !₂[Real.sqrt 3 / 2, -1 / 2] := by
  have h := deriv_bigonCurve_one true (t := 4 * Real.pi / 3)
    (Or.inr (Or.inr (by rw [cos_four_pi_div_three]; norm_num)))
  rw [sin_four_pi_div_three, cos_four_pi_div_three, neg_neg] at h
  exact h

/-- The determinant of the velocities of the finger and of the first circle at the upper crossing
is negative. -/
theorem planeDet_deriv_bigonDiagram_upper :
    planeDet (deriv (bigonDiagram true o₁ o₂ 1) (2 * Real.pi / 3))
      (deriv (bigonDiagram true o₁ o₂ 0) (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
  rw [deriv_bigonDiagram_one_upper, deriv_bigonDiagram_zero_upper, planeDet_mk]
  ring

/-- The determinant of the velocities of the finger and of the first circle at the lower crossing
is positive. -/
theorem planeDet_deriv_bigonDiagram_lower :
    planeDet (deriv (bigonDiagram true o₁ o₂ 1) (4 * Real.pi / 3))
      (deriv (bigonDiagram true o₁ o₂ 0) (-(Real.pi / 3))) = Real.sqrt 3 / 2 := by
  rw [deriv_bigonDiagram_one_lower, deriv_bigonDiagram_zero_lower, planeDet_mk]
  ring

/-- The upper crossing, as a point of the first circle. -/
theorem bigonDiagram_zero_upper :
    bigonDiagram e o₁ o₂ 0 (Real.pi / 3) = !₂[1 / 2, Real.sqrt 3 / 2] := by
  rw [bigonDiagram_zero_apply, Real.cos_pi_div_three, Real.sin_pi_div_three]

/-- The lower crossing, as a point of the first circle. -/
theorem bigonDiagram_zero_lower :
    bigonDiagram e o₁ o₂ 0 (-(Real.pi / 3)) = !₂[1 / 2, -(Real.sqrt 3 / 2)] := by
  rw [bigonDiagram_zero_apply, cos_neg_pi_div_three, sin_neg_pi_div_three]

/-- The upper crossing, as a point of the finger. -/
theorem bigonDiagram_one_upper :
    bigonDiagram true o₁ o₂ 1 (2 * Real.pi / 3) = !₂[1 / 2, Real.sqrt 3 / 2] := by
  rw [bigonDiagram_one_apply, fingerX_true_of_le (by rw [cos_two_pi_div_three]; norm_num),
    cos_two_pi_div_three, sin_two_pi_div_three]
  norm_num

/-- The lower crossing, as a point of the finger. -/
theorem bigonDiagram_one_lower :
    bigonDiagram true o₁ o₂ 1 (4 * Real.pi / 3) = !₂[1 / 2, -(Real.sqrt 3 / 2)] := by
  rw [bigonDiagram_one_apply, fingerX_true_of_le (by rw [cos_four_pi_div_three]; norm_num),
    cos_four_pi_div_three, sin_four_pi_div_three]
  norm_num

/-- The crossings of the diagram with the finger: the points `(1/2, √3/2)` and `(1/2, -√3/2)`. -/
theorem crossings_bigonDiagram_true :
    (bigonDiagram true o₁ o₂).crossings =
      {!₂[1 / 2, Real.sqrt 3 / 2], !₂[1 / 2, -(Real.sqrt 3 / 2)]} := by
  have hne : ¬ SameParam (0 : Fin 2) 1 (Real.pi / 3) (2 * Real.pi / 3) := fun h =>
    absurd h.1 (by decide)
  have hne' : ¬ SameParam (0 : Fin 2) 1 (-(Real.pi / 3)) (4 * Real.pi / 3) := fun h =>
    absurd h.1 (by decide)
  ext p
  constructor
  · rintro ⟨i, j, s, t, rfl, h, hne⟩
    have h' : bigonCurve true i s = bigonCurve true j t := h.symm
    obtain ⟨-, hs, ⟨rfl, rfl, hcs, hct⟩ | ⟨rfl, rfl, hcs, hct⟩⟩ := bigonCurve_crossing h' hne
    · rw [bigonDiagram_zero_apply, hcs]
      rcases sin_eq_of_cos_sq_eq (t := s) (by rw [hcs]; norm_num) with h0 | h0
      · rw [h0]
        exact Or.inl rfl
      · rw [h0]
        exact Or.inr rfl
    · rw [bigonDiagram_one_apply, fingerX_true_of_le (by rw [hcs]; norm_num), hcs]
      rcases sin_eq_of_cos_sq_eq (t := s) (by rw [hcs]; norm_num) with h0 | h0
      · rw [h0]
        exact Or.inl (by norm_num)
      · rw [h0]
        exact Or.inr (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨0, 1, Real.pi / 3, 2 * Real.pi / 3, bigonDiagram_zero_upper true o₁ o₂,
        bigonDiagram_one_upper o₁ o₂, hne⟩
    · exact ⟨0, 1, -(Real.pi / 3), 4 * Real.pi / 3, bigonDiagram_zero_lower true o₁ o₂,
        bigonDiagram_one_lower o₁ o₂, hne'⟩

/-- The diagram without the finger has no crossing. -/
theorem crossings_bigonDiagram_false : (bigonDiagram false o₁ o₂).crossings = ∅ := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, rfl, h, hne⟩
    have h' : bigonCurve false i s = bigonCurve false j t := h.symm
    exact absurd (bigonCurve_crossing h' hne).1 (by decide)
  · intro h
    exact absurd h (Set.notMem_empty p)

/-- The two crossings are different points. -/
theorem bigon_points_ne :
    (!₂[1 / 2, Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1 / 2, -(Real.sqrt 3 / 2)] := by
  intro h
  have h1 : Real.sqrt 3 / 2 = -(Real.sqrt 3 / 2) :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  linarith [sqrt_three_pos]

/-- The diagram with the finger has crossing number two. -/
theorem crossingNumber_bigonDiagram_true : (bigonDiagram true o₁ o₂).crossingNumber = 2 := by
  rw [PlaneDiagram.crossingNumber, crossings_bigonDiagram_true, Set.ncard_pair bigon_points_ne]

/-- The diagram without the finger has crossing number zero. -/
theorem crossingNumber_bigonDiagram_false : (bigonDiagram false o₁ o₂).crossingNumber = 0 := by
  rw [PlaneDiagram.crossingNumber, crossings_bigonDiagram_false, Set.ncard_empty]

/-- The sign of the upper crossing: negative exactly if the finger passes over. -/
theorem localWrithe_bigonDiagram_upper :
    (bigonDiagram true o₁ o₂).localWrithe !₂[1 / 2, Real.sqrt 3 / 2] =
      bif o₁ then -1 else 1 := by
  have h3 := sqrt_three_pos
  have he : bigonDiagram true o₁ o₂ 1 (2 * Real.pi / 3) =
      bigonDiagram true o₁ o₂ 0 (Real.pi / 3) := by
    rw [bigonDiagram_one_upper, bigonDiagram_zero_upper]
  rcases Bool.eq_false_or_eq_true o₁ with ho | ho
  · have h1 := (bigonDiagram_isOver_one_upper o₁ o₂).2 ho
    have h2 : ¬ (bigonDiagram true o₁ o₂).IsOver 0 (Real.pi / 3) := by
      rw [bigonDiagram_isOver_zero_upper, ho]
      decide
    have key := (bigonDiagram true o₁ o₂).localWrithe_eq_neg_one he h1 h2
      (by rw [planeDet_deriv_bigonDiagram_upper]; linarith)
    rw [bigonDiagram_one_upper] at key
    rw [key, ho]
    rfl
  · have h1 := (bigonDiagram_isOver_zero_upper o₁ o₂).2 ho
    have h2 : ¬ (bigonDiagram true o₁ o₂).IsOver 1 (2 * Real.pi / 3) := by
      rw [bigonDiagram_isOver_one_upper, ho]
      decide
    have key := (bigonDiagram true o₁ o₂).localWrithe_eq_one he.symm h1 h2
      (by rw [planeDet_swap, planeDet_deriv_bigonDiagram_upper]; linarith)
    rw [bigonDiagram_zero_upper] at key
    rw [key, ho]
    rfl

/-- The sign of the lower crossing: positive exactly if the finger passes over. -/
theorem localWrithe_bigonDiagram_lower :
    (bigonDiagram true o₁ o₂).localWrithe !₂[1 / 2, -(Real.sqrt 3 / 2)] =
      bif o₂ then 1 else -1 := by
  have h3 := sqrt_three_pos
  have he : bigonDiagram true o₁ o₂ 1 (4 * Real.pi / 3) =
      bigonDiagram true o₁ o₂ 0 (-(Real.pi / 3)) := by
    rw [bigonDiagram_one_lower, bigonDiagram_zero_lower]
  rcases Bool.eq_false_or_eq_true o₂ with ho | ho
  · have h1 := (bigonDiagram_isOver_one_lower o₁ o₂).2 ho
    have h2 : ¬ (bigonDiagram true o₁ o₂).IsOver 0 (-(Real.pi / 3)) := by
      rw [bigonDiagram_isOver_zero_lower, ho]
      decide
    have key := (bigonDiagram true o₁ o₂).localWrithe_eq_one he h1 h2
      (by rw [planeDet_deriv_bigonDiagram_lower]; linarith)
    rw [bigonDiagram_one_lower] at key
    rw [key, ho]
    rfl
  · have h1 := (bigonDiagram_isOver_zero_lower o₁ o₂).2 ho
    have h2 : ¬ (bigonDiagram true o₁ o₂).IsOver 1 (4 * Real.pi / 3) := by
      rw [bigonDiagram_isOver_one_lower, ho]
      decide
    have key := (bigonDiagram true o₁ o₂).localWrithe_eq_neg_one he.symm h1 h2
      (by rw [planeDet_swap, planeDet_deriv_bigonDiagram_lower]; linarith)
    rw [bigonDiagram_zero_lower] at key
    rw [key, ho]
    rfl

/-- The writhe of the diagram with the finger: zero exactly if the finger passes over the first
circle at both crossings or under it at both. -/
theorem writhe_bigonDiagram_true :
    (bigonDiagram true o₁ o₂).writhe = (bif o₁ then -1 else 1) + bif o₂ then 1 else -1 := by
  rw [PlaneDiagram.writhe, crossings_bigonDiagram_true, finsum_mem_pair bigon_points_ne,
    localWrithe_bigonDiagram_upper, localWrithe_bigonDiagram_lower]

/-- The diagram without the finger has writhe zero. -/
theorem writhe_bigonDiagram_false : (bigonDiagram false o₁ o₂).writhe = 0 := by
  rw [PlaneDiagram.writhe, crossings_bigonDiagram_false, finsum_mem_empty]

end

end Witness

end Diagram
