/-
A curl inside a disc, beside an arc of a circle.
-/
import Canon.Lemmas.Diagram.KinkSmoothing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A disc that swallows a curl

The figure-eight curve is stretched to the right by `(x, y) ↦ (x + x² / 4, y)`, and a circle is
put above it.  A disc about the crossing then holds the whole left lobe and a piece of the circle,
so it meets the diagram in two arcs, only one of which runs through the crossing, through it twice.
The stretched right loop with the same circle agrees with the diagram outside the disc.

* `Diagram.CurlBesideCircle.diagram`, `loops`: the diagram and the diagram without the left lobe.
* `Diagram.CurlBesideCircle.radius`: the radius of the disc.
-/

noncomputable section

namespace Diagram

namespace CurlBesideCircle

open scoped ContDiff

open Set PlaneDiagram KinkSmoothing

/-- The stretching of the plane to the right. -/
def stretch (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 + p 0 ^ 2 / 4, p 1]

/-- The derivative of the stretching at `p`, applied to `v`. -/
def stretchDeriv (p v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 + p 0 / 2) * v 0, v 1]

/-- The chain rule for the stretching. -/
theorem hasDerivAt_stretch {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun x => stretch (γ x)) (stretchDeriv (γ t) v) t := by
  rw [Knot.hasDerivAt_euclidean_iff] at h ⊢
  intro c
  fin_cases c
  · show HasDerivAt (fun x => γ x 0 + γ x 0 ^ 2 / 4) ((1 + γ t 0 / 2) * v 0) t
    refine ((h 0).add (((h 0).pow 2).div_const 4)).congr_deriv ?_
    push_cast
    ring
  · exact h 1

/-- The derivative of a stretched smooth curve. -/
theorem deriv_stretch {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun x => stretch (γ x)) t = stretchDeriv (γ t) (deriv γ t) :=
  (hasDerivAt_stretch ((h.differentiable (by simp)) t).hasDerivAt).deriv

/-- A stretched smooth curve is smooth. -/
theorem contDiff_stretch {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun x => stretch (γ x) := by
  rw [contDiff_euclidean] at h ⊢
  intro c
  fin_cases c
  · exact (h 0).add (((h 0).pow 2).div_const 4)
  · exact h 1

/-- The stretching keeps a curve immersed where it is to the right of `-2`. -/
theorem stretchDeriv_ne_zero {p v : EuclideanSpace ℝ (Fin 2)} (hp : -1 ≤ p 0) (hv : v ≠ 0) :
    stretchDeriv p v ≠ 0 := by
  intro h
  have h0 : (1 + p 0 / 2) * v 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : v 1 = 0 := congrFun (congrArg WithLp.ofLp h) 1
  refine hv ?_
  ext c
  fin_cases c
  · exact (mul_eq_zero.1 h0).resolve_left (by linarith)
  · exact h1

/-- The stretching is injective to the right of `-1`. -/
theorem stretch_injective {p q : EuclideanSpace ℝ (Fin 2)} (hp : -1 ≤ p 0) (hq : -1 ≤ q 0)
    (h : stretch p = stretch q) : p = q := by
  have h0 : p 0 + p 0 ^ 2 / 4 = q 0 + q 0 ^ 2 / 4 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : p 1 = q 1 := congrFun (congrArg WithLp.ofLp h) 1
  ext c
  fin_cases c
  · have : (p 0 - q 0) * (1 + (p 0 + q 0) / 4) = 0 := by linear_combination h0
    show p 0 = q 0
    linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
  · exact h1

/-- The circle of radius `11 / 5` about `(0, 3)`. -/
def upperCircle (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[11 / 5 * Real.cos u, 3 + 11 / 5 * Real.sin u]

/-- The circle is smooth. -/
theorem contDiff_upperCircle : ContDiff ℝ ∞ upperCircle := by
  rw [contDiff_euclidean]
  intro c
  fin_cases c
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_sin)

/-- The circle is closed. -/
theorem periodic_upperCircle : Function.Periodic upperCircle (2 * Real.pi) := fun u => by
  simp only [upperCircle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The circle is immersed. -/
theorem deriv_upperCircle_ne_zero (u : ℝ) : deriv upperCircle u ≠ 0 := by
  intro h0
  have hd := ((contDiff_upperCircle).differentiable (by simp) u).hasDerivAt
  rw [h0, Knot.hasDerivAt_euclidean_iff] at hd
  have h1 := (hd 0).unique ((Real.hasDerivAt_cos u).const_mul (11 / 5 : ℝ))
  have h2 := (hd 1).unique (((Real.hasDerivAt_sin u).const_mul (11 / 5 : ℝ)).const_add 3)
  have := Real.sin_sq_add_cos_sq u
  simp at h1 h2
  rw [h1, h2] at this
  norm_num at this

/-- The circle is simple. -/
theorem upperCircle_injective {s t : ℝ} (h : upperCircle s = upperCircle t) :
    ∃ n : ℤ, s - t = n * (2 * Real.pi) := by
  have h0 : 11 / 5 * Real.cos s = 11 / 5 * Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 3 + 11 / 5 * Real.sin s = 3 + 11 / 5 * Real.sin t :=
    congrFun (congrArg WithLp.ofLp h) 1
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)

/-- The circle stays above the height `1 / 2`. -/
theorem upperCircle_ne (s : ℝ) {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ≤ 1 / 2) :
    upperCircle s ≠ q := by
  rintro rfl
  have h : 3 + 11 / 5 * Real.sin s ≤ 1 / 2 := hq
  linarith [Real.neg_one_le_sin s]

/-- A stretched point of the figure-eight curve is at most `1 / 2` high. -/
theorem stretch_kinkCurve_one_le (t : ℝ) : stretch (kinkCurve t) 1 ≤ 1 / 2 := by
  show Real.sin t * Real.cos t ≤ 1 / 2
  nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t - Real.cos t)]

/-- A stretched point of the right loop is at most `1 / 2` high. -/
theorem stretch_loopCurve_one_le (u : ℝ) : stretch (loopCurve 0 u) 1 ≤ 1 / 2 := by
  show Real.sin u / 2 ≤ 1 / 2
  linarith [Real.sin_le_one u]

/-- The figure-eight curve stays to the right of `-1`. -/
theorem neg_one_le_kinkCurve_zero (t : ℝ) : -1 ≤ kinkCurve t 0 := by
  rw [kinkCurve_apply_zero]
  exact Real.neg_one_le_sin t

/-- The right loop stays to the right of `0`. -/
theorem loopCurve_zero_nonneg (u : ℝ) : 0 ≤ loopCurve 0 u 0 := by
  simp [loopCurve_apply_zero, loopSide]

/-- The curves of the diagram. -/
def curve (i : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![fun t => stretch (kinkCurve t), upperCircle] i

/-- Two curves of the diagram meet only where the figure-eight curve crosses itself. -/
theorem eq_zero_of_curve_eq {i j : Fin 2} {s t : ℝ} (h : curve i s = curve j t)
    (hne : ¬ SameParam i j s t) :
    i = 0 ∧ j = 0 ∧ kinkCurve s = kinkCurve t ∧ ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  fin_cases i <;> fin_cases j <;> simp only [curve] at h
  · exact ⟨rfl, rfl, stretch_injective (neg_one_le_kinkCurve_zero s)
      (neg_one_le_kinkCurve_zero t) h, fun hk => hne ⟨rfl, hk⟩⟩
  · exact absurd h.symm (upperCircle_ne t (stretch_kinkCurve_one_le s))
  · exact absurd h (upperCircle_ne s (stretch_kinkCurve_one_le t))
  · exact absurd ⟨rfl, upperCircle_injective h⟩ hne

/-- The stretched figure-eight curve with the circle above it. -/
def diagram : PlaneDiagram 2 where
  toFun := curve
  contDiff' i := by
    fin_cases i
    · exact contDiff_stretch contDiff_kinkCurve
    · exact contDiff_upperCircle
  periodic' i := by
    fin_cases i
    · exact fun t => congrArg stretch (periodic_kinkCurve t)
    · exact periodic_upperCircle
  deriv_ne_zero' i := by
    fin_cases i
    · intro t
      show deriv (fun x => stretch (kinkCurve x)) t ≠ 0
      rw [deriv_stretch contDiff_kinkCurve]
      exact stretchDeriv_ne_zero (neg_one_le_kinkCurve_zero t) (deriv_kinkCurve_ne_zero t)
    · exact deriv_upperCircle_ne_zero
  transversal' i j s t h hne := by
    obtain ⟨rfl, rfl, he, hk⟩ := eq_zero_of_curve_eq h hne
    show LinearIndependent ℝ ![deriv (fun x => stretch (kinkCurve x)) s,
      deriv (fun x => stretch (kinkCurve x)) t]
    obtain ⟨hs, ht, -, -⟩ := kinkCurve_double_point he hk
    have hid : ∀ p v : EuclideanSpace ℝ (Fin 2), p 0 = 0 → stretchDeriv p v = v := fun p v hp => by
      ext c
      fin_cases c <;> simp [stretchDeriv, hp]
    rw [deriv_stretch contDiff_kinkCurve, deriv_stretch contDiff_kinkCurve,
      hid _ _ (by rw [kinkCurve_apply_zero, hs]), hid _ _ (by rw [kinkCurve_apply_zero, ht])]
    exact Example.kinkPlane.transversal (i := 0) (j := 0) he fun hp => hk hp.2
  no_triple' i j k s t u h h' := by
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := not_or.1 hcon |>.imp_right not_or.1
    obtain ⟨rfl, rfl, he, hk⟩ := eq_zero_of_curve_eq h h1
    obtain ⟨-, rfl, he', hk'⟩ := eq_zero_of_curve_eq h' h2
    rcases Example.kinkPlane.no_triple (i := 0) (j := 0) (k := 0) he he' with e | e | e
    · exact hk e.2
    · exact hk' e.2
    · exact h3 ⟨rfl, e.2⟩
  IsOver i t := i = 0 ∧ Real.cos t = 1
  isOver_periodic' i t := by rw [Real.cos_add_two_pi]
  isOver_crossing' i s := by
    rintro ⟨rfl, hc⟩
    obtain ⟨j, t, he, hne⟩ :=
      Example.kinkPlane.isOver_crossing ((Example.kinkPlane_isOver_iff 0 s).2 hc)
    exact ⟨0, t, congrArg stretch he, fun hp => hne ⟨Subsingleton.elim _ _, hp.2⟩⟩
  isOver_xor' i j s t h hne := by
    obtain ⟨rfl, rfl, he, hk⟩ := eq_zero_of_curve_eq h hne
    have := Example.kinkPlane.isOver_xor (i := 0) (j := 0) he fun hp => hk hp.2
    simpa [Example.kinkPlane_isOver_iff] using this

/-- The first curve of the diagram. -/
theorem diagram_apply_zero (t : ℝ) : diagram 0 t = stretch (kinkCurve t) := rfl

/-- The second curve of the diagram. -/
theorem diagram_apply_one (t : ℝ) : diagram 1 t = upperCircle t := rfl

/-- The stretching fixes the origin. -/
theorem stretch_zero : stretch 0 = 0 := by
  ext c
  fin_cases c <;> simp [stretch]

/-- The only crossing is the origin. -/
theorem crossings_diagram : diagram.crossings = {0} := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    obtain ⟨rfl, rfl, he, hk⟩ := eq_zero_of_curve_eq (h1.trans h2.symm) hne
    obtain ⟨hs, -, -, -⟩ := kinkCurve_double_point he hk
    rw [mem_singleton_iff, ← h1, diagram_apply_zero, (kinkCurve_eq_zero_iff s).2 hs, stretch_zero]
  · rintro rfl
    refine ⟨0, 0, 0, Real.pi, ?_, ?_, fun h => Example.not_sameParam_zero_pi 0 0 ⟨rfl, h.2⟩⟩
    · rw [diagram_apply_zero, (kinkCurve_eq_zero_iff 0).2 Real.sin_zero, stretch_zero]
    · rw [diagram_apply_zero, (kinkCurve_eq_zero_iff _).2 Real.sin_pi, stretch_zero]

/-- The curves of the diagram without the left lobe. -/
def loop (i : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![fun t => stretch (loopCurve 0 t), upperCircle] i

/-- They are simple and disjoint. -/
theorem sameParam_of_loop_eq {i j : Fin 2} {s t : ℝ} (h : loop i s = loop j t) :
    SameParam i j s t := by
  fin_cases i <;> fin_cases j <;> simp only [loop] at h
  · exact ⟨rfl, (sameParam_of_loopCurve_eq (stretch_injective
      (by linarith [loopCurve_zero_nonneg s]) (by linarith [loopCurve_zero_nonneg t]) h)).2⟩
  · exact absurd h.symm (upperCircle_ne t (stretch_loopCurve_one_le s))
  · exact absurd h (upperCircle_ne s (stretch_loopCurve_one_le t))
  · exact ⟨rfl, upperCircle_injective h⟩

/-- The stretched right loop with the circle above it. -/
def loops : PlaneDiagram 2 :=
  ofDisjoint loop
    (fun i => by
      fin_cases i
      · exact contDiff_stretch (contDiff_loopCurve 0)
      · exact contDiff_upperCircle)
    (fun i => by
      fin_cases i
      · exact fun t => congrArg stretch (periodic_loopCurve 0 t)
      · exact periodic_upperCircle)
    (fun i => by
      fin_cases i
      · intro t
        show deriv (fun x => stretch (loopCurve 0 x)) t ≠ 0
        rw [deriv_stretch (contDiff_loopCurve 0)]
        exact stretchDeriv_ne_zero (by linarith [loopCurve_zero_nonneg t])
          (deriv_loopCurve_ne_zero 0 t)
      · exact deriv_upperCircle_ne_zero)
    fun _ _ _ _ h => sameParam_of_loop_eq h

/-- The first curve without the lobe. -/
theorem loops_apply_zero (t : ℝ) : loops 0 t = stretch (loopCurve 0 t) := rfl

/-- The second curve without the lobe. -/
theorem loops_apply_one (t : ℝ) : loops 1 t = upperCircle t := rfl

/-- It has no crossing. -/
theorem crossings_loops : loops.crossings = ∅ := crossings_ofDisjoint ..

/-- The square of the radius of the disc. -/
def radiusSq : ℝ := 49 / 64 + √2 / 8

/-- The radius of the disc. -/
def radius : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ => √radiusSq

/-- Bounds on the square of the radius. -/
theorem radiusSq_bounds : 15 / 16 < radiusSq ∧ radiusSq < 24 / 25 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg (2 : ℝ)
  unfold radiusSq
  constructor <;> nlinarith

/-- The radius is positive. -/
theorem radius_pos (p : EuclideanSpace ℝ (Fin 2)) : 0 < radius p :=
  Real.sqrt_pos.2 (by linarith [radiusSq_bounds.1])

/-- The disc about the crossing. -/
theorem mem_disc_iff (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ Metric.closedBall 0 (radius 0) ↔ x 0 ^ 2 + x 1 ^ 2 ≤ radiusSq) ∧
      (x ∈ Metric.ball 0 (radius 0) ↔ x 0 ^ 2 + x 1 ^ 2 < radiusSq) := by
  rw [mem_closedBall_zero_iff, mem_ball_zero_iff, radius, ← plane_norm_sq]
  exact ⟨Real.le_sqrt (norm_nonneg x) (by linarith [radiusSq_bounds.1]),
    Real.lt_sqrt (norm_nonneg x)⟩

/-- The squared distance from the crossing of the stretched point with abscissa `s`. -/
def quartic (s : ℝ) : ℝ := (s + s ^ 2 / 4) ^ 2 + s ^ 2 * (1 - s ^ 2)

/-- The value at `√2 / 2`. -/
theorem quartic_sqrt : quartic (√2 / 2) = radiusSq := by
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√2 : ℝ) ^ 3 = 2 * √2 := by rw [pow_succ, h]
  have h4 : (√2 : ℝ) ^ 4 = 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h]; norm_num
  unfold quartic radiusSq
  ring_nf
  rw [h, h3, h4]
  ring

/-- The distance grows to the right of the crossing. -/
theorem strictMonoOn_quartic : StrictMonoOn quartic (Icc 0 1) := by
  intro s hs t ht hst
  have hb : 0 < (t + s) * (2 - 15 / 16 * (t ^ 2 + s ^ 2)) + (t ^ 2 + t * s + s ^ 2) / 2 := by
    have h1 : 0 < 2 - 15 / 16 * (t ^ 2 + s ^ 2) := by nlinarith [hs.1, hs.2, ht.1, ht.2]
    have h2 : 0 < t + s := by linarith [hs.1]
    nlinarith [mul_pos h2 h1, mul_nonneg ht.1 hs.1]
  have := mul_pos (sub_pos.2 hst) hb
  unfold quartic
  nlinarith

/-- The left lobe is inside the disc, and the right one up to the abscissa `√2 / 2`. -/
theorem quartic_le_iff {s : ℝ} (h0 : -1 ≤ s) (h1 : s ≤ 1) :
    (quartic s ≤ radiusSq ↔ s ≤ √2 / 2) ∧ (quartic s < radiusSq ↔ s < √2 / 2) := by
  have hc : √2 / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  rcases le_or_gt 0 s with hs | hs
  · rw [← quartic_sqrt]
    exact ⟨strictMonoOn_quartic.le_iff_le ⟨hs, h1⟩ hc,
      strictMonoOn_quartic.lt_iff_lt ⟨hs, h1⟩ hc⟩
  · have hq : quartic s ≤ 3 / 4 := by
      unfold quartic
      nlinarith [sq_nonneg (s + 7 / 8), sq_nonneg (s + 1), mul_nonneg (neg_nonneg.2 hs.le)
        (sub_nonneg.2 (show -s ≤ 1 by linarith)), sq_nonneg (s * (s + 7 / 8)),
        sq_nonneg (s ^ 2 - 3 / 4), sq_nonneg s]
    have hr := radiusSq_bounds.1
    exact ⟨iff_of_true (by linarith) (by linarith [hc.1]),
      iff_of_true (by linarith) (by linarith [hc.1])⟩

/-- The parameters whose cosine is at least, and above, that of a given angle. -/
theorem cos_le_cos_iff {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ Real.pi) (x : ℝ) :
    (Real.cos α ≤ Real.cos x ↔ ∃ n : ℤ, x + n * (2 * Real.pi) ∈ Icc (-α) α) ∧
      (Real.cos α < Real.cos x ↔ ∃ n : ℤ, x + n * (2 * Real.pi) ∈ Ioo (-α) α) := by
  have key : ∀ y, -Real.pi ≤ y → y ≤ Real.pi →
      (Real.cos α ≤ Real.cos y ↔ |y| ≤ α) ∧ (Real.cos α < Real.cos y ↔ |y| < α) := by
    intro y hy hy'
    rw [← Real.cos_abs y]
    have ha : |y| ∈ Icc (0 : ℝ) Real.pi := ⟨abs_nonneg y, abs_le.2 ⟨hy, hy'⟩⟩
    exact ⟨Real.strictAntiOn_cos.le_iff_ge ⟨h0, h1⟩ ha,
      Real.strictAntiOn_cos.lt_iff_gt ⟨h0, h1⟩ ha⟩
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x (-Real.pi)
  rw [zsmul_eq_mul] at hn
  have hk := key _ hn.1 (by linarith [hn.2])
  rw [Real.cos_add_int_mul_two_pi] at hk
  constructor
  · refine ⟨fun h => ⟨n, abs_le.1 (hk.1.1 h)⟩, fun ⟨m, hm⟩ => ?_⟩
    rw [← Real.cos_add_int_mul_two_pi x m]
    exact (key _ (by linarith [hm.1]) (by linarith [hm.2])).1.2 (abs_le.2 hm)
  · refine ⟨fun h => ⟨n, abs_lt.1 (hk.2.1 h)⟩, fun ⟨m, hm⟩ => ?_⟩
    rw [← Real.cos_add_int_mul_two_pi x m]
    exact (key _ (by linarith [hm.1]) (by linarith [hm.2])).2.2 (abs_lt.2 hm)

/-- The angle at which the circle cuts the boundary of the disc, measured from its lowest point. -/
def cutAngle : ℝ := Real.arccos ((346 / 25 - radiusSq) / (66 / 5))

/-- The cosine of that angle. -/
theorem cos_cutAngle : Real.cos cutAngle = (346 / 25 - radiusSq) / (66 / 5) := by
  have h := radiusSq_bounds
  exact Real.cos_arccos (by linarith [h.2]) (by linarith [h.1])

/-- That angle is an acute angle. -/
theorem cutAngle_mem : 0 < cutAngle ∧ cutAngle < Real.pi / 2 := by
  have h := radiusSq_bounds
  constructor
  · exact Real.arccos_pos.2 (by linarith [h.1])
  · exact Real.arccos_lt_pi_div_two.2 (by linarith [h.2])

/-- The parameters at which the stretched figure-eight curve is in the disc. -/
theorem diagram_zero_mem_iff (u : ℝ) :
    (diagram 0 u ∈ Metric.closedBall 0 (radius 0) ↔
        ∃ n : ℤ, u + n * (2 * Real.pi) ∈ Icc (-(5 * Real.pi / 4)) (Real.pi / 4)) ∧
      (diagram 0 u ∈ Metric.ball 0 (radius 0) ↔
        ∃ n : ℤ, u + n * (2 * Real.pi) ∈ Ioo (-(5 * Real.pi / 4)) (Real.pi / 4)) := by
  have hpi := Real.pi_pos
  have hq : diagram 0 u 0 ^ 2 + diagram 0 u 1 ^ 2 = quartic (Real.sin u) := by
    show (kinkCurve u 0 + kinkCurve u 0 ^ 2 / 4) ^ 2 + kinkCurve u 1 ^ 2 = _
    rw [kinkCurve_apply_zero, kinkCurve_apply_one, quartic, mul_pow, Real.cos_sq']
  have hc : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hs : Real.cos (u + Real.pi / 2) = -Real.sin u := Real.cos_add_pi_div_two u
  have hiff := cos_le_cos_iff (α := 3 * Real.pi / 4) (by linarith) (by linarith) (u + Real.pi / 2)
  rw [hc, hs, neg_le_neg_iff, neg_lt_neg_iff] at hiff
  have hql := quartic_le_iff (Real.neg_one_le_sin u) (Real.sin_le_one u)
  rw [(mem_disc_iff _).1, (mem_disc_iff _).2, hq, hql.1, hql.2, hiff.1, hiff.2]
  constructor <;> refine exists_congr fun n => ?_ <;> constructor <;>
    intro h <;> constructor <;> linarith [h.1, h.2]

/-- The parameters at which the circle is in the disc. -/
theorem upperCircle_mem_iff (u : ℝ) :
    (upperCircle u ∈ Metric.closedBall 0 (radius 0) ↔ ∃ n : ℤ, u + n * (2 * Real.pi) ∈
        Icc (-(Real.pi / 2) - cutAngle) (-(Real.pi / 2) + cutAngle)) ∧
      (upperCircle u ∈ Metric.ball 0 (radius 0) ↔ ∃ n : ℤ, u + n * (2 * Real.pi) ∈
        Ioo (-(Real.pi / 2) - cutAngle) (-(Real.pi / 2) + cutAngle)) := by
  have hq : upperCircle u 0 ^ 2 + upperCircle u 1 ^ 2 = 346 / 25 + 66 / 5 * Real.sin u := by
    show (11 / 5 * Real.cos u) ^ 2 + (3 + 11 / 5 * Real.sin u) ^ 2 = _
    rw [mul_pow, Real.cos_sq']
    ring
  have hiff := cos_le_cos_iff cutAngle_mem.1.le
    (by linarith [cutAngle_mem.2, Real.pi_pos]) (u + Real.pi / 2)
  rw [cos_cutAngle, Real.cos_add_pi_div_two] at hiff
  rw [(mem_disc_iff _).1, (mem_disc_iff _).2, hq]
  constructor
  · refine Iff.trans ?_ (hiff.1.trans (exists_congr fun n => ?_))
    · rw [div_le_iff₀ (by norm_num)]
      constructor <;> intro <;> linarith
    · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · refine Iff.trans ?_ (hiff.2.trans (exists_congr fun n => ?_))
    · rw [div_lt_iff₀ (by norm_num)]
      constructor <;> intro <;> linarith
    · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The parameters at which the stretched right loop is in the disc. -/
theorem loops_zero_mem_iff (u : ℝ) :
    (loops 0 u ∈ Metric.closedBall 0 (radius 0) ↔ 0 ≤ Real.cos u) ∧
      (loops 0 u ∈ Metric.ball 0 (radius 0) ↔ 0 < Real.cos u) := by
  have h0 := halfSq_nonneg u
  have h1 : halfSq u ≤ 1 := by unfold halfSq; linarith [Real.neg_one_le_cos u]
  have hg := Real.sq_sqrt (loopSq_pos u).le
  have hsin : (Real.sin u / 2) ^ 2 = halfSq u * (1 - halfSq u) := by
    rw [div_pow, Real.sin_sq]; unfold halfSq; ring
  have hk : (halfSq u ≤ 1 / 2 ↔ 0 ≤ Real.cos u) ∧ (halfSq u < 1 / 2 ↔ 0 < Real.cos u) := by
    unfold halfSq
    constructor <;> constructor <;> intro <;> linarith
  have hn := Real.sqrt_nonneg (loopSq u)
  have hq : loops 0 u 0 ^ 2 + loops 0 u 1 ^ 2 =
      (√(loopSq u) + √(loopSq u) ^ 2 / 4) ^ 2 + halfSq u * (1 - halfSq u) := by
    show (loopCurve 0 u 0 + loopCurve 0 u 0 ^ 2 / 4) ^ 2 + (loopCurve 0 u 1) ^ 2 = _
    rw [loopCurve_apply_one, hsin]
    simp [loopCurve_apply_zero, loopSide]
  rw [(mem_disc_iff _).1, (mem_disc_iff _).2, hq, ← hk.1, ← hk.2]
  rcases le_or_gt (1 / 4) (halfSq u) with h4 | h4
  · rw [loopSq_of_le h4] at hg hn ⊢
    have hs1 : √(halfSq u) ≤ 1 := Real.sqrt_le_one.2 h1
    have hql := quartic_le_iff (by linarith) hs1
    have hqe : quartic √(halfSq u) =
        (√(halfSq u) + √(halfSq u) ^ 2 / 4) ^ 2 + halfSq u * (1 - halfSq u) := by
      rw [quartic, hg]
    rw [← hqe, hql.1, hql.2]
    have hc : √2 / 2 = √(1 / 2) := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity), div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hc]
    exact ⟨Real.sqrt_le_sqrt_iff (by norm_num), Real.sqrt_lt_sqrt_iff h0⟩
  · have := loopSq_le u
    have hle : √(loopSq u) ≤ 5 / 8 := by nlinarith
    have hr := radiusSq_bounds.1
    have : (√(loopSq u) + √(loopSq u) ^ 2 / 4) ^ 2 + halfSq u * (1 - halfSq u) < radiusSq := by
      nlinarith
    exact ⟨iff_of_true this.le (by linarith), iff_of_true this (by linarith)⟩

/-- The disc meets the diagram in an arc through the crossing and back to it, and in an arc of
the circle. -/
theorem meetsDisc_diagram :
    diagram.MeetsDisc 0 (radius 0)
      (fun l u => OnArc 0 (-(5 * Real.pi / 4)) (Real.pi / 4) l u ∨
        OnArc 1 (-(Real.pi / 2) - cutAngle) (-(Real.pi / 2) + cutAngle) l u)
      (fun l u => InArc 0 (-(5 * Real.pi / 4)) (Real.pi / 4) l u ∨
        InArc 1 (-(Real.pi / 2) - cutAngle) (-(Real.pi / 2) + cutAngle) l u) := by
  constructor <;> intro l u <;> fin_cases l
  · exact (diagram_zero_mem_iff u).1.trans (by simp [OnArc])
  · exact (upperCircle_mem_iff u).1.trans (by simp [OnArc])
  · exact (diagram_zero_mem_iff u).2.trans (by simp [InArc])
  · exact (upperCircle_mem_iff u).2.trans (by simp [InArc])

/-- The disc meets the diagram without the lobe in an arc of each curve. -/
theorem meetsDisc_loops :
    loops.MeetsDisc 0 (radius 0)
      (fun l u => OnArc 0 (-(Real.pi / 2)) (Real.pi / 2) l u ∨
        OnArc 1 (-(Real.pi / 2) - cutAngle) (-(Real.pi / 2) + cutAngle) l u)
      (fun l u => InArc 0 (-(Real.pi / 2)) (Real.pi / 2) l u ∨
        InArc 1 (-(Real.pi / 2) - cutAngle) (-(Real.pi / 2) + cutAngle) l u) := by
  constructor <;> intro l u <;> fin_cases l
  · exact ((loops_zero_mem_iff u).1.trans (cos_nonneg_pos_iff u).1).trans (by simp [OnArc])
  · exact (upperCircle_mem_iff u).1.trans (by simp [OnArc])
  · exact ((loops_zero_mem_iff u).2.trans (cos_nonneg_pos_iff u).2).trans (by simp [InArc])
  · exact (upperCircle_mem_iff u).2.trans (by simp [InArc])

/-- Outside the disc the diagram without the lobe runs along the diagram, in its direction. -/
theorem exists_diagram_eq_loops (i : Fin 2) (u : ℝ)
    (hu : loops i u ∉ Metric.ball 0 (radius 0)) :
    ∃ j v, ∃ c : ℝ, 0 < c ∧ diagram j v = loops i u ∧
      deriv (diagram j) v = c • deriv (loops i) u := by
  fin_cases i
  · have hc := not_lt.1 ((loops_zero_mem_iff u).2.not.1 hu)
    obtain ⟨t, he, hd⟩ := exists_kinkCurve_eq_loopCurve 0 u (by
      rw [(mem_closedBall_iff _ _ rfl).2, (norm_sq_loopCurve_le_iff 0 u).2, halfSq]
      intro
      linarith)
    refine ⟨0, t, 2, two_pos, congrArg stretch he, ?_⟩
    show deriv (fun x => stretch (kinkCurve x)) t =
      (2 : ℝ) • deriv (fun x => stretch (loopCurve 0 x)) u
    rw [deriv_stretch contDiff_kinkCurve, deriv_stretch (contDiff_loopCurve 0), hd, he]
    ext c
    fin_cases c <;> simp [stretchDeriv]
    ring
  · exact ⟨1, u, 1, one_pos, rfl, (one_smul ℝ _).symm⟩

/-- Outside the disc the diagram runs along the diagram without the lobe. -/
theorem exists_loops_eq_diagram (j : Fin 2) (u : ℝ)
    (hu : diagram j u ∉ Metric.ball 0 (radius 0)) : ∃ i v, loops i v = diagram j u := by
  fin_cases j
  · have hq : quartic (Real.sin u) = diagram 0 u 0 ^ 2 + diagram 0 u 1 ^ 2 := by
      show _ = (kinkCurve u 0 + kinkCurve u 0 ^ 2 / 4) ^ 2 + kinkCurve u 1 ^ 2
      rw [kinkCurve_apply_zero, kinkCurve_apply_one, quartic, mul_pow, Real.cos_sq']
    have hu' : ¬ quartic (Real.sin u) < radiusSq := by
      rw [hq]; exact fun h => hu ((mem_disc_iff _).2.2 h)
    rw [(quartic_le_iff (Real.neg_one_le_sin u) (Real.sin_le_one u)).2, not_lt] at hu'
    have h2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs : 1 / 2 ≤ Real.sin u ^ 2 := by
      rw [← h2]; exact pow_le_pow_left₀ (by positivity) hu' 2
    obtain ⟨i, hi⟩ := exists_loopCurve_eq_kinkCurve u (by
      rw [(mem_closedBall_iff _ _ rfl).2, norm_sq_kinkCurve]
      intro
      nlinarith [Real.sin_sq_le_one u])
    fin_cases i
    · exact ⟨0, 2 * u, congrArg stretch hi⟩
    · have hx : loopSide 1 * √(loopSq (2 * u)) = Real.sin u :=
        congrFun (congrArg WithLp.ofLp hi) 0
      simp [loopSide] at hx
      nlinarith [Real.sqrt_nonneg (loopSq (2 * u)), Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  · exact ⟨1, u, rfl⟩

end CurlBesideCircle

end Diagram

end
