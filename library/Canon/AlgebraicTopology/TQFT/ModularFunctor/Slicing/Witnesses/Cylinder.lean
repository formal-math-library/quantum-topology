/-
A function on the closed ball without critical points between two discs of its boundary.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing.Witnesses.Morse
import Canon.Manifold.Models.ClosedBallOutward
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cylinder function on the ball

The closed ball is a cylinder on a disc. This file gives a smooth function on the ball with values
in `[0, 1]` which is `0` exactly on one disc of the boundary sphere, `1` exactly on another, and
has no critical point in between, neither inside nor along the sphere.

## Main results

* `ComplementaryLemmas.TetrahedronBall.isStratumCriticalPoint_comp_val_iff`: the critical points on the
  ball of a function of space.
* `ComplementaryLemmas.TetrahedronBall.cylinderHeight`: the function, with its values `0` and `1`
  (`cylinderHeight_eq_zero_iff`, `cylinderHeight_eq_one_iff`).
* `ComplementaryLemmas.TetrahedronBall.not_isStratumCriticalPoint_cylinderHeight`: it has no critical
  point where its value is neither `0` nor `1`.
-/

noncomputable section

open Set Geometry Manifold
open scoped Manifold ContDiff Topology

namespace ComplementaryLemmas.TetrahedronBall

/-- The restriction of a function of space to the closed ball has a critical point exactly where
the derivative of the function vanishes on the vectors which are tangent to the stratum: all
vectors at an inner point, those orthogonal to the point on the boundary sphere. -/
theorem isStratumCriticalPoint_comp_val_iff {g : EuclideanSpace ℝ (Fin 3) → ℝ} {p : ClosedBall 3}
    (hg : DifferentiableAt ℝ g p.val) :
    IsStratumCriticalPoint (fun x : ClosedBall 3 => g x.val) p ↔
      ∀ w : EuclideanSpace ℝ (Fin 3),
          (‖p.val‖ = 1 → inner ℝ w p.val = 0) → fderiv ℝ g p.val w = 0 := by
  have hc : ∀ v :
      EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ) (fun x : ClosedBall 3 => g x.val) p v =
      fderiv ℝ g p.val (mvfderiv (𝓡∂ 3) (ClosedBall.val :
          ClosedBall 3 → EuclideanSpace ℝ (Fin 3)) p v) := by
    intro v
    have h :=
        mfderiv_comp p (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g := g) (f :=
        (ClosedBall.val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)))
      hg.mdifferentiableAt ((ClosedBall.contMDiff_val (n := 3) p).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h v
  have hb : ∀ v : EuclideanSpace ℝ (Fin 3), v ∈ stratumTangent p ↔ (‖p.val‖ = 1 →
      inner ℝ (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)) p v) p.val
          = 0) := by
    intro v
    have hbd : p ∈ (𝓡∂ 3).boundary (ClosedBall 3) ↔ ‖p.val‖ = 1 := by
      rw [ClosedBall.boundary_eq]; rfl
    show (p ∈ (𝓡∂ 3).boundary (ClosedBall 3) → v 0 = 0) ↔ _
    rw [hbd]
    refine forall_congr' fun hp => ?_
    obtain ⟨c, hc, h⟩ := ClosedBall.exists_pos_mul_apply_zero_eq hp
    have h1 : c * v 0 = _ := h v
    constructor
    · intro h0
      rw [h0, mul_zero] at h1
      linarith
    · intro h0
      rw [h0, mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left hc.ne'
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := (ClosedBall.bijective_mfderiv_val p).2 w
    exact (hc v).symm.trans (h v ((hb v).2 hw))
  · intro h v hv
    exact (hc v).trans (h _ ((hb v).1 hv))

/-! ### The function on space -/

/-- The derivative of the flat function `exp (-1/x)`. -/
def slope (x : ℝ) : ℝ := x⁻¹ ^ 2 * expNegInvGlue x

/-- The flat function has this derivative. -/
theorem hasDerivAt_expNegInvGlue (x : ℝ) : HasDerivAt expNegInvGlue (slope x) x := by
  simpa [slope] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- The derivative of the flat function is nonnegative. -/
theorem slope_nonneg (x : ℝ) : 0 ≤ slope x := mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg x)

/-- The derivative of the flat function is positive at positive numbers. -/
theorem slope_pos {x : ℝ} (hx : 0 < x) : 0 < slope x :=
  mul_pos (by positivity) (expNegInvGlue.pos_of_pos hx)

/-- The derivative of the flat function vanishes at the other numbers. -/
theorem slope_of_nonpos {x : ℝ} (hx : x ≤ 0) : slope x = 0 := by
  rw [slope, expNegInvGlue.zero_of_nonpos hx, mul_zero]

/-- A function on space which is nonnegative on the ball and vanishes there exactly on the bottom
disc. -/
def bottomGap (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - ‖y‖ ^ 2 + ∑ i, expNegInvGlue (y 0 + y 1 + y 2 - y i + (1 - ‖y‖ ^ 2) / 4)

/-- A function on space which is nonnegative on the ball and vanishes there exactly on the top
disc. -/
def topGap (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    1 - ‖y‖ ^ 2 + ∑ i, expNegInvGlue (-y i + (1 - ‖y‖ ^ 2) / 4)

/-- The first function is nonnegative on the ball. -/
theorem bottomGap_nonneg {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) : 0 ≤ bottomGap y := by
  have := norm_nonneg y
  exact add_nonneg (by nlinarith) (Finset.sum_nonneg fun i _ => expNegInvGlue.nonneg _)

/-- The second function is nonnegative on the ball. -/
theorem topGap_nonneg {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) : 0 ≤ topGap y := by
  have := norm_nonneg y
  exact add_nonneg (by nlinarith) (Finset.sum_nonneg fun i _ => expNegInvGlue.nonneg _)

/-- The first function vanishes on the bottom disc alone. -/
theorem bottomGap_eq_zero_iff {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) :
    bottomGap y = 0 ↔ ‖y‖ = 1 ∧ ∀ i, y 0 + y 1 + y 2 - y i ≤ 0 := by
  have h0 := norm_nonneg y
  have h1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ expNegInvGlue (y 0 + y 1 + y 2 - y i + (1 - ‖y‖ ^ 2) / 4) :=
    fun i _ => expNegInvGlue.nonneg _
  rw [bottomGap, add_eq_zero_iff_of_nonneg h1 (Finset.sum_nonneg h2),
    Finset.sum_eq_zero_iff_of_nonneg h2]
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨by nlinarith, fun i => ?_⟩
    have h5 := h4 i (Finset.mem_univ i)
    rw [expNegInvGlue.zero_iff_nonpos, h3] at h5
    linarith
  · rintro ⟨h3, h4⟩
    refine ⟨by rw [h3]; norm_num, fun i _ => expNegInvGlue.zero_of_nonpos ?_⟩
    rw [h3]
    linarith [h4 i]

/-- The second function vanishes on the top disc alone. -/
theorem topGap_eq_zero_iff {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) :
    topGap y = 0 ↔ ‖y‖ = 1 ∧ ∀ i, 0 ≤ y i := by
  have h0 := norm_nonneg y
  have h1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ expNegInvGlue (-y i + (1 - ‖y‖ ^ 2) / 4) :=
    fun i _ => expNegInvGlue.nonneg _
  rw [topGap, add_eq_zero_iff_of_nonneg h1 (Finset.sum_nonneg h2),
    Finset.sum_eq_zero_iff_of_nonneg h2]
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨by nlinarith, fun i => ?_⟩
    have h5 := h4 i (Finset.mem_univ i)
    rw [expNegInvGlue.zero_iff_nonpos, h3] at h5
    linarith
  · rintro ⟨h3, h4⟩
    refine ⟨by rw [h3]; norm_num, fun i _ => expNegInvGlue.zero_of_nonpos ?_⟩
    rw [h3]
    linarith [h4 i]

/-- The two discs are disjoint. -/
theorem gaps_pos {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) : 0 < bottomGap y + topGap y := by
  refine lt_of_le_of_ne (add_nonneg (bottomGap_nonneg hy) (topGap_nonneg hy)) fun h => ?_
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (bottomGap_nonneg hy) (topGap_nonneg hy)).1 h.symm
  obtain ⟨h3, h4⟩ := (bottomGap_eq_zero_iff hy).1 h1
  obtain ⟨-, h5⟩ := (topGap_eq_zero_iff hy).1 h2
  have h6 := h4 0
  have h7 := h4 1
  have h8 := h5 0
  have h9 := h5 1
  have h10 := h5 2
  have : y = 0 := by
    ext i
    fin_cases i <;> simp <;> linarith
  rw [this, norm_zero] at h3
  exact zero_ne_one h3

/-- The quotient that is `0` on the bottom disc and `1` on the top disc. -/
def cylinder (y : EuclideanSpace ℝ (Fin 3)) : ℝ := bottomGap y / (bottomGap y + topGap y)

/-- The derivative of the squared norm along a line. -/
theorem hasDerivAt_norm_sq_line (y w : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => ‖y + t • w‖ ^ 2) (2 * inner ℝ y w) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  simpa using h1.norm_sq

/-- The derivative of the flat function along a curve. -/
theorem hasDerivAt_flat_line {a : ℝ → ℝ} {a' b' x : ℝ} (h : HasDerivAt a a' 0) (hx : a 0 = x)
    (hb : a' = b') : HasDerivAt (fun t => expNegInvGlue (a t)) (slope x * b') 0 := by
  subst hx hb
  exact (hasDerivAt_expNegInvGlue (a 0)).comp 0 h

/-- The derivative of a coordinate along a line. -/
theorem hasDerivAt_coord_line (y w : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => (y + t • w) j) (w j) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (y j)

/-- The derivative of the first function along a line. -/
theorem hasDerivAt_bottomGap_line (y w : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => bottomGap (y + t • w)) (-(2 * inner ℝ y w) +
      ∑ i, slope (y 0 + y 1 + y 2 - y i + (1 - ‖y‖ ^ 2) / 4) *
        (w 0 + w 1 + w 2 - w i - inner ℝ y w / 2)) 0 := by
  have h0 := (hasDerivAt_norm_sq_line y w).const_sub 1
  have hl := hasDerivAt_coord_line y w
  exact h0.add (HasDerivAt.fun_sum fun i _ => hasDerivAt_flat_line
    (((((hl 0).fun_add (hl 1)).fun_add (hl 2)).fun_sub (hl i)).fun_add (h0.div_const 4))
    (by simp) (by ring))

/-- The derivative of the second function along a line. -/
theorem hasDerivAt_topGap_line (y w : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => topGap (y + t • w)) (-(2 * inner ℝ y w) +
      ∑ i, slope (-y i + (1 - ‖y‖ ^ 2) / 4) * (-w i - inner ℝ y w / 2)) 0 := by
  have h0 := (hasDerivAt_norm_sq_line y w).const_sub 1
  exact h0.add (HasDerivAt.fun_sum fun i _ => hasDerivAt_flat_line
    ((hasDerivAt_coord_line y w i).fun_neg.fun_add (h0.div_const 4)) (by simp) (by ring))

/-- The first function is smooth. -/
theorem contDiff_bottomGap : ContDiff ℝ ∞ bottomGap := by
  have h : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  unfold bottomGap
  fun_prop

/-- The second function is smooth. -/
theorem contDiff_topGap : ContDiff ℝ ∞ topGap := by
  have h : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  unfold topGap
  fun_prop

/-- The squared norm in coordinates. -/
theorem norm_sq_eq_sum (y : EuclideanSpace ℝ (Fin 3)) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- The quotient is smooth near the ball. -/
theorem contDiffAt_cylinder {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) :
    ContDiffAt ℝ ∞ cylinder y :=
  contDiff_bottomGap.contDiffAt.div (contDiff_bottomGap.add contDiff_topGap).contDiffAt
    (gaps_pos hy).ne'

/-- The quotient increases along a line when the logarithm of the first function increases faster
than that of the second. -/
theorem fderiv_cylinder_ne_zero {y w : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) {u v : ℝ}
    (hu : HasDerivAt (fun t : ℝ => bottomGap (y + t • w)) u 0)
    (hv : HasDerivAt (fun t : ℝ => topGap (y + t • w)) v 0)
    (h : 0 < u * topGap y - bottomGap y * v) : fderiv ℝ cylinder y w ≠ 0 := by
  have h0 := (gaps_pos hy).ne'
  have h1 := hu.fun_div (hu.fun_add hv) (by simpa using h0)
  have h2 : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have h3 : HasFDerivAt cylinder (fderiv ℝ cylinder y) (y + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact ((contDiffAt_cylinder hy).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasDerivAt (fun t : ℝ => cylinder (y + t • w)) (fderiv ℝ cylinder y w) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := cylinder) (f := fun t : ℝ => y + t • w) 0 h3 h2
  rw [← HasDerivAt.unique (f := fun t : ℝ => cylinder (y + t • w)) h1 h4, zero_smul, add_zero]
  refine (div_pos ?_ (by positivity)).ne'
  linarith

/-- At an inner point the quotient increases in the direction `(1, 1, 1)`. -/
theorem exists_direction_of_norm_lt {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < 1) :
    ∃ w, fderiv ℝ cylinder y w ≠ 0 := by
  have hn := norm_sq_eq_sum y
  have h1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  set s := y 0 + y 1 + y 2 with hs
  have hin : inner ℝ y (WithLp.toLp 2 fun _ => 1 : EuclideanSpace ℝ (Fin 3)) = s := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, hs]
  have hs2 : s ^ 2 < 4 := by
    nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 1 - y 2), sq_nonneg (y 0 - y 2)]
  have hs3 : -2 < s := by nlinarith
  have hs4 : s < 2 := by nlinarith
  refine ⟨WithLp.toLp 2 fun _ => 1, fderiv_cylinder_ne_zero hy.le (hasDerivAt_bottomGap_line y _)
    (hasDerivAt_topGap_line y _) ?_⟩
  simp only [hin, ← hs, ← Finset.sum_mul]
  set A := ∑ i, slope (s - y i + (1 - ‖y‖ ^ 2) / 4) with hAdef
  set B := ∑ i, slope (-y i + (1 - ‖y‖ ^ 2) / 4) with hBdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => slope_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => slope_nonneg _
  have hu : 0 < bottomGap y := add_pos_of_pos_of_nonneg h1
    (Finset.sum_nonneg fun i _ => expNegInvGlue.nonneg _)
  have hv : 0 < topGap y := add_pos_of_pos_of_nonneg h1
    (Finset.sum_nonneg fun i _ => expNegInvGlue.nonneg _)
  have hd : 0 ≤ s * (bottomGap y - topGap y) := by
    have h2 : bottomGap y - topGap y = ∑ i, (expNegInvGlue (s - y i + (1 - ‖y‖ ^ 2) / 4) -
        expNegInvGlue (-y i + (1 - ‖y‖ ^ 2) / 4)) := by
      rw [Finset.sum_sub_distrib, bottomGap, topGap]
      ring
    rw [h2, Finset.mul_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rcases le_total 0 s with h | h
    · exact mul_nonneg h (sub_nonneg.2 (expNegInvGlue.monotone (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos h
        (sub_nonpos.2 (expNegInvGlue.monotone (by linarith)))
  have hAB : 0 < A ∨ 0 < B := by
    by_cases hp : ∃ i, 0 < -y i + (1 - ‖y‖ ^ 2) / 4
    · obtain ⟨i, hi⟩ := hp
      exact Or.inr (Finset.sum_pos' (fun i _ => slope_nonneg _)
        ⟨i, Finset.mem_univ i, slope_pos hi⟩)
    · push Not at hp
      refine Or.inl (Finset.sum_pos' (fun i _ => slope_nonneg _)
        ⟨0, Finset.mem_univ 0, slope_pos ?_⟩)
      linarith [hp 1, hp 2]
  have hkey : 0 < (2 - s / 2) * A * topGap y + (1 + s / 2) * B * bottomGap y := by
    have h3 : 0 < 2 - s / 2 := by linarith
    have h4 : 0 < 1 + s / 2 := by linarith
    rcases hAB with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  nlinarith [hd, hkey]

/-- At a point of the sphere outside the two discs the quotient increases along the sphere. -/
theorem exists_direction_of_norm_eq {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ = 1) (hu :
    0 < bottomGap y)
    (hv : 0 < topGap y) : ∃ w, inner ℝ w y = 0 ∧ fderiv ℝ cylinder y w ≠ 0 := by
  have hn := norm_sq_eq_sum y
  rw [hy, one_pow] at hn
  set s := y 0 + y 1 + y 2 with hs
  obtain ⟨l, hl⟩ : ∃ l, y l < 0 := by
    by_contra h
    push Not at h
    exact hv.ne' ((topGap_eq_zero_iff hy.le).2 ⟨hy, h⟩)
  obtain ⟨m, hm⟩ : ∃ m, 0 < s - y m := by
    by_contra h
    push Not at h
    exact hu.ne' ((bottomGap_eq_zero_iff hy.le).2 ⟨hy, h⟩)
  set w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => 1 - s * y i with hw
  have hwi : ∀ i, w i = 1 - s * y i := fun _ => rfl
  have hin : inner ℝ y w = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, hwi]
    simp
    linear_combination s * hn
  refine ⟨w, (real_inner_comm _ _).trans hin, fderiv_cylinder_ne_zero hy.le
    (hasDerivAt_bottomGap_line y _) (hasDerivAt_topGap_line y _) ?_⟩
  have hsum : w 0 + w 1 + w 2 = 3 - s ^ 2 := by
    simp only [hwi]
    rw [hs]
    ring
  have h1 : ∀ i, -1 ≤ y i ∧ y i ≤ 1 := fun i => abs_le.1 ((PiLp.norm_apply_le y i).trans_eq hy)
  have h3 : ∀ i, (s - y i) ^ 2 ≤ 2 := fun i => by
    rw [hs]
    fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 1 - y 2), sq_nonneg (y 0 - y 2),
      sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  rw [hin]
  simp only [hsum]
  simp only [hy, ← hs, hwi, one_pow, sub_self, zero_div, add_zero, mul_zero, neg_zero,
    zero_add, sub_zero]
  have hA : 0 ≤ ∑ i, slope (s - y i) * (3 - s ^ 2 - (1 - s * y i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rcases le_or_gt (s - y i) 0 with h | h
    · rw [slope_of_nonpos h, zero_mul]
    · refine mul_nonneg (slope_nonneg _) ?_
      have h2 : s * (s - y i) ≤ 2 := by
        rcases le_or_gt s 0 with h0 | h0
        · nlinarith
        · have h4 : s ^ 2 ≤ (s - y l) ^ 2 := by nlinarith
          nlinarith [h3 i, h3 l, sq_nonneg (s - (s - y i))]
      nlinarith
  have hB : ∑ i, slope (-y i) * -(1 - s * y i) < 0 := by
    have h2 : ∀ i, y i < 0 → 0 < 1 - s * y i := by
      intro i hi
      rcases le_or_gt 0 s with h0 | h0
      · nlinarith
      · nlinarith [h1 i, h1 m]
    refine Finset.sum_neg' (fun i _ => ?_) ⟨l, Finset.mem_univ l, ?_⟩
    · rcases le_or_gt 0 (y i) with h | h
      · rw [slope_of_nonpos (by linarith), zero_mul]
      · nlinarith [h2 i h, slope_nonneg (-y i)]
    · nlinarith [h2 l hl, slope_pos (neg_pos.2 hl)]
  nlinarith

/-! ### The function on the ball -/

/-- The quotient as a function on the closed ball. -/
def cylinderHeight (x : ClosedBall 3) : ℝ := cylinder x.val

/-- The function is smooth. -/
theorem contMDiff_cylinderHeight : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ cylinderHeight := fun x =>
  ContMDiffAt.comp x (contDiffAt_cylinder x.norm_val_le).contMDiffAt (ClosedBall.contMDiff_val x)

/-- The function has values in `[0, 1]`. -/
theorem cylinderHeight_mem_Icc (x : ClosedBall 3) : cylinderHeight x ∈ Icc (0 : ℝ) 1 := by
  have h0 := bottomGap_nonneg x.norm_val_le
  have h1 := topGap_nonneg x.norm_val_le
  exact ⟨div_nonneg h0 (add_nonneg h0 h1), div_le_one_of_le₀ (by linarith) (add_nonneg h0 h1)⟩

/-- The function is `0` on the bottom disc alone: the points of the sphere at which no sum of two
coordinates is positive. -/
theorem cylinderHeight_eq_zero_iff (x : ClosedBall 3) : cylinderHeight x = 0 ↔
    ‖x.val‖ = 1 ∧ ∀ i, x.val 0 + x.val 1 + x.val 2 - x.val i ≤ 0 := by
  rw [← bottomGap_eq_zero_iff x.norm_val_le, cylinderHeight, cylinder, div_eq_zero_iff,
    or_iff_left (gaps_pos x.norm_val_le).ne']

/-- The function is `1` on the top disc alone: the points of the sphere without negative
coordinates. -/
theorem cylinderHeight_eq_one_iff (x : ClosedBall 3) : cylinderHeight x = 1 ↔
    ‖x.val‖ = 1 ∧ ∀ i, 0 ≤ x.val i := by
  rw [← topGap_eq_zero_iff x.norm_val_le, cylinderHeight, cylinder,
    div_eq_one_iff_eq (gaps_pos x.norm_val_le).ne']
  exact left_eq_add

/-- **Between the two discs the function has no critical point**, neither inside the ball nor along
its boundary sphere. -/
theorem not_isStratumCriticalPoint_cylinderHeight {p : ClosedBall 3}
    (hp : cylinderHeight p ∈ Ioo (0 : ℝ) 1) : ¬IsStratumCriticalPoint cylinderHeight p := by
  have hd := (contDiffAt_cylinder p.norm_val_le).differentiableAt (by simp)
  intro h
  have h1 := (isStratumCriticalPoint_comp_val_iff hd).1 h
  rcases p.norm_val_le.lt_or_eq with hn | hn
  · obtain ⟨w, hw⟩ := exists_direction_of_norm_lt hn
    exact hw (h1 w fun h2 => absurd h2 hn.ne)
  · have h2 : 0 < bottomGap p.val := (bottomGap_nonneg hn.le).lt_of_ne' fun h2 =>
      hp.1.ne' ((cylinderHeight_eq_zero_iff p).2 ((bottomGap_eq_zero_iff hn.le).1 h2))
    have h3 : 0 < topGap p.val := (topGap_nonneg hn.le).lt_of_ne' fun h3 =>
      hp.2.ne ((cylinderHeight_eq_one_iff p).2 ((topGap_eq_zero_iff hn.le).1 h3))
    obtain ⟨w, hw, hw'⟩ := exists_direction_of_norm_eq hn h2 h3
    exact hw' (h1 w fun _ => hw)

/-- The function is a Morse function between the two discs. -/
theorem isBoundaryMorseOn_cylinderHeight :
    IsBoundaryMorseOn (cylinderHeight ⁻¹' Ioo 0 1) cylinderHeight :=
  ⟨contMDiff_cylinderHeight, fun _ hp h => absurd h (not_isStratumCriticalPoint_cylinderHeight hp),
    fun _ hp => absurd hp.2 (not_isStratumCriticalPoint_cylinderHeight hp.1)⟩

end ComplementaryLemmas.TetrahedronBall
