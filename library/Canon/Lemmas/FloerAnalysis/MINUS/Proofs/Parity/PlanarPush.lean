/-
Two compactly supported maps of the plane that push the diagonal off the origin.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pushing the diagonal off the crossing of the axes

Near the origin the translate of the diagonal by `θ` along the first axis meets the axes in
`(θ, 0)` and `(0, -θ)`.  Two diffeomorphisms of the plane with compact support carry the diagonal
to one curve with this germ: the first keeps the horizontal lines and carries the origin to the
first of these points, the second keeps the vertical lines and carries it to the second.

## Main definitions

* `FloerAnalysis.MinusParity.IsTrianglePush θ Φ Ψ`: these two maps.

## Main results

* `FloerAnalysis.MinusParity.exists_isTrianglePush`: they exist.
-/

noncomputable section

open Set Function Metric
open scoped ContDiff NNReal

namespace FloerAnalysis.MinusParity

/-- A smooth map of the plane with smooth inverse and positive Jacobian that is the identity
outside a bounded box. -/
structure IsPlanarMove (Φ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ Φ
  /-- Its inverse is smooth. -/
  exists_inverse : ∃ k : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ k ∧ LeftInverse k Φ ∧ RightInverse k Φ
  /-- It is the identity outside a box. -/
  eq_self : ∀ q ∉ closedBall (0 : ℝ × ℝ) 5, Φ q = q
  /-- Its Jacobian is positive. -/
  det_pos : ∀ q, 0 < (fderiv ℝ Φ q (1, 0)).1 * (fderiv ℝ Φ q (0, 1)).2 -
    (fderiv ℝ Φ q (1, 0)).2 * (fderiv ℝ Φ q (0, 1)).1

/-- Two moves of the plane, along the axes, that carry the diagonal to one curve, near the origin
its translate by `θ`, and the origin to the two points where this curve meets the axes. -/
structure IsTrianglePush (θ : ℝ) (Φ Ψ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The shift is positive. -/
  pos : 0 < θ
  /-- The first map is a move. -/
  move_fst : IsPlanarMove Φ
  /-- The second map is a move. -/
  move_snd : IsPlanarMove Ψ
  /-- The first keeps the horizontal lines. -/
  snd_eq : ∀ q, (Φ q).2 = q.2
  /-- The second keeps the vertical lines. -/
  fst_eq : ∀ q, (Ψ q).1 = q.1
  /-- The first pushes the origin along the first axis. -/
  fst_zero : Φ 0 = (θ, 0)
  /-- The second pushes the origin along the second axis. -/
  snd_zero : Ψ 0 = (0, -θ)
  /-- The two images of the diagonal agree. -/
  diag : Φ '' range (fun w => (w, w)) = Ψ '' range fun w => (w, w)
  /-- The image meets the first axis only at the pushed origin. -/
  meets_fst : ∀ w, w = 0 ∨ (Φ (w, w)).2 ≠ 0
  /-- The image meets the second axis only at `(0, -θ)`. -/
  meets_snd : ∀ w, (Φ (w, w)).1 = 0 → Φ (w, w) = (0, -θ)
  /-- Over `[-θ, 2 θ]` the image is the translate of the diagonal. -/
  translate : ∀ s ∈ Icc (-θ) (2 * θ), ∀ w, (Φ (w, w)).1 = s → (Φ (w, w)).2 = s - θ
  /-- It contains the translate of the diagonal near the origin. -/
  mem_translate : ∀ s ∈ Icc (-θ) (2 * θ), (s, s - θ) ∈ Φ '' range fun w => (w, w)

/-- The derivative of a product of a function of each coordinate. -/
theorem hasFDerivAt_mul_coords {a b : ℝ → ℝ} {a' b' : ℝ} {q : ℝ × ℝ} (ha : HasDerivAt a a' q.1)
    (hb : HasDerivAt b b' q.2) :
    HasFDerivAt (fun r : ℝ × ℝ => a r.1 * b r.2)
      ((a' * b q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a q.1 * b') • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  refine ((ha.comp_hasFDerivAt q hasFDerivAt_fst).mul
    (hb.comp_hasFDerivAt q hasFDerivAt_snd)).congr_fderiv ?_
  ext <;> simp [mul_comm]

/-- A small displacement along one axis is a move. -/
theorem isPlanarMove_id_add {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {A B : ℝ}
    (hab : ∀ q : ℝ × ℝ, |deriv a q.1 * b q.2| + |a q.1 * deriv b q.2| ≤ 7 / 8)
    (ha0 : ∀ s, A < |s| → a s = 0) (hb0 : ∀ t, B < |t| → b t = 0) (hA : A ≤ 5) (hB : B ≤ 5)
    {v : ℝ × ℝ} (hv : v = (1, 0) ∨ v = (0, 1)) :
    IsPlanarMove fun q : ℝ × ℝ => q + (a q.1 * b q.2) • v := by
  set g : ℝ × ℝ → ℝ × ℝ := fun q => (a q.1 * b q.2) • v
  have hg : ContDiff ℝ ∞ g :=
    ((ha.comp contDiff_fst).mul (hb.comp contDiff_snd)).smul contDiff_const
  have hd : ∀ q : ℝ × ℝ, HasFDerivAt g
      (((deriv a q.1 * b q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a q.1 * deriv b q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) q := fun q =>
    ((hasFDerivAt_mul_coords ((ha.differentiable (by simp)) _).hasDerivAt
      ((hb.differentiable (by simp)) _).hasDerivAt).smul_const v)
  have hnorm : ∀ q, ‖fderiv ℝ g q‖₊ ≤ (7 / 8 : ℝ≥0) := fun q => by
    rw [(hd q).fderiv, ← NNReal.coe_le_coe, coe_nnnorm, ContinuousLinearMap.norm_smulRight_apply]
    have hv1 : ‖v‖ = 1 := by rcases hv with rfl | rfl <;> simp [Prod.norm_def]
    rw [hv1, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have h1 : |w.1| ≤ ‖w‖ := norm_fst_le w
    have h2 : |w.2| ≤ ‖w‖ := norm_snd_le w
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (_ * b q.2), abs_mul (a q.1 * _)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (deriv a q.1 * b q.2)),
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (a q.1 * deriv b q.2)),
      mul_le_mul_of_nonneg_right (hab q) (norm_nonneg w)]
  obtain ⟨k, hk, hkl, hkr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞) (by simp)
    hg (c := 7 / 8) (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num) hnorm
  refine ⟨contDiff_id.add hg, ⟨k, hk, hkl, hkr⟩, fun q hq => ?_, fun q => ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, not_and_or, not_le, not_le] at hq
    rcases hq with h | h
    · simp [ha0 q.1 (hA.trans_lt (by simpa using h))]
    · simp [hb0 q.2 (hB.trans_lt (by simpa using h))]
  · rw [show fderiv ℝ (fun q : ℝ × ℝ => q + (a q.1 * b q.2) • v) q = _ from
      ((hasFDerivAt_id q).fun_add (hd q)).fderiv]
    have h := hab q
    have h1 := neg_abs_le (deriv a q.1 * b q.2)
    have h2 := neg_abs_le (a q.1 * deriv b q.2)
    have h3 := abs_nonneg (deriv a q.1 * b q.2)
    have h4 := abs_nonneg (a q.1 * deriv b q.2)
    rcases hv with rfl | rfl <;> simp <;> linarith

/-- **The pushes exist.** -/
theorem exists_isTrianglePush : ∃ θ Φ Ψ, IsTrianglePush θ Φ Ψ := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let η : ContDiffBump (0 : ℝ) := ⟨3, 4, by norm_num, by norm_num⟩
  have hf1 : ∀ w : ℝ, |w| ≤ 1 → f w = 1 := fun w hw =>
    f.one_of_mem_closedBall (by simpa [f] using hw)
  have hf0 : ∀ w : ℝ, 2 ≤ |w| → f w = 0 := fun w hw =>
    f.zero_of_le_dist (by simpa [f] using hw)
  have hη1 : ∀ w : ℝ, |w| ≤ 3 → η w = 1 := fun w hw =>
    η.one_of_mem_closedBall (by simpa [η] using hw)
  have hη0 : ∀ w : ℝ, 4 ≤ |w| → η w = 0 := fun w hw =>
    η.zero_of_le_dist (by simpa [η] using hw)
  have hbd : ∀ b : ContDiffBump (0 : ℝ), ∃ M, ∀ w, |deriv b w| ≤ M := fun b => by
    have hb : ContDiff ℝ ∞ b := b.contDiff
    obtain ⟨M, hM⟩ :=
      b.hasCompactSupport.deriv.exists_bound_of_continuous (hb.continuous_deriv (by simp))
    exact ⟨M, fun w => by simpa using hM w⟩
  obtain ⟨Mf, hMf⟩ := hbd f
  obtain ⟨Mη, hMη⟩ := hbd η
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hMη0 : 0 ≤ Mη := (abs_nonneg _).trans (hMη 0)
  obtain ⟨θ, hθ, hθ1, hθf, hθη⟩ :
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ θ * Mf ≤ 1 / 4 ∧ θ * Mη ≤ 1 / 4 := by
    have hpos : 0 < 4 * (Mf + Mη + 1) := by linarith
    refine ⟨1 / (4 * (Mf + Mη + 1)), by positivity, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
      linarith
  have hfle : ∀ w, |θ * f w| ≤ θ := fun w => by
    rw [abs_mul, abs_of_pos hθ, abs_of_nonneg f.nonneg]
    exact mul_le_of_le_one_right hθ.le f.le_one
  have hfd : ∀ w, |θ * deriv f w| ≤ 1 / 4 := fun w => by
    rw [abs_mul, abs_of_pos hθ]
    exact (mul_le_mul_of_nonneg_left (hMf w) hθ.le).trans hθf
  have hηd : ∀ w, θ * |deriv η w| ≤ 1 / 4 := fun w =>
    (mul_le_mul_of_nonneg_left (hMη w) hθ.le).trans hθη
  -- the first coordinate of the image of the diagonal and its inverse
  have hfs : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  obtain ⟨L, hL, hLl, hLr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞) (by simp)
    (g := fun w => θ * f w) (contDiff_const.mul hfs) (c := 1 / 2)
    (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num) fun w => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, ← norm_deriv_eq_norm_fderiv,
        deriv_const_mul θ ((hfs.differentiable (by simp)) w), Real.norm_eq_abs]
      push_cast
      linarith [hfd w]
  have hLl' : ∀ w, L (w + θ * f w) = w := hLl
  have hLr' : ∀ u, L u + θ * f (L u) = u := hLr
  set r : ℝ → ℝ := fun u => L u - u
  have hr : ∀ u, r u = -(θ * f (L u)) := fun u => by
    show L u - u = _
    linarith [hLr' u]
  have hrle : ∀ u, |r u| ≤ θ := fun u => by rw [hr, abs_neg]; exact hfle _
  have hr0 : ∀ u, r u ≠ 0 → |u| ≤ 3 := fun u hu => by
    have h2 : |L u| < 2 := by
      by_contra hle
      exact hu (by rw [hr, hf0 _ (not_lt.1 hle)]; simp)
    calc |u| = |L u + θ * f (L u)| := by rw [hLr']
      _ ≤ |L u| + |θ * f (L u)| := abs_add_le _ _
      _ ≤ 3 := by linarith [hfle (L u)]
  have hrd : ∀ u, |deriv r u| ≤ 1 / 3 := fun u => by
    have hLd := ((hL.differentiable (by simp)) u).hasDerivAt
    have h1 : HasDerivAt (fun w => w + θ * f w) (1 + θ * deriv f (L u)) (L u) :=
      (hasDerivAt_id _).fun_add (((hfs.differentiable (by simp)) _).hasDerivAt.const_mul θ)
    have h2 := h1.comp u hLd
    rw [show (fun w => w + θ * f w) ∘ L = id from funext hLr'] at h2
    have h3 : (1 + θ * deriv f (L u)) * deriv L u = 1 := h2.unique (hasDerivAt_id u)
    rw [show r = fun u => L u - u from rfl, (hLd.fun_sub (hasDerivAt_id' u)).deriv]
    have hb := abs_le.1 (hfd (L u))
    rw [abs_le]
    constructor <;> nlinarith
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => q + (θ * η q.1 * f q.2) • ((1 : ℝ), (0 : ℝ)) with hΦd
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun q => q + (r q.1 * η q.2) • ((0 : ℝ), (1 : ℝ)) with hΨd
  have hΦq : ∀ q, Φ q = (q.1 + θ * η q.1 * f q.2, q.2) := fun q => by ext <;> simp [hΦd]
  have hΨq : ∀ q, Ψ q = (q.1, q.2 + r q.1 * η q.2) := fun q => by ext <;> simp [hΨd]
  have hηw : ∀ w, θ * η w * f w = θ * f w := fun w => by
    by_cases hw : f w = 0
    · simp [hw]
    · rw [hη1 w, mul_one]
      by_contra h
      exact hw (hf0 w (by linarith [not_le.1 h]))
  have hΦd' : ∀ w, Φ (w, w) = (w + θ * f w, w) := fun w => by rw [hΦq, hηw]
  have hΨd' : ∀ u, Ψ (u, u) = (u, L u) := fun u => by
    rw [hΨq]
    by_cases hu : r u = 0
    · have : L u = u := sub_eq_zero.1 hu
      simp [hu, this]
    · rw [hη1 u (hr0 u hu), mul_one]
      simp [r]
  have hnear : ∀ s ∈ Icc (-θ) (2 * θ), L s = s - θ := fun s hs => by
    have h : |s - θ| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h' := hLl' (s - θ)
    rwa [hf1 _ h, mul_one, sub_add_cancel] at h'
  refine ⟨θ, Φ, Ψ, hθ, ?_, ?_, fun q => by rw [hΦq], fun q => by rw [hΨq], ?_, ?_, ?_,
    fun w => ?_, fun w hw => ?_, fun s hs w hw => ?_, fun s hs => ?_⟩
  · refine isPlanarMove_id_add (a := fun s => θ * η s) (b := f) (contDiff_const.mul η.contDiff)
      hfs (A := 4) (B := 2) (fun q => ?_) (fun s hs => by simp [hη0 s hs.le])
      (fun t ht => hf0 t ht.le) (by norm_num) (by norm_num) (Or.inl rfl)
    have hη' : DifferentiableAt ℝ (η : ℝ → ℝ) q.1 :=
      (η.contDiff (n := 1)).differentiable one_ne_zero _
    rw [deriv_const_mul θ hη']
    have e1 : |θ * deriv η q.1 * f q.2| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hθ, abs_of_nonneg f.nonneg]
      exact (mul_le_of_le_one_right (by positivity) f.le_one).trans (hηd _)
    have e2 : |θ * η q.1 * deriv f q.2| ≤ 1 / 4 := by
      rw [mul_right_comm, abs_mul, abs_of_nonneg η.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) η.le_one).trans (hfd _)
    linarith
  · refine isPlanarMove_id_add (a := r) (b := η) (hL.sub contDiff_id) η.contDiff (A := 3) (B := 4)
      (fun q => ?_) (fun s hs => by_contra fun h => (hr0 s h).not_gt hs)
      (fun t ht => hη0 t ht.le) (by norm_num) (by norm_num) (Or.inr rfl)
    have e1 : |deriv r q.1 * η q.2| ≤ 1 / 3 := by
      rw [abs_mul, abs_of_nonneg η.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) η.le_one).trans (hrd _)
    have e2 : |r q.1 * deriv η q.2| ≤ 1 / 4 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hrle _) (abs_nonneg _)).trans (hηd _)
    linarith
  · rw [hΦq]
    simp [hf1 0 (by simp), hη1 0 (by simp)]
  · rw [hΨq]
    simp [hη1 0 (by simp), r, hnear 0 ⟨by linarith, by linarith⟩]
  · ext p
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨_, ⟨w + θ * f w, rfl⟩, by rw [hΨd', hΦd', hLl']⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨_, ⟨L u, rfl⟩, by rw [hΦd', hΨd', hLr']⟩
  · rw [hΦd']
    exact em (w = 0)
  · rw [hΦd'] at hw ⊢
    have h := hLl' w
    rw [show w + θ * f w = 0 from hw, hnear 0 ⟨by linarith, by linarith⟩] at h
    rw [show w + θ * f w = 0 from hw, ← h, zero_sub]
  · rw [hΦd'] at hw ⊢
    rw [← hw, ← hnear _ (hw.symm ▸ hs), hLl']
  · exact ⟨_, ⟨L s, rfl⟩, by rw [hΦd', hLr', hnear s hs]⟩

end FloerAnalysis.MinusParity

end
