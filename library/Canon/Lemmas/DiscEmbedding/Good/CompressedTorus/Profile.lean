/-
The surface along which a torus is compressed.
-/
import Canon.Lemmas.DiscEmbedding.TiltedTurn
import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The band of a compressed torus in coordinates

A torus compressed along the circle `y = 1 / 2` leaves it at the height `0` and climbs along two
parallels of that circle.  The coordinates here are `z = x + i y` on the torus and `w = ρ + i η`
across it.  The band is parametrised by `(x + i τ, v)`, with `v` the fibre coordinate, and is
turned about the axis through the torus by `j` whole turns as `x` runs once round, so that it
arrives at any framing.

The axis of the turn tilts with the distance from the circle, so the turn is a diffeomorphism of
`ℂ × ℂ`, whose inverse is the opposite turn.

## Main definitions and results

* `DiscEmbedding.axisTurn j θ`: the turn, with tilt `θ`.
* `DiscEmbedding.cornerArc`, `cornerRise`: the profile of the band.
* `DiscEmbedding.bandMap`: the thickened band; `injective_fderiv_bandMap`: it is immersed.
-/

open Set Filter Function Complex
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The angle of the turn over the point `s` of the circle. -/
def turnAngle (j : ℤ) (s : ℝ) : ℝ := 2 * Real.pi * j * (s - 1 / 2)

/-- **The turn.** Over the point `s` the plane `(t, v)` is turned by `turnAngle j s` about an axis
whose tilt depends only on the distance from the origin. -/
def axisTurn (j : ℤ) (θ : ℝ → ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (⟨q.1.re,
    (tiltedTurn (θ (q.1.im ^ 2 + normSq q.2)) (turnAngle j q.1.re) (q.1.im, q.2)).1⟩,
    (tiltedTurn (θ (q.1.im ^ 2 + normSq q.2)) (turnAngle j q.1.re) (q.1.im, q.2)).2)

/-- The tilt: in the torus near the circle, across it from the distance `h` on. -/
def radialTilt (h : ℝ) (u : ℝ) : ℝ :=
  Real.pi / 2 * Real.smoothTransition (3 * u / h ^ 2 - 1)

/-- Opposite turns about one axis are inverse. -/
theorem tiltedTurn_neg_tiltedTurn (φ α : ℝ) (y : ℝ × ℂ) :
    tiltedTurn φ (-α) (tiltedTurn φ α y) = y := by
  obtain ⟨t, v⟩ := y
  have hφ := Real.sin_sq_add_cos_sq φ
  have hα := Real.sin_sq_add_cos_sq α
  set P := Real.cos φ * t - Real.sin φ * v.re
  set Q := Real.sin φ * t + Real.cos φ * v.re
  set A := Real.cos α * P - Real.sin α * v.im
  have e1 : Real.cos φ * (Real.cos φ * A + Real.sin φ * Q) -
      Real.sin φ * (-Real.sin φ * A + Real.cos φ * Q) = A := by
    linear_combination A * hφ
  have e2 : Real.sin φ * (Real.cos φ * A + Real.sin φ * Q) +
      Real.cos φ * (-Real.sin φ * A + Real.cos φ * Q) = Q := by
    linear_combination Q * hφ
  have e3 : Real.cos α * A + Real.sin α * (Real.sin α * P + Real.cos α * v.im) = P := by
    linear_combination P * hα
  have e4 : Real.cos φ * P + Real.sin φ * Q = t := by linear_combination t * hφ
  have e5 : -Real.sin φ * P + Real.cos φ * Q = v.re := by linear_combination v.re * hφ
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp only [tiltedTurn, Real.cos_neg, Real.sin_neg]
  · rw [e1, e2, neg_mul, sub_neg_eq_add, e3, e4]
  · rw [e1, e2]
    linear_combination e5 - Real.sin φ * e3
  · rw [e1]
    linear_combination v.im * hα

/-- The opposite turn with the same tilt is the inverse. -/
theorem axisTurn_neg_axisTurn (j : ℤ) (θ : ℝ → ℝ) (q : ℂ × ℂ) :
    axisTurn (-j) θ (axisTurn j θ q) = q := by
  have h := sq_add_normSq_tiltedTurn (θ (q.1.im ^ 2 + normSq q.2)) (turnAngle j q.1.re)
    (q.1.im, q.2)
  have hα : turnAngle (-j) q.1.re = -turnAngle j q.1.re := by simp [turnAngle]
  simp only [axisTurn]
  rw [h, hα, tiltedTurn_neg_tiltedTurn]

/-- The turn keeps the position along the circle. -/
@[simp] theorem axisTurn_fst_re (j : ℤ) (θ : ℝ → ℝ) (q : ℂ × ℂ) :
    (axisTurn j θ q).1.re = q.1.re := rfl

/-- The turn keeps the distance from the circle. -/
theorem sq_add_normSq_axisTurn (j : ℤ) (θ : ℝ → ℝ) (q : ℂ × ℂ) :
    (axisTurn j θ q).1.im ^ 2 + normSq (axisTurn j θ q).2 = q.1.im ^ 2 + normSq q.2 :=
  sq_add_normSq_tiltedTurn _ _ (q.1.im, q.2)

/-- Smooth tilts give smooth turns. -/
theorem contDiff_axisTurn (j : ℤ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (axisTurn j θ) := by
  have hmk : ∀ {f g : ℂ × ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun q => (⟨f q, g q⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  have hs : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.1.re := reCLM.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.1.im := imCLM.contDiff.comp contDiff_fst
  have hr : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.2.re := reCLM.contDiff.comp contDiff_snd
  have hm : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.2.im := imCLM.contDiff.comp contDiff_snd
  have hn : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.1.im ^ 2 + normSq q.2 := by
    simp only [normSq_apply]
    exact (ht.pow 2).add ((hr.mul hr).add (hm.mul hm))
  have hφ := hθ.comp hn
  have hα : ContDiff ℝ ∞ fun q : ℂ × ℂ => turnAngle j q.1.re :=
    contDiff_const.mul (hs.sub contDiff_const)
  have hA := (hα.cos.mul ((hφ.cos.mul ht).sub (hφ.sin.mul hr))).sub (hα.sin.mul hm)
  have hB := (hφ.sin.mul ht).add (hφ.cos.mul hr)
  exact (hmk hs ((hφ.cos.mul hA).add (hφ.sin.mul hB))).prodMk
    (hmk ((hφ.sin.neg.mul hA).add (hφ.cos.mul hB))
      ((hα.sin.mul ((hφ.cos.mul ht).sub (hφ.sin.mul hr))).add (hα.cos.mul hm)))

/-- **The turn is a local diffeomorphism**: the opposite turn is its inverse. -/
theorem injective_fderiv_axisTurn (j : ℤ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (q : ℂ × ℂ) :
    Injective (fderiv ℝ (axisTurn j θ) q) := by
  have h := fderiv_comp q ((contDiff_axisTurn (-j) hθ).differentiable (by simp) (axisTurn j θ q))
    ((contDiff_axisTurn j hθ).differentiable (by simp) q)
  rw [show axisTurn (-j) θ ∘ axisTurn j θ = id from funext (axisTurn_neg_axisTurn j θ),
    fderiv_id] at h
  intro a b hab
  have := congrArg (fderiv ℝ (axisTurn (-j) θ) (axisTurn j θ q)) hab
  rw [← ContinuousLinearMap.comp_apply, ← h, ← ContinuousLinearMap.comp_apply, ← h] at this
  simpa using this

/-- The tilt is smooth. -/
theorem contDiff_radialTilt (h : ℝ) : ContDiff ℝ ∞ (radialTilt h) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const))

/-- Near the circle the axis lies in the torus. -/
theorem radialTilt_eq_zero {h u : ℝ} (hh : 0 < h) (hu : u ≤ h ^ 2 / 3) : radialTilt h u = 0 := by
  rw [radialTilt, Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [sub_nonpos, div_le_one (by positivity)]
  linarith

/-- From the distance `h` on the axis is across the torus. -/
theorem radialTilt_eq_pi_div_two {h u : ℝ} (hh : 0 < h) (hu : h ^ 2 ≤ u) :
    radialTilt h u = Real.pi / 2 := by
  rw [radialTilt, Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith

/-- The units of whole turns are periodic. -/
theorem turnAngle_cos_sin_add_int (j : ℤ) (s : ℝ) (n : ℤ) :
    Real.cos (turnAngle j (s + n)) = Real.cos (turnAngle j s) ∧
      Real.sin (turnAngle j (s + n)) = Real.sin (turnAngle j s) := by
  have h : turnAngle j (s + n) = turnAngle j s + ((j * n : ℤ) : ℝ) * (2 * Real.pi) := by
    simp [turnAngle]
    ring
  rw [h]
  exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩

/-- The turn repeats along the circle. -/
theorem axisTurn_add_int (j : ℤ) (θ : ℝ → ℝ) (q : ℂ × ℂ) (n : ℤ) :
    axisTurn j θ (q.1 + n, q.2) = ((axisTurn j θ q).1 + n, (axisTurn j θ q).2) := by
  obtain ⟨h1, h2⟩ := turnAngle_cos_sin_add_int j q.1.re n
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [axisTurn, tiltedTurn, h1, h2]

/-- Over the points `1 / 2 + n` nothing is turned. -/
theorem axisTurn_of_slice (j : ℤ) (θ : ℝ → ℝ) {q : ℂ × ℂ} {n : ℤ}
    (hq : q.1.re = 1 / 2 + n) : axisTurn j θ q = q := by
  obtain ⟨h1, h2⟩ := turnAngle_cos_sin_add_int j (1 / 2) n
  simp only [turnAngle, sub_self, mul_zero, Real.cos_zero, Real.sin_zero] at h1 h2
  have h := Real.sin_sq_add_cos_sq (θ (q.1.im ^ 2 + normSq q.2))
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp only [axisTurn, tiltedTurn, turnAngle, hq, h1, h2]
  · linear_combination q.1.im * h
  · linear_combination q.2.re * h
  · ring

/-- The coordinates across the torus along the band: the point `(s + i t, d + i ρ)` of the band
over the circle at height `y` is `(s + i (y + d), N + ρ + i t)`. -/
def bandPlace (y N : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (⟨q.1.re, y + q.2.re⟩, ⟨N + q.2.im, q.1.im⟩)

/-- Moving into place is smooth. -/
theorem contDiff_bandPlace (y N : ℝ) : ContDiff ℝ ∞ (bandPlace y N) := by
  have hmk : ∀ {f g : ℂ × ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun q => (⟨f q, g q⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  exact (hmk (reCLM.contDiff.comp contDiff_fst)
    (contDiff_const.add (reCLM.contDiff.comp contDiff_snd))).prodMk
    (hmk (contDiff_const.add (imCLM.contDiff.comp contDiff_snd))
      (imCLM.contDiff.comp contDiff_fst))

/-- Moving into place is a local diffeomorphism. -/
theorem injective_fderiv_bandPlace (y N : ℝ) (q : ℂ × ℂ) :
    Injective (fderiv ℝ (bandPlace y N) q) := by
  set B : ℂ × ℂ → ℂ × ℂ := fun p => (⟨p.1.re, p.2.im⟩, ⟨p.1.im - y, p.2.re - N⟩)
  have hmk : ∀ {f g : ℂ × ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun q => (⟨f q, g q⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  have hB : ContDiff ℝ ∞ B :=
    (hmk (reCLM.contDiff.comp contDiff_fst) (imCLM.contDiff.comp contDiff_snd)).prodMk
      (hmk ((imCLM.contDiff.comp contDiff_fst).sub contDiff_const)
        ((reCLM.contDiff.comp contDiff_snd).sub contDiff_const))
  have h := fderiv_comp q (hB.differentiable (by simp) (bandPlace y N q))
    ((contDiff_bandPlace y N).differentiable (by simp) q)
  rw [show B ∘ bandPlace y N = id from funext fun p => by simp [B, bandPlace], fderiv_id] at h
  intro a b hab
  have := congrArg (fderiv ℝ B (bandPlace y N q)) hab
  rw [← ContinuousLinearMap.comp_apply, ← h, ← ContinuousLinearMap.comp_apply, ← h] at this
  simpa using this

/-! ### The profile -/

/-- The height along the torus of the profile: `τ` up to `1 / 2 - e / 2`, then `1 / 2 - e / 4`. -/
def cornerArc (e τ : ℝ) : ℝ :=
  τ + Real.smoothTransition ((τ - (1 / 2 - e / 2)) / (e / 4)) * (1 / 2 - e / 4 - τ) +
    Real.smoothTransition ((-τ - (1 / 2 - e / 2)) / (e / 4)) * (-(1 / 2 - e / 4) - τ)

/-- The height over the torus of the profile. -/
def cornerRise (e τ : ℝ) : ℝ :=
  (τ - (1 / 2 - e / 2)) * Real.smoothTransition ((τ - (1 / 2 - e / 2)) / (e / 4)) +
    (-τ - (1 / 2 - e / 2)) * Real.smoothTransition ((-τ - (1 / 2 - e / 2)) / (e / 4))

variable {e τ : ℝ}

/-- The profile is smooth. -/
theorem contDiff_cornerArc (e : ℝ) : ContDiff ℝ ∞ (cornerArc e) := by
  unfold cornerArc
  exact (contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_const.sub contDiff_id))).add
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.neg.sub contDiff_const).div_const _)).mul (contDiff_const.sub contDiff_id))

/-- The rise is smooth. -/
theorem contDiff_cornerRise (e : ℝ) : ContDiff ℝ ∞ (cornerRise e) := by
  unfold cornerRise
  exact ((contDiff_id.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))).add
    ((contDiff_id.neg.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.neg.sub contDiff_const).div_const _)))

/-- The profile is odd. -/
theorem cornerArc_neg (e τ : ℝ) : cornerArc e (-τ) = -cornerArc e τ := by
  simp only [cornerArc, neg_neg]
  ring

/-- The rise is even. -/
theorem cornerRise_neg (e τ : ℝ) : cornerRise e (-τ) = cornerRise e τ := by
  simp only [cornerRise, neg_neg]
  ring

private theorem transition_left_eq_zero (he : 0 < e) (he1 : e < 1) (hτ : 0 ≤ τ) :
    Real.smoothTransition ((-τ - (1 / 2 - e / 2)) / (e / 4)) = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- In the flat part the profile is the torus. -/
theorem cornerArc_of_abs_le (he : 0 < e) (hτ : |τ| ≤ 1 / 2 - e / 2) :
    cornerArc e τ = τ ∧ cornerRise e τ = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hτ
  have ha := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (show τ - (1 / 2 - e / 2) ≤ 0 by linarith)
      (show 0 ≤ e / 4 by linarith))
  have hb := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (show -τ - (1 / 2 - e / 2) ≤ 0 by linarith)
      (show 0 ≤ e / 4 by linarith))
  simp only [cornerArc, cornerRise, ha, hb]
  simp

/-- Beyond the corner the profile is straight. -/
theorem cornerArc_of_le (he : 0 < e) (he1 : e < 1) (hτ : 1 / 2 - e / 4 ≤ τ) :
    cornerArc e τ = 1 / 2 - e / 4 ∧ cornerRise e τ = τ - (1 / 2 - e / 2) := by
  have ha := Real.smoothTransition.one_of_one_le
    (show 1 ≤ (τ - (1 / 2 - e / 2)) / (e / 4) by
      rw [le_div_iff₀ (by linarith)]; linarith)
  simp only [cornerArc, cornerRise, ha, transition_left_eq_zero he he1 (show 0 ≤ τ by linarith)]
  constructor <;> ring

/-- The corner stays within `e / 2` of the circle and rises at most `e / 4`. -/
theorem cornerArc_mem (he : 0 < e) (he1 : e < 1) (h1 : 1 / 2 - e / 2 ≤ τ) :
    cornerArc e τ ∈ Icc (1 / 2 - e / 2) (1 / 2 - e / 4) ∧
      cornerRise e τ ∈ Icc 0 (τ - (1 / 2 - e / 2)) := by
  rcases le_total (1 / 2 - e / 4) τ with h | h
  · obtain ⟨ha, hr⟩ := cornerArc_of_le he he1 h
    rw [ha, hr]
    exact ⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩
  have hz := transition_left_eq_zero he he1 (show 0 ≤ τ by linarith)
  set s := Real.smoothTransition ((τ - (1 / 2 - e / 2)) / (e / 4)) with hs
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  simp only [cornerArc, cornerRise, hz, ← hs, zero_mul, mul_zero, add_zero, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The profile never leaves the period of the torus. -/
theorem abs_cornerArc_le (he : 0 < e) (he1 : e < 1) (τ : ℝ) :
    |cornerArc e τ| ≤ 1 / 2 - e / 4 := by
  wlog hτ : 0 ≤ τ generalizing τ
  · simpa [cornerArc_neg] using this (-τ) (by linarith)
  rcases le_total τ (1 / 2 - e / 2) with h | h
  · rw [(cornerArc_of_abs_le he (abs_le.2 ⟨by linarith, h⟩)).1, abs_of_nonneg hτ]
    linarith
  · have := (cornerArc_mem he he1 h).1
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]

/-- The rise up to the end of the corner is small. -/
theorem abs_cornerRise_le (he : 0 < e) (he1 : e < 1) (hτ : |τ| ≤ 1 / 2 - e / 4) :
    |cornerRise e τ| ≤ e / 4 := by
  wlog hτ0 : 0 ≤ τ generalizing τ
  · simpa [cornerRise_neg] using this (τ := -τ) (by rwa [abs_neg]) (by linarith)
  rcases le_total τ (1 / 2 - e / 2) with h | h
  · rw [(cornerArc_of_abs_le he (abs_le.2 ⟨by linarith, h⟩)).2, abs_zero]
    linarith
  · have := (cornerArc_mem he he1 h).2
    rw [abs_of_nonneg this.1]
    linarith [this.2, (abs_le.1 hτ).2]

/-- The profile is immersed. -/
theorem sq_deriv_cornerRise_add_sq_deriv_cornerArc_ne_zero (he : 0 < e) (he1 : e < 1) (τ : ℝ) :
    deriv (cornerRise e) τ ^ 2 + deriv (cornerArc e) τ ^ 2 ≠ 0 := by
  wlog hτ : 0 ≤ τ generalizing τ
  · have hA : deriv (cornerArc e) τ = deriv (cornerArc e) (-τ) := by
      have h := deriv_comp_neg (f := cornerArc e) (x := τ)
      simp only [cornerArc_neg, deriv.fun_neg] at h
      linarith
    have hR : deriv (cornerRise e) τ = -deriv (cornerRise e) (-τ) := by
      have h := deriv_comp_neg (f := cornerRise e) (x := τ)
      simp only [cornerRise_neg] at h
      exact h
    rw [hA, hR, neg_sq]
    exact this (-τ) (by linarith)
  set b := 1 / 2 - e / 2 with hb
  set σ := Real.smoothTransition with hσ
  set u : ℝ := (τ - b) / (e / 4) with hu
  have hd : HasDerivAt σ (deriv σ u) u :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
  have hd1 : HasDerivAt (fun t => σ ((t - b) / (e / 4))) (deriv σ u * (1 / (e / 4))) τ :=
    hd.comp (h := fun t => (t - b) / (e / 4)) τ (((hasDerivAt_id' τ).sub_const b).div_const (e / 4))
  have hzero : (fun t => σ ((-t - b) / (e / 4))) =ᶠ[𝓝 τ] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds (show -b < τ by linarith)] with t ht
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rcases lt_or_ge b τ with h | h
  · have hR : deriv (cornerRise e) τ = 1 * σ u + (τ - b) * (deriv σ u * (1 / (e / 4))) := by
      refine ((((hasDerivAt_id τ).sub_const b).mul hd1).congr_of_eventuallyEq ?_).deriv
      filter_upwards [hzero] with t ht
      simp only [cornerRise, Pi.mul_apply, id_eq, ← hσ, ← hb, ht, mul_zero, add_zero]
    have hpos : 0 < σ u := Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))
    have hnn : 0 ≤ deriv σ u := Real.smoothTransition.monotone.deriv_nonneg
    have : 0 < deriv (cornerRise e) τ := by
      rw [hR]
      have : 0 ≤ (τ - b) * (deriv σ u * (1 / (e / 4))) :=
        mul_nonneg (by linarith) (mul_nonneg hnn (by positivity))
      linarith
    positivity
  · have hu0 : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hv0 : σ u = 0 := Real.smoothTransition.zero_of_nonpos hu0
    have hdu : deriv σ u = 0 :=
      IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => by
        rw [hv0]; exact Real.smoothTransition.nonneg t)
    have hA : deriv (cornerArc e) τ = 1 := by
      have h1 := (hasDerivAt_id τ).add (hd1.mul ((hasDerivAt_id τ).const_sub (1 / 2 - e / 4)))
      refine ((h1.congr_of_eventuallyEq ?_).congr_deriv ?_).deriv
      · filter_upwards [hzero] with t ht
        simp only [cornerArc, Pi.add_apply, Pi.mul_apply, id_eq, ← hσ, ← hb, ht, zero_mul, add_zero]
      · simp only [id_eq, ← hu, hv0, hdu]; simp
    rw [hA]
    positivity

/-! ### The band -/

/-- A strip thickened by a normal field: over `x + i τ` the core is `(x + i g, F)`, the fibre
coordinate `v` goes along the second axis of the fibre and the normal `(p, -g')`. -/
def normalStrip (g F p : ℝ → ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (⟨q.1.re, g q.1.im + q.2.im * p q.1.im⟩, ⟨F q.1.im - q.2.im * deriv g q.1.im, q.2.re⟩)

/-- A thickened strip is smooth. -/
theorem contDiff_normalStrip {g F p : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hF : ContDiff ℝ ∞ F)
    (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (normalStrip g F p) := by
  have hmk : ∀ {f g : ℂ × ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun q => (⟨f q, g q⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  have ht : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.1.im := imCLM.contDiff.comp contDiff_fst
  have ha : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.2.im := imCLM.contDiff.comp contDiff_snd
  exact (hmk (reCLM.contDiff.comp contDiff_fst) ((hg.comp ht).add (ha.mul (hp.comp ht)))).prodMk
    (hmk ((hF.comp ht).sub (ha.mul (((contDiff_infty_iff_deriv.1 hg).2).comp ht)))
      (reCLM.contDiff.comp contDiff_snd))

/-- A strip is a local diffeomorphism along its core where the normal is transverse to it. -/
theorem injective_fderiv_normalStrip {g F p : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hF : ContDiff ℝ ∞ F) (hp : ContDiff ℝ ∞ p) (ζ : ℂ)
    (h : deriv g ζ.im ^ 2 + deriv F ζ.im * p ζ.im ≠ 0) :
    Injective (fderiv ℝ (normalStrip g F p) (ζ, 0)) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  set c : ℝ → ℂ × ℂ := fun s => (ζ, 0) + s • d with hc
  have hQ : HasDerivAt (fun s => normalStrip g F p (c s)) (0 : ℂ × ℂ) 0 := by
    have h1 := ((contDiff_normalStrip hg hF hp).differentiable (by simp) (ζ, 0)).hasFDerivAt
    have hc' : HasDerivAt c d 0 := by
      simpa [hc] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add ((ζ, 0) : ℂ × ℂ)
    have := h1.comp_hasDerivAt_of_eq (0 : ℝ) hc' (by simp [hc])
    rwa [hd] at this
  have hfst := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hQ
  have hsnd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hQ
  have h11 := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfst
  have h12 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfst
  have h21 := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsnd
  have h22 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsnd
  simp only [Function.comp_def, normalStrip, hc, ContinuousLinearMap.coe_fst', reCLM_apply,
    imCLM_apply, ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, add_re, add_im, zero_add, real_smul, re_ofReal_mul,
    im_ofReal_mul, map_zero] at h11 h12 h21 h22
  have hline : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hlin : ∀ b : ℝ, HasDerivAt (fun s : ℝ => s * b) b 0 := fun b => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
  have hcomp : ∀ {k : ℝ → ℝ}, ContDiff ℝ ∞ k →
      HasDerivAt (fun s : ℝ => k (ζ.im + s * d.1.im)) (deriv k ζ.im * d.1.im) 0 := fun {k} hk =>
    ((hk.differentiable (by simp) ζ.im).hasDerivAt).comp_of_eq (0 : ℝ) (hline _ _) (by simp)
  have e11 : d.1.re = 0 := (hline ζ.re d.1.re).unique h11
  have e12 := (((hcomp hg).add ((hlin d.2.im).mul (hcomp hp))).unique h12)
  have e21 := (((hcomp hF).sub ((hlin d.2.im).mul
    (hcomp (contDiff_infty_iff_deriv.1 hg).2))).unique h21)
  have e22 : d.2.re = 0 := (hlin d.2.re).unique h22
  simp only [zero_mul, add_zero] at e12 e21
  have ha : d.2.im = 0 := by
    have : d.2.im * (deriv g ζ.im ^ 2 + deriv F ζ.im * p ζ.im) = 0 := by
      linear_combination deriv F ζ.im * e12 - deriv g ζ.im * e21
    exact (mul_eq_zero.1 this).resolve_right h
  have ht : d.1.im = 0 := by
    rw [ha] at e12 e21
    simp only [zero_mul, add_zero, sub_zero] at e12 e21
    by_contra hne
    exact h (by simp [(mul_eq_zero.1 e12).resolve_right hne, (mul_eq_zero.1 e21).resolve_right hne])
  exact Prod.ext (Complex.ext e11 ht) (Complex.ext e22 ha)

/-- The offset of the band from the circle `y = 1 / 2`, chosen so that it is `∓ e / 4` on the two
walls. -/
def bandOffset (e τ : ℝ) : ℝ := -(e / (4 * (1 / 2 - e / 4))) * cornerArc e τ

/-- The height about which the band is turned. -/
def bandHeight (e τ : ℝ) : ℝ := 1 + cornerArc e τ / (2 * (1 / 2 - e / 4))

/-- **The thickened band** in coordinates `(z, w)` of the torus. -/
def bandMap (j : ℤ) (h N e : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  bandPlace (bandHeight e q.1.im) N (axisTurn j (radialTilt h)
    (normalStrip (cornerRise e) (bandOffset e) (deriv (cornerArc e)) q))

/-- The offset is smooth. -/
theorem contDiff_bandOffset (e : ℝ) : ContDiff ℝ ∞ (bandOffset e) :=
  contDiff_const.mul (contDiff_cornerArc e)

/-- The band is smooth. -/
theorem contDiff_bandMap (j : ℤ) (h N e : ℝ) : ContDiff ℝ ∞ (bandMap j h N e) := by
  have hS := (contDiff_axisTurn j (contDiff_radialTilt h)).comp (contDiff_normalStrip
    (contDiff_cornerRise e) (contDiff_bandOffset e) (contDiff_infty_iff_deriv.1
      (contDiff_cornerArc e)).2)
  have hmk : ∀ {f g : ℂ × ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun q => (⟨f q, g q⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  have hy : ContDiff ℝ ∞ fun q : ℂ × ℂ => bandHeight e q.1.im :=
    contDiff_const.add (((contDiff_cornerArc e).comp
      (imCLM.contDiff.comp contDiff_fst)).div_const _)
  exact (hmk (reCLM.contDiff.comp (contDiff_fst.comp hS))
    (hy.add (reCLM.contDiff.comp (contDiff_snd.comp hS)))).prodMk
    (hmk (contDiff_const.add (imCLM.contDiff.comp (contDiff_snd.comp hS)))
      (imCLM.contDiff.comp (contDiff_fst.comp hS)))

/-- The band repeats along the circle. -/
theorem bandMap_add_int (j : ℤ) (h N e : ℝ) (q : ℂ × ℂ) (n : ℤ) :
    bandMap j h N e (q.1 + n, q.2) = ((bandMap j h N e q).1 + n, (bandMap j h N e q).2) := by
  have hs : normalStrip (cornerRise e) (bandOffset e) (deriv (cornerArc e)) (q.1 + n, q.2) =
      ((normalStrip (cornerRise e) (bandOffset e) (deriv (cornerArc e)) q).1 + n,
        (normalStrip (cornerRise e) (bandOffset e) (deriv (cornerArc e)) q).2) :=
    Prod.ext (Complex.ext (by simp [normalStrip]) (by simp [normalStrip]))
      (Complex.ext (by simp [normalStrip]) (by simp [normalStrip]))
  simp only [bandMap, hs, axisTurn_add_int]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [bandPlace]

variable {j : ℤ} {h N : ℝ}

/-- The height of the torus under an unturned point. -/
theorem bandHeight_add_bandOffset (he1 : e < 1) (τ : ℝ) :
    bandHeight e τ + bandOffset e τ = 1 + cornerArc e τ := by
  have hM : (1 / 2 - e / 4 : ℝ) ≠ 0 := by linarith
  simp only [bandHeight, bandOffset]
  field_simp
  ring_nf
  have h4 : (4 - e * 2 : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- Near the circle the band is the strip over `y = 1`, turned in the torus. -/
theorem bandMap_eq_of_le (hh : 0 < h) (he1 : e < 1) {q : ℂ × ℂ}
    (hq : (normalStrip (cornerRise e) (bandOffset e) (deriv (cornerArc e)) q).1.im ^ 2 +
      normSq (normalStrip (cornerRise e) (bandOffset e) (deriv (cornerArc e)) q).2 ≤ h ^ 2 / 3) :
    bandMap j h N e q = bandPlace 1 N (axisTurn j (fun _ => 0)
      (normalStrip (cornerRise e) (cornerArc e) (deriv (cornerArc e)) q)) := by
  have hz := radialTilt_eq_zero hh hq
  simp only [bandMap, axisTurn, hz]
  have := bandHeight_add_bandOffset he1 q.1.im
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [bandPlace, normalStrip, tiltedTurn]
  linarith

/-- In the flat part the band is the torus, with the fibre turned. -/
theorem bandMap_eq_of_flat (hh : 0 < h) (he : 0 < e) (he1 : e < 1) {ζ v : ℂ}
    (hζ : |ζ.im| < 1 / 2 - e / 2) (hv : v.im ^ 2 + ((e / 2) ^ 2 + v.re ^ 2) ≤ h ^ 2 / 3) :
    bandMap j h N e (ζ, v) =
      (ζ + I, (N : ℂ) + exp (-(turnAngle j ζ.re : ℝ) * I) * v) := by
  obtain ⟨ha, hr⟩ := cornerArc_of_abs_le he hζ.le
  have hev : ∀ᶠ t in 𝓝 ζ.im, |t| ≤ 1 / 2 - e / 2 :=
    (continuous_abs.tendsto ζ.im).eventually (eventually_le_nhds hζ)
  have hda : deriv (cornerArc e) ζ.im = 1 :=
    ((hasDerivAt_id ζ.im).congr_of_eventuallyEq
      (hev.mono fun t ht => (cornerArc_of_abs_le he ht).1)).deriv
  have hdr : deriv (cornerRise e) ζ.im = 0 :=
    ((hasDerivAt_const ζ.im (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun t ht => (cornerArc_of_abs_le he ht).2)).deriv
  rw [bandMap_eq_of_le hh he1]
  · refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [bandPlace, axisTurn, normalStrip, tiltedTurn, ha, hr, hda, hdr, exp_re, exp_im] <;>
      ring
  · have hM : (0 : ℝ) < 1 / 2 - e / 4 := by linarith
    have hoff : bandOffset e ζ.im ^ 2 ≤ (e / 2) ^ 2 := by
      rw [bandOffset, ha, sq_le_sq, abs_mul, abs_neg, abs_of_pos (show 0 < e / 2 by linarith),
        abs_of_pos (show 0 < e / (4 * (1 / 2 - e / 4)) by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg ζ.im]
    simp only [normalStrip, hr, hda, hdr, normSq_apply]
    nlinarith

/-- **The band is immersed.** -/
theorem injective_fderiv_bandMap (hh : 0 < h) (he : 0 < e) (he1 : e < 1) (heh : e < h) (ζ : ℂ) :
    Injective (fderiv ℝ (bandMap j h N e) (ζ, 0)) := by
  have hM : (0 : ℝ) < 1 / 2 - e / 4 := by linarith
  have hcomp : ∀ (y : ℝ) (θ F : ℝ → ℝ), ContDiff ℝ ∞ θ → ContDiff ℝ ∞ F →
      deriv (cornerRise e) ζ.im ^ 2 + deriv F ζ.im * deriv (cornerArc e) ζ.im ≠ 0 →
      bandMap j h N e =ᶠ[𝓝 (ζ, 0)] (fun q => bandPlace y N (axisTurn j θ
        (normalStrip (cornerRise e) F (deriv (cornerArc e)) q))) →
      Injective (fderiv ℝ (bandMap j h N e) (ζ, 0)) := by
    intro y θ F hθ hF hne heq
    have hp := (contDiff_infty_iff_deriv.1 (contDiff_cornerArc e)).2
    have hS := contDiff_normalStrip (contDiff_cornerRise e) hF hp
    rw [heq.fderiv_eq]
    erw [fderiv_comp (ζ, (0 : ℂ)) ((contDiff_bandPlace y N).differentiable (by simp) _)
      (((contDiff_axisTurn j hθ).comp hS).differentiable (by simp) _),
      fderiv_comp (ζ, (0 : ℂ)) ((contDiff_axisTurn j hθ).differentiable (by simp) _)
        (hS.differentiable (by simp) _)]
    exact (injective_fderiv_bandPlace y N _).comp ((injective_fderiv_axisTurn j hθ _).comp
      (injective_fderiv_normalStrip (contDiff_cornerRise e) hF hp ζ hne))
  rcases lt_or_ge (1 / 2 - e / 4) |ζ.im| with hbig | hsmall
  · -- on the walls the band turns about a circle
    obtain ⟨σ, hσ, hev⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ᶠ t in 𝓝 ζ.im,
        cornerArc e t = cornerArc e ζ.im ∧
          cornerRise e t = σ * t - (1 / 2 - e / 2) := by
      rcases lt_abs.1 hbig with h1 | h1
      · refine ⟨1, one_ne_zero, ?_⟩
        filter_upwards [eventually_gt_nhds h1] with t ht
        rw [(cornerArc_of_le he he1 h1.le).1, one_mul]
        exact cornerArc_of_le he he1 ht.le
      · refine ⟨-1, by norm_num, ?_⟩
        filter_upwards [eventually_lt_nhds (show ζ.im < -(1 / 2 - e / 4) by linarith)] with t ht
        obtain ⟨ha, hr⟩ := cornerArc_of_le he he1 (show 1 / 2 - e / 4 ≤ -t by linarith)
        have hb := (cornerArc_of_le he he1 h1.le).1
        rw [cornerArc_neg] at ha hb
        rw [cornerRise_neg] at hr
        exact ⟨by linarith, by linarith⟩
    have hdr : deriv (cornerRise e) ζ.im = σ := by
      refine ((((hasDerivAt_id ζ.im).const_mul σ).sub_const (1 / 2 - e / 2)).congr_of_eventuallyEq
        (hev.mono fun t ht => ht.2)).deriv.trans (by simp)
    have hdF : deriv (bandOffset e) ζ.im = 0 :=
      ((hasDerivAt_const ζ.im (bandOffset e ζ.im)).congr_of_eventuallyEq
        (hev.mono fun t ht => by simp [bandOffset, ht.1])).deriv
    refine hcomp (bandHeight e ζ.im) (radialTilt h) (bandOffset e) (contDiff_radialTilt h)
      (contDiff_bandOffset e) (by rw [hdr, hdF, zero_mul, add_zero]; positivity) ?_
    have hc : Tendsto (fun q : ℂ × ℂ => q.1.im) (𝓝 (ζ, 0)) (𝓝 ζ.im) :=
      (continuous_im.comp continuous_fst).tendsto _
    filter_upwards [hc.eventually hev] with q hq
    simp [bandMap, bandHeight, hq.1]
  · -- near the torus the turn keeps the torus
    refine hcomp 1 (fun _ => 0) (cornerArc e) contDiff_const (contDiff_cornerArc e) ?_ ?_
    · rw [← sq]
      exact sq_deriv_cornerRise_add_sq_deriv_cornerArc_ne_zero he he1 _
    · set S := normalStrip (cornerRise e) (bandOffset e) (deriv (cornerArc e))
      have hS : Continuous S := (contDiff_normalStrip (contDiff_cornerRise e)
        (contDiff_bandOffset e) (contDiff_infty_iff_deriv.1 (contDiff_cornerArc e)).2).continuous
      have hc : Continuous fun q : ℂ × ℂ => (S q).1.im ^ 2 + normSq (S q).2 :=
        ((continuous_im.comp (continuous_fst.comp hS)).pow 2).add
          (continuous_normSq.comp (continuous_snd.comp hS))
      have h0 : (S (ζ, 0)).1.im ^ 2 + normSq (S (ζ, 0)).2 < h ^ 2 / 3 := by
        have h1 := abs_cornerRise_le he he1 hsmall
        have h2 : bandOffset e ζ.im ^ 2 ≤ (e / 4) ^ 2 := by
          rw [bandOffset, sq_le_sq, abs_mul, abs_neg, abs_of_pos (show 0 < e / 4 by linarith),
            abs_of_pos (show 0 < e / (4 * (1 / 2 - e / 4)) by positivity), div_mul_eq_mul_div,
            div_le_iff₀ (by positivity)]
          nlinarith [abs_cornerArc_le he he1 ζ.im]
        have h3 : cornerRise e ζ.im ^ 2 ≤ (e / 4) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        simp only [S, normalStrip, normSq_apply, zero_im, zero_re, zero_mul, add_zero, sub_zero,
          mul_zero]
        nlinarith
      filter_upwards [(hc.tendsto _).eventually (eventually_le_nhds h0)] with q hq
      exact bandMap_eq_of_le hh he1 hq

end DiscEmbedding
