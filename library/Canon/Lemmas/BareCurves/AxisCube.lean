/-
Lemmas only: a cube with a piece of a framed curve for its axis.
-/
import Canon.Lemmas.BareCurves.FieldTurns
import Canon.Lemmas.BareCurves.LinkMoves
import Canon.Lemmas.Homfly.Writhe.Twist

/-!
# A cube round a piece of a framed curve

The tube round a short piece of a framed closed curve is an oriented cube, with the piece for its
axis and the normal part of the field for its vertical. The other curves miss it. So a field that
makes `k` turns on the piece shows the strand with `k` turns.

## Main definitions

* `BareCurves.curveTube c p q`: the tube round the curve `c` with the fields `p` and `q`.
* `BareCurves.axisCube γ f j l`: the cube round a piece of the curve `j`.

## Main results

* `BareCurves.exists_axisChart`: small tubes are oriented cubes that miss the other curves.
* `BareCurves.showsPicture_twistedStrand`: the picture of a turned field.

This file contains definitions for lemmas only.
-/

open Function Homfly Set Skein Topology Knot SkeinStructure.BandBridge
open Homfly.Writhe (axisStrand)
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A smooth map of space that preserves the orientation at a point gives small oriented cubes. -/
theorem exists_isChartIn_of_preservesAt {ψ : R3 → R3} (hψ : ContDiff ℝ ∞ ψ)
    (h0 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) ψ 0)
    {U V : Set R3} (hU : U ∈ 𝓝 (ψ 0)) (hV : V ∈ 𝓝 0) (hVi : InjOn ψ V) :
    ∃ l₀ > (0 : ℝ), ∀ l, 0 < l → l ≤ l₀ → (IsChartIn U fun p => ψ (l • ballCompress 1 p)) ∧
      ∀ p, l • ballCompress 1 p ∈ V := by
  have hcont : Continuous fun q : R3 => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ ψ q (EuclideanSpace.single j (1 : ℝ)) :=
    (Manifold.continuous_basis_det _).comp (continuous_pi fun j =>
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at h0
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hV
    (hcont.continuousAt.eventually_const_lt h0)) (hψ.continuous.continuousAt.preimage_mem_nhds hU))
  have hin : ∀ l, 0 < l → l ≤ ρ / 8 → ∀ p, l • ballCompress 1 p ∈ Metric.ball (0 : R3) ρ := by
    intro l hl hl' p
    have h1 : ‖ballCompress 1 p‖ < 8 := by
      rw [← abs_of_nonneg (norm_nonneg (ballCompress 1 p)),
        ← abs_of_pos (show (0 : ℝ) < 8 by norm_num), ← sq_lt_sq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three]
      have h2 : ∀ k, ‖ballCompress 1 p k‖ ^ 2 ≤ 16 := fun k => by
        have h3 := abs_ballCompress_lt one_pos p k
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (ballCompress 1 p k)]
      linarith [h2 0, h2 1, h2 2]
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hl.le]
    nlinarith [norm_nonneg (ballCompress 1 p)]
  have hl1 : ∀ l : ℝ, ContDiff ℝ ∞ fun p : R3 => l • p := fun l => contDiff_id.const_smul l
  refine ⟨ρ / 8, by positivity, fun l hl hl' => ⟨⟨⟨?_, fun x => ?_, fun p hp p' hp' h => ?_⟩, ?_⟩,
    fun p => (hsub (hin l hl hl' p)).1.1⟩⟩
  · exact (hψ.comp ((hl1 l).comp (contDiff_ballCompress 1))).contMDiff
  · have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) ψ
        (l • ballCompress 1 x) := by
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
      exact (hsub (hin l hl hl' x)).1.2
    have h2 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (fun p : R3 => l • p) (ballCompress 1 x) := by
      have e : fderiv ℝ (fun p : R3 => l • p) (ballCompress 1 x) =
          l • ContinuousLinearMap.id ℝ R3 := ((hasFDerivAt_id _).const_smul l).fderiv
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, e, Module.Basis.det_apply]
      simp [Matrix.det_fin_three, Module.Basis.toMatrix_apply]
      positivity
    exact Manifold.Orientation.PreservesAt.comp (f := fun p => l • ballCompress 1 p) (g := ψ) h1
      (Manifold.Orientation.PreservesAt.comp (f := ballCompress 1) (g := fun p => l • p) h2
        (preserves_ballCompress one_pos x) ((hl1 l).contMDiff.mdifferentiableAt (by simp))
        ((contDiff_ballCompress 1).contMDiff.mdifferentiableAt (by simp)))
      (hψ.contMDiff.mdifferentiableAt (by simp))
      (((hl1 l).comp (contDiff_ballCompress 1)).contMDiff.mdifferentiableAt (by simp))
  · have h1 := hVi (hsub (hin l hl hl' p)).1.1 (hsub (hin l hl hl' p')).1.1 h
    have h2 := smul_right_injective R3 hl.ne' h1
    rwa [ballCompress_of_mem_standardBall one_pos hp, ballCompress_of_mem_standardBall one_pos hp']
      at h2
  · rintro _ ⟨p, hp, rfl⟩
    exact (hsub (hin l hl hl' p)).2

/-- The compression of space has the identity for its derivative in the cube. -/
theorem fderiv_ballCompress_of_mem {x : R3} (hx : x ∈ standardBall) (v : R3) :
    fderiv ℝ (ballCompress 1) x v = v := by
  ext k
  have h := abs_le.1 (hx k)
  rw [fderiv_ballCompress_apply, (hasDerivAt_compressLine one_pos (x k)).deriv,
    deriv_unitSquash_of_nonpos (by linarith), deriv_unitSquash_of_nonpos (by linarith)]
  ring

/-- The tube round the curve `c` with the fields `p` and `q`. -/
def curveTube (c p q : ℝ → R3) (v : R3) : R3 :=
  c (v 0) + v 1 • p (v 0) + v 2 • q (v 0)

/-- The tube is smooth. -/
theorem contDiff_curveTube {c p q : ℝ → R3} (hc : ContDiff ℝ ∞ c) (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (curveTube c p q) := by
  have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : R3 => v k := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
  exact ((hc.comp (h 0)).add ((h 1).smul (hp.comp (h 0)))).add ((h 2).smul (hq.comp (h 0)))

/-- The derivative of the tube on its axis. -/
theorem fderiv_curveTube {c p q : ℝ → R3} (hc : Differentiable ℝ c) (hp : Differentiable ℝ p)
    (hq : Differentiable ℝ q) (x : ℝ) (v : R3) :
    fderiv ℝ (curveTube c p q) (axisStrand x) v = v 0 • deriv c x + v 1 • p x + v 2 • q x := by
  have h : ∀ k : Fin 3, HasFDerivAt (fun v : R3 => v k) (EuclideanSpace.proj k : R3 →L[ℝ] ℝ)
      (axisStrand x) := fun k => (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt
  have hk : ∀ {e : ℝ → R3}, Differentiable ℝ e → HasFDerivAt (fun v : R3 => e (v 0))
      ((fderiv ℝ e (axisStrand x 0)).comp (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ))
      (axisStrand x) :=
    fun {e} he => HasFDerivAt.comp (g := e) (axisStrand x) (he _).hasFDerivAt (h 0)
  have h' := ((hk hc).add ((h 1).smul (hk hp))).add ((h 2).smul (hk hq))
  have e : fderiv ℝ (curveTube c p q) (axisStrand x) = _ := HasFDerivAt.fderiv h'
  rw [e]
  simp [axisStrand, fderiv_eq_smul_deriv]

variable {F : Set ℂ} {n : ℕ} {γ f : Fin n → ℝ → R3}

/-- A point of closed curves has a neighbourhood that only a short piece of one curve meets. -/
theorem exists_nhds_forall_mem (h : IsCurvesIn F γ f) (j : Fin n) {η : ℝ} (hη : 0 < η) :
    ∃ U ∈ 𝓝 (γ j 0), ∀ i t, γ i t ∈ U → i = j ∧ ∃ m : ℤ, |t - m| < η := by
  classical
  let S : Fin n → Set ℝ := fun i => if i = j then Icc η (1 - η) else Icc 0 1
  have hS : ∀ i, IsCompact (S i) := fun i => by
    by_cases hi : i = j <;> simp only [S, hi, if_true, if_false] <;> exact isCompact_Icc
  have hC : IsClosed (⋃ i, γ i '' S i) := isClosed_iUnion_of_finite fun i =>
    ((hS i).image (h.1.contDiff i).continuous).isClosed
  refine ⟨_, hC.isOpen_compl.mem_nhds fun h0 => ?_, fun i t ht => ?_⟩
  · obtain ⟨i, s, hs, e⟩ := mem_iUnion.1 h0
    obtain ⟨rfl, k, hk⟩ := h.1.inj i j s 0 e
    simp only [S, if_true] at hs
    rw [sub_zero] at hk
    subst hk
    have h1 : (0 : ℝ) < k := hη.trans_le hs.1
    have h2 : (k : ℝ) < 1 := by linarith [hs.2]
    norm_cast at h1 h2
    omega
  · have e : γ i t = γ i (Int.fract t) := by
      have := (h.1.periodic i).sub_int_mul_eq ⌊t⌋ (x := t)
      rw [mul_one] at this
      exact this.symm
    have hf : Int.fract t ∉ S i := fun hf => ht (mem_iUnion.2 ⟨i, _, hf, e.symm⟩)
    have h0 := Int.fract_nonneg t
    have h1 := Int.fract_lt_one t
    by_cases hi : i = j
    · refine ⟨hi, ?_⟩
      simp only [S, hi, if_true, mem_Icc, not_and_or, not_le] at hf
      rw [Int.fract] at hf h0 h1
      rcases hf with hf | hf
      · exact ⟨⌊t⌋, by rwa [abs_of_nonneg h0]⟩
      · refine ⟨⌊t⌋ + 1, ?_⟩
        push_cast
        rw [abs_lt]
        constructor <;> linarith
    · simp only [S, hi, if_false] at hf
      exact absurd ⟨h0, h1.le⟩ hf

/-- A tube round a short piece of one of the curves is a cube that misses the others. -/
theorem exists_axisChart (h : IsCurvesIn F γ f) (j : Fin n) {p q : ℝ → R3}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (h0 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (curveTube (γ j) p q) 0) :
    ∃ l > (0 : ℝ), 6 * l < 1 ∧
      IsChartIn (thickening F) (fun v => curveTube (γ j) p q (l • ballCompress 1 v)) ∧
      ∀ i t, γ i t ∈ (fun v => curveTube (γ j) p q (l • ballCompress 1 v)) '' standardBall →
        i = j ∧ ∃ m : ℤ, |t - m| ≤ 3 * l := by
  have hψ := contDiff_curveTube (h.1.contDiff j) hp hq
  have hax : ∀ s, curveTube (γ j) p q (axisStrand s) = γ j s := fun s => by
    simp [curveTube, axisStrand]
  have hz : axisStrand 0 = 0 := by
    ext k; fin_cases k <;> simp [axisStrand]
  have hinj : Injective (fderiv ℝ (curveTube (γ j) p q) 0) := by
    rw [← mfderiv_eq_fderiv]
    exact injective_mfderiv_of_preservesAt h0
  obtain ⟨V, hV, hVi⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt
    (hψ.contDiffAt.hasStrictFDerivAt (by simp)) hinj
  have hcont : Continuous axisStrand :=
    (BallCurve.contDiff_vec contDiff_id contDiff_const contDiff_const).continuous
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.1
    (hcont.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (axisStrand 0) by rwa [hz]))
  obtain ⟨U, hU, hUj⟩ := exists_nhds_forall_mem h j hη
  obtain ⟨l₀, hl₀, hl⟩ := exists_isChartIn_of_preservesAt hψ h0
    (Filter.inter_mem (show U ∈ 𝓝 (curveTube (γ j) p q 0) by rwa [← hz, hax])
      ((isOpen_thickening F).mem_nhds (by rw [← hz, hax]; exact h.2 j 0))) hV hVi
  obtain ⟨hφ, hφV⟩ := hl (min l₀ (1 / 7)) (by positivity) (min_le_left _ _)
  refine ⟨min l₀ (1 / 7), by positivity, ?_, ⟨hφ.1, hφ.2.trans inter_subset_right⟩,
    fun i t ht => ?_⟩
  · linarith [min_le_right l₀ (1 / 7)]
  · obtain ⟨rfl, m, hm⟩ := hUj i t (hφ.2 ht).1
    refine ⟨rfl, m, ?_⟩
    obtain ⟨v, hv, e⟩ := ht
    have e1 : γ i t = γ i (t - m) := by
      have := (h.1.periodic i).sub_int_mul_eq m (x := t)
      rw [mul_one] at this
      exact this.symm
    have e2 := hVi (hφV v) (hηV (show t - m ∈ Metric.ball 0 η by simpa using hm))
      (e.trans (e1.trans (hax _).symm))
    have e3 := congrArg (fun w : R3 => w 0) e2
    rw [ballCompress_of_mem_standardBall one_pos hv] at e3
    have e4 : t - m = min l₀ (1 / 7) * v 0 := by simpa [axisStrand] using e3.symm
    rw [e4, abs_mul, abs_of_pos (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hv 0) (by positivity)

/-- The cube round a piece of the curve has the piece for its axis. -/
theorem axisChart_axisStrand {c p q : ℝ → R3} {l x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    curveTube c p q (l • ballCompress 1 (axisStrand x)) = c (l * x) := by
  rw [ballCompress_of_mem_standardBall one_pos ((Writhe.axisStrand_mem_iff x).2 hx)]
  simp [curveTube, axisStrand]

/-- The derivative of the cube on its axis. -/
theorem fderiv_axisChart {c p q : ℝ → R3} (hc : ContDiff ℝ ∞ c) (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) {l x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) (v : R3) :
    fderiv ℝ (fun v => curveTube c p q (l • ballCompress 1 v)) (axisStrand x) v =
      l • (v 0 • deriv c (l * x) + v 1 • p (l * x) + v 2 • q (l * x)) := by
  have hb := (Writhe.axisStrand_mem_iff x).2 hx
  have h1 : HasFDerivAt (fun v => l • ballCompress 1 v)
      (l • fderiv ℝ (ballCompress 1) (axisStrand x)) (axisStrand x) :=
    ((contDiff_ballCompress 1).differentiable (by simp) _).hasFDerivAt.const_smul l
  have e : l • ballCompress 1 (axisStrand x) = axisStrand (l * x) := by
    rw [ballCompress_of_mem_standardBall one_pos hb]
    ext k
    fin_cases k <;> simp [axisStrand]
  have h2 := HasFDerivAt.comp (g := curveTube c p q) (axisStrand x)
    ((contDiff_curveTube hc hp hq).differentiable (by simp) _).hasFDerivAt h1
  have h3 : fderiv ℝ (fun v => curveTube c p q (l • ballCompress 1 v)) (axisStrand x) = _ :=
    HasFDerivAt.fderiv h2
  rw [h3, e, ContinuousLinearMap.comp_apply, smul_apply,
    fderiv_ballCompress_of_mem hb, map_smul,
    fderiv_curveTube (hc.differentiable (by simp)) (hp.differentiable (by simp))
      (hq.differentiable (by simp))]

/-- The frame of a curve by its normal field has the orientation of space. -/
theorem preservesAt_curveTube (h : IsCurvesIn F γ f) (j : Fin n) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (curveTube (γ j)
        (fun t => -normalQuarter (deriv (γ j) t) (normalPart (deriv (γ j) t) (f j t)))
        fun t => normalPart (deriv (γ j) t) (f j t)) 0 := by
  have hT : ContDiff ℝ ∞ (deriv (γ j)) := (h.1.contDiff j).deriv'
  have hν := contDiff_normalPart hT (h.1.contDiff_field j) (h.1.deriv_ne j)
  have hQ := (contDiff_normalQuarter hT hν (h.1.deriv_ne j)).neg
  have hz : (0 : R3) = axisStrand 0 := by
    ext k; fin_cases k <;> simp [axisStrand]
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hz]
  have e : (fun k : Fin 3 => fderiv ℝ (curveTube (γ j)
        (fun t => -normalQuarter (deriv (γ j) t) (normalPart (deriv (γ j) t) (f j t)))
        fun t => normalPart (deriv (γ j) t) (f j t)) (axisStrand 0)
          (EuclideanSpace.single k (1 : ℝ))) =
      ![deriv (γ j) 0, -normalQuarter (deriv (γ j) 0) (normalPart (deriv (γ j) 0) (f j 0)),
        normalPart (deriv (γ j) 0) (f j 0)] := by
    funext k
    rw [fderiv_curveTube ((h.1.contDiff j).differentiable (by simp)) (hQ.differentiable (by simp))
      (hν.differentiable (by simp))]
    fin_cases k <;> simp
  obtain ⟨hT0, hν0⟩ := normalPart_ne_zero_of_indep (h.1.indep j 0)
  have h1 := normalQuarter_normalQuarter hT0 (inner_normalPart hT0 (f j 0))
  rw [e, basisFun_det_eq_inner_cross]
  generalize normalPart (deriv (γ j) 0) (f j 0) = ν at h1 hν0 ⊢
  generalize deriv (γ j) 0 = T at h1 hT0 ⊢
  have h2 : cross T (-normalQuarter T ν) = ‖T‖ • ν := by
    have h3 := cross_add_smul T (normalQuarter T ν) 0 (-1) 0
    rw [zero_smul, zero_smul, add_zero, add_zero, neg_one_smul, neg_one_smul] at h3
    have h4 : cross T (normalQuarter T ν) = ‖T‖ • normalQuarter T (normalQuarter T ν) := by
      show _ = ‖T‖ • (‖T‖⁻¹ • cross T (normalQuarter T ν))
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hT0), one_smul]
    rw [h3, h4, h1, smul_neg, neg_neg]
  rw [h2, real_inner_smul_left]
  exact mul_pos (norm_pos_iff.2 hT0) (real_inner_self_pos.2 hν0)

/-- The cube round a piece of the curve `j`, with the normal part of the field for its vertical. -/
def axisCube (γ f : Fin n → ℝ → R3) (j : Fin n) (l : ℝ) (v : R3) : R3 :=
  curveTube (γ j) (fun t => -normalQuarter (deriv (γ j) t) (normalPart (deriv (γ j) t) (f j t)))
    (fun t => normalPart (deriv (γ j) t) (f j t)) (l • ballCompress 1 v)

/-- The field of a twist in the cube is the turned field. -/
theorem fderiv_axisCube_twistFrame (h : IsCurvesIn F γ f) (j : Fin n) {l x : ℝ}
    (hx : x ∈ Icc (-3 : ℝ) 3) (k : ℤ) :
    fderiv ℝ (axisCube γ f j l) (axisStrand x) (twistFrame k x) =
      l • normalRot (deriv (γ j) (l * x)) (normalPart (deriv (γ j) (l * x)) (f j (l * x)))
        (Writhe.twistTurn k x) := by
  have hT : ContDiff ℝ ∞ (deriv (γ j)) := (h.1.contDiff j).deriv'
  have hν := contDiff_normalPart hT (h.1.contDiff_field j) (h.1.deriv_ne j)
  have hQ := (contDiff_normalQuarter hT hν (h.1.deriv_ne j)).neg
  refine (fderiv_axisChart (h.1.contDiff j) hQ hν hx _).trans ?_
  congr 1
  simp [twistFrame, normalRot, Writhe.twistTurn]
  abel

/-- The velocity of the axis of the cube. -/
theorem fderiv_axisCube_deriv (h : IsCurvesIn F γ f) (j : Fin n) {l x : ℝ}
    (hx : x ∈ Icc (-3 : ℝ) 3) :
    fderiv ℝ (axisCube γ f j l) (axisStrand x) (deriv axisStrand x) = l • deriv (γ j) (l * x) := by
  have hT : ContDiff ℝ ∞ (deriv (γ j)) := (h.1.contDiff j).deriv'
  have hν := contDiff_normalPart hT (h.1.contDiff_field j) (h.1.deriv_ne j)
  have hQ := (contDiff_normalQuarter hT hν (h.1.deriv_ne j)).neg
  refine (fderiv_axisChart (h.1.contDiff j) hQ hν hx _).trans ?_
  simp [Writhe.deriv_axisStrand]

/-- A field that makes `k` turns on the window shows the strand with `k` turns. -/
theorem showsPicture_twistedStrand (h : IsCurvesIn F γ f) (j : Fin n) {l : ℝ} (hl : 0 < l)
    (hin : ∀ i t, γ i t ∈ axisCube γ f j l '' standardBall → i = j ∧ ∃ m : ℤ, |t - m| ≤ 3 * l)
    {k : ℤ} {W : Fin n → ℝ → R3} (hW1 : Periodic (W j) 1)
    (hW : ∀ x ∈ Icc (-3 : ℝ) 3, W j (l * x) = normalRot (deriv (γ j) (l * x))
      (normalPart (deriv (γ j) (l * x)) (f j (l * x))) (Writhe.twistTurn k x)) :
    ShowsPicture (axisCube γ f j l) (twistedStrand k) (closedCurves γ W) := by
  have hax : (fun t : ℝ => (!₂[t, 0, 0] : R3)) = axisStrand :=
    funext fun t => AxisStrands.toLp_eq_vec t 0 0
  have hφ : ∀ x ∈ Icc (-3 : ℝ) 3, axisCube γ f j l (axisStrand x) = γ j (l * x) := fun x hx =>
    axisChart_axisStrand hx
  rw [ShowsPicture, points_closedCurves, twistedStrand, hax]
  ext q
  constructor
  · rintro ⟨hq, hqK⟩
    obtain ⟨i, t, -, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨rfl, m, hm⟩ := hin i t hqK
    have hx : (t - m) / l ∈ Icc (-3 : ℝ) 3 := by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hl, div_le_iff₀ hl]
      exact hm
    set x := (t - m) / l with hxdef
    have hlx : l * x = t - m := by rw [hxdef]; field_simp
    have hper : ∀ {g : ℝ → R3}, Periodic g 1 → g t = g (l * x) := fun {g} hg => by
      have := hg.sub_int_mul_eq m (x := t)
      rw [mul_one] at this
      rw [hlx, this]
    refine ⟨(axisStrand x, (a / l) • deriv axisStrand x,
      (e / l) • twistFrame k x + (b / l) • deriv axisStrand x),
      ⟨⟨x, mem_univ _, _, _, _, div_pos ha hl, div_pos he hl, rfl⟩,
        (Writhe.axisStrand_mem_iff x).2 hx⟩, ?_⟩
    refine Prod.ext ((hφ x hx).trans (hper (h.1.periodic i)).symm) (Prod.ext ?_ ?_)
    · simp only [map_smul, fderiv_axisCube_deriv h i hx, smul_smul, div_mul_cancel₀ _ hl.ne']
      rw [hper (h.1.periodic_deriv i)]
    · simp only [map_add, map_smul, fderiv_axisCube_deriv h i hx, fderiv_axisCube_twistFrame h i hx,
        smul_smul, div_mul_cancel₀ _ hl.ne']
      rw [hper (h.1.periodic_deriv i), hper hW1, hW x hx]
  · rintro ⟨p, ⟨⟨x, -, a, e, b, ha, he, rfl⟩, hpb⟩, rfl⟩
    have hx := (Writhe.axisStrand_mem_iff x).1 hpb
    refine ⟨mem_iUnion.2 ⟨j, l * x, mem_univ _, a * l, e * l, b * l, mul_pos ha hl, mul_pos he hl,
      ?_⟩, mem_image_of_mem _ hpb⟩
    refine Prod.ext (hφ x hx) (Prod.ext ?_ ?_)
    · simp only [map_smul, fderiv_axisCube_deriv h j hx, smul_smul]
    · simp only [map_add, map_smul, fderiv_axisCube_deriv h j hx, fderiv_axisCube_twistFrame h j hx,
        smul_smul, hW x hx]

end BareCurves
