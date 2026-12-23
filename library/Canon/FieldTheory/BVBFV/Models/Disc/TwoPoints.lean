/-
The propagator of the closed disc on the blown-up pairs of points.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.FieldTheory.BVBFV.Models.Disc.Cayley
import Canon.FieldTheory.BVBFV.Models.Disc.Kernel
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth

/-!
# The kernel of the disc is smooth on two points

In the coordinates `(h, t, p, r, w)` of two nearby points of the half plane the number `gap`, whose
argument enters the kernel, is a positive multiple of `spread`, which has no zero where the scales
`t` and `r` vanish.

## Main definitions and results

* `BVBFV.ClosedDisc.spread`: the direction of the gap of two nearby points.
* `BVBFV.ClosedDisc.isSmoothOnTwoPoints_kernel`: the kernel is smooth on the two-point space.
-/

open Complex Filter Set
open scoped Manifold ContDiff ComplexConjugate Real Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.ClosedDisc

open Manifold

/-- The coordinates of two nearby points. -/
def nearbyPoints (c : NearbyPair 1) : ℂ × ℂ :=
  (toComplex (nearbyPairMap c).1, toComplex (nearbyPairMap c).2)

theorem contDiff_nearbyPoints : ContDiff ℝ ∞ nearbyPoints :=
  (toComplex.contDiff.comp (contDiff_fst.comp contDiff_nearbyPairMap)).prodMk
    (toComplex.contDiff.comp (contDiff_snd.comp contDiff_nearbyPairMap))

/-- The direction of the gap of two nearby points. -/
def spread (s : ℂ) (c : NearbyPair 1) : ℂ :=
  -(s * conj (toComplex c.2.2.2.2) * (2 * c.2.2.1 0 + c.2.2.2.1 * toComplex c.2.2.2.2) /
    (1 + conj (nearbyPoints c).1) ^ 2)

/-- The difference of two nearby points. -/
theorem conj_sub_nearbyPoints (c : NearbyPair 1) :
    conj (nearbyPoints c).1 - conj (nearbyPoints c).2 =
      -((c.2.1 * c.2.2.2.1 : ℝ) * conj (toComplex c.2.2.2.2)) := by
  rw [← map_sub, show (nearbyPoints c).1 - (nearbyPoints c).2 =
    toComplex ((nearbyPairMap c).1 - (nearbyPairMap c).2) from (map_sub _ _ _).symm,
    nearbyPairMap_sub, add_sub_cancel_left, smul_neg, map_neg, map_neg, map_smul, real_smul,
    map_mul, conj_ofReal]

/-- The sum of the reflection of the first nearby point in the edge of the half plane and of the
second. -/
theorem conj_add_nearbyPoints (c : NearbyPair 1) :
    conj (nearbyPoints c).1 + (nearbyPoints c).2 =
      c.2.1 * (2 * c.2.2.1 0 + c.2.2.2.1 * toComplex c.2.2.2.2) := by
  have h : (nearbyPoints c).2 - (nearbyPoints c).1 = c.2.1 * c.2.2.2.1 * toComplex c.2.2.2.2 := by
    have := congrArg conj (conj_sub_nearbyPoints c)
    simp only [map_sub, map_neg, map_mul, conj_conj, conj_ofReal] at this
    push_cast at this
    linear_combination -this
  have h0 : ((nearbyPoints c).1 + conj (nearbyPoints c).1 : ℂ) = 2 * (c.2.1 * c.2.2.1 0) := by
    rw [add_conj, nearbyPoints, re_toComplex]
    simp [nearbyPairMap]
  linear_combination h + h0

/-- The gap of two nearby points is a positive multiple of its direction. -/
theorem gap_nearbyPoints {s : ℂ} (hs : s * s = 1) (hs' : conj s = s) {c : NearbyPair 1}
    (h1 : 1 + conj (nearbyPoints c).1 ≠ 0) (h2 : 1 + conj (nearbyPoints c).2 ≠ 0) :
    gap (cayley s (nearbyPoints c).1, cayley s (nearbyPoints c).2) =
      ((4 / normSq (1 + (nearbyPoints c).2) * (c.2.1 ^ 2 * c.2.2.2.1) : ℝ) : ℂ) * spread s c := by
  rw [gap_cayley hs hs' h1 h2, conj_sub_nearbyPoints, conj_add_nearbyPoints, spread]
  push_cast
  ring

variable {t : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)} {ht : IsClopen t}
  {x₀ : (closedDisc t ht).M} {c : NearbyPair 1}

/-- Nearby points are in the half plane. -/
theorem re_nearbyPoints_nonneg (hc : c ∈ nearbyPairDomain (closedDisc t ht) x₀) :
    0 ≤ (nearbyPoints c).1.re ∧ 0 ≤ (nearbyPoints c).2.re := by
  obtain ⟨h0, -, -, hp, hq, -⟩ := hc
  rw [nearbyPoints, re_toComplex, re_toComplex]
  refine ⟨?_, ?_⟩
  · have : (nearbyPairMap c).1 0 = c.2.1 * c.2.2.1 0 := by simp [nearbyPairMap]
    rw [this]
    exact mul_nonneg h0 hp
  · have : (nearbyPairMap c).2 0 = c.2.1 * (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) 0 := by
      simp [nearbyPairMap, mul_add]
    rw [this]
    exact mul_nonneg h0 hq

/-- The direction of the gap has no zero, vanishing scales allowed. -/
theorem spread_ne_zero {s : ℂ} (hs : s * s = 1) (hc : c ∈ nearbyPairDomain (closedDisc t ht) x₀) :
    spread s c ≠ 0 := by
  have h1 := one_add_conj_ne_zero (re_nearbyPoints_nonneg hc).1
  obtain ⟨-, hr, hw, hp, hq, hor, -⟩ := hc
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hw0 : toComplex c.2.2.2.2 ≠ 0 := fun h => hw ((map_eq_zero_iff _ toComplex.injective).1 h)
  refine neg_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero hs0 ((map_ne_zero _).2 hw0))
    fun h => ?_) (pow_ne_zero _ h1))
  have hre := congrArg re h
  have him := congrArg im h
  simp [re_toComplex] at hre him
  have hq' : 0 ≤ c.2.2.1 0 + c.2.2.2.1 * c.2.2.2.2 0 := by simpa using hq
  have hp0 : c.2.2.1 0 = 0 := by linarith
  have hr0 : c.2.2.2.1 ≠ 0 := (hor.resolve_left (by simp [hp0])).ne'
  refine hw0 (Complex.ext ?_ (him.resolve_left hr0))
  rw [re_toComplex]
  have : c.2.2.2.1 * c.2.2.2.2 0 = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hr0

theorem contDiffAt_spread (s : ℂ) (h : 1 + conj (nearbyPoints c).1 ≠ 0) :
    ContDiffAt ℝ ∞ (spread s) c := by
  have hconj : ContDiff ℝ ∞ fun a : ℂ => conj a := conjCLE.contDiff
  have hr : ContDiff ℝ ∞ fun c : NearbyPair 1 => (c.2.2.2.1 : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hw : ContDiff ℝ ∞ fun c : NearbyPair 1 => toComplex c.2.2.2.2 :=
    toComplex.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hp : ContDiff ℝ ∞ fun c : NearbyPair 1 => (c.2.2.1 0 : ℂ) :=
    ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (1 + 1))).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  have h1 : ContDiff ℝ ∞ fun c : NearbyPair 1 => (1 + conj (nearbyPoints c).1) ^ 2 :=
    (contDiff_const.add (hconj.comp (contDiff_fst.comp contDiff_nearbyPoints))).pow 2
  rw [show spread s = fun c => -(s * conj (toComplex c.2.2.2.2) *
      (2 * c.2.2.1 0 + c.2.2.2.1 * toComplex c.2.2.2.2) *
        ((1 + conj (nearbyPoints c).1) ^ 2)⁻¹) from
    funext fun c => by rw [spread, div_eq_mul_inv]]
  exact (((contDiff_const.mul (hconj.comp hw)).mul ((contDiff_const.mul hp).add
    (hr.mul hw))).contDiffAt.mul (h1.contDiffAt.inv (pow_ne_zero _ h))).neg

/-- The points of the disc with given coordinates in a chart. -/
def discPair (s : ℂ) (z : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))) :
    ℂ × ℂ :=
  (cayley s (toComplex z.1), cayley s (toComplex z.2))

theorem contDiffAt_discPair (s : ℂ)
    {z : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))}
    (h1 : 0 ≤ z.1 0) (h2 : 0 ≤ z.2 0) : ContDiffAt ℝ ∞ (discPair s) z :=
  ((contDiffAt_cayley s (one_add_conj_ne_zero (h1.trans_eq (re_toComplex z.1).symm))).comp z
      (toComplex.contDiff.comp contDiff_fst).contDiffAt).prodMk
    ((contDiffAt_cayley s (one_add_conj_ne_zero (h2.trans_eq (re_toComplex z.2).symm))).comp z
      (toComplex.contDiff.comp contDiff_snd).contDiffAt)

/-- The kernel is smooth at the pairs of distinct points. -/
theorem contDiffWithinAt_kernel {q : ClosedBall (1 + 1) × ClosedBall (1 + 1)} (hq : q.1 ≠ q.2) :
    ContDiffWithinAt ℝ ∞ (formInChartB ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) q kernel)
      (range ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))))
      (extChartAt ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) q q) := by
  refine contDiffWithinAt_formInChart_pullback
    (Eventually.of_forall fun q' => contMDiff_pointPair q') ?_
  have h : ContDiffAt ℝ ∞ planeKernel (pointPair q) := by
    have hg := gap_ne_zero (q := pointPair q) (norm_point_le q.1) (norm_point_le q.2)
      (injective_point.ne hq)
    exact ((contDiffAt_argDeriv contDiff_gap.contDiffAt hg).sub
      sweep.contDiff.contDiffAt).const_smul _
  have h' := ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ)
    (0 : Fin 1)).contDiff.contDiffAt.comp _ h).contDiffWithinAt (s := range 𝓘(ℝ, ℂ × ℂ))
  exact (congrArg (fun F => ContDiffWithinAt ℝ ∞ F (range 𝓘(ℝ, ℂ × ℂ)) (pointPair q))
    (formInChart_modelSpace 𝓘(ℝ, ℂ × ℂ) (pointPair q) _)).mpr h'

theorem formInChartB_planeKernel (q : ℂ × ℂ) (v : Fin 1 → ℂ × ℂ) :
    formInChartB 𝓘(ℝ, ℂ × ℂ) (0 : ℂ × ℂ) (fun q =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (planeKernel q)) q v =
        planeKernel q (v 0) :=
  DFunLike.congr_fun (congrFun (formInChart_modelSpace 𝓘(ℝ, ℂ × ℂ) (0 : ℂ × ℂ) _) q) v

/-- The kernel in the charts at a point. -/
theorem formInChartB_kernel {x₀ : ClosedBall (1 + 1)} {s : ℂ}
    (hs : ∀ a ∈ (extChartAt (𝓡∂ (1 + 1)) x₀).target,
      point ((extChartAt (𝓡∂ (1 + 1)) x₀).symm a) = cayley s (toComplex a))
    {z : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))}
    (hz : z ∈ (extChartAt ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) (x₀, x₀)).target) :
    formInChartB ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) (x₀, x₀) kernel z =
      ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
        (planeKernel (discPair s z) ∘L fderiv ℝ (discPair s) z) := by
  set I := (𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))
  have hid : extChartAt 𝓘(ℝ, ℂ × ℂ) (0 : ℂ × ℂ) = PartialEquiv.refl _ :=
    extChartAt_model_space_eq_id _ _
  have h := formInChartB_pullback_apply_eq (I := I) (I' := 𝓘(ℝ, ℂ × ℂ)) (f := pointPair)
    (y₀ := (0 : ℂ × ℂ)) hz (by rw [hid]; trivial) (contMDiff_pointPair.mdifferentiableAt (by simp))
    (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (planeKernel q))
  have hpos : ∀ a ∈ (extChartAt (𝓡∂ (1 + 1)) x₀).target, 0 ≤ a 0 := fun a ha => by
    have := extChartAt_target_subset_range x₀ ha
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hp : ∀ y ∈ (extChartAt I (x₀, x₀)).target,
      pointPair ((extChartAt I (x₀, x₀)).symm y) = discPair s y := fun y hy => by
    rw [extChartAt_prod] at hy ⊢
    exact Prod.ext (hs _ hy.1) (hs _ hy.2)
  have hd : fderivWithin ℝ (extChartAt 𝓘(ℝ, ℂ × ℂ) (0 : ℂ × ℂ) ∘ pointPair ∘
      (extChartAt I (x₀, x₀)).symm) (range I) z = fderiv ℝ (discPair s) z := by
    have hz' := hz
    rw [extChartAt_prod] at hz'
    rw [hid]
    refine (Filter.EventuallyEq.fderivWithin_eq (f := discPair s) ?_ (hp z hz)).trans
      (((contDiffAt_discPair s (hpos _ hz'.1) (hpos _ hz'.2)).differentiableAt
        (by simp)).fderivWithin (I.uniqueDiffOn z (extChartAt_target_subset_range _ hz)))
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hz] with y hy using hp y hy
  have hq : (extChartAt 𝓘(ℝ, ℂ × ℂ) (0 : ℂ × ℂ) ∘ pointPair ∘ (extChartAt I (x₀, x₀)).symm) z =
      discPair s z := by
    rw [hid]
    exact hp z hz
  rw [hd, hq] at h
  exact h.trans (ContinuousAlternatingMap.ext fun v =>
    formInChartB_planeKernel (discPair s z) fun i => fderiv ℝ (discPair s) z (v i))

/-- For nearby points the argument of the gap is that of its direction. -/
theorem argDeriv_gap_nearby {s : ℂ} (hs : s * s = 1) (hs' : conj s = s)
    (hc : c ∈ nearbyPairDomain (closedDisc t ht) x₀) (h0 : 0 < c.2.1) (h1 : 0 < c.2.2.2.1) :
    argDeriv (fun d => gap (discPair s (nearbyPairMap d))) c = argDeriv (spread s) c := by
  have hpos := re_nearbyPoints_nonneg hc
  have hc1 := one_add_conj_ne_zero hpos.1
  have hc2 := one_add_conj_ne_zero hpos.2
  set ρ : NearbyPair 1 → ℝ := fun d => 4 / normSq (1 + (nearbyPoints d).2) * (d.2.1 ^ 2 * d.2.2.2.1)
  have hconj : Continuous fun d : NearbyPair 1 => conj (nearbyPoints d).1 :=
    continuous_conj.comp (continuous_fst.comp contDiff_nearbyPoints.continuous)
  have hconj' : Continuous fun d : NearbyPair 1 => conj (nearbyPoints d).2 :=
    continuous_conj.comp (continuous_snd.comp contDiff_nearbyPoints.continuous)
  have hev : (fun d => gap (discPair s (nearbyPairMap d))) =ᶠ[𝓝 c]
      fun d => (ρ d : ℂ) * spread s d := by
    filter_upwards [(isOpen_ne_fun (continuous_const.add hconj) continuous_const).mem_nhds hc1,
      (isOpen_ne_fun (continuous_const.add hconj') continuous_const).mem_nhds hc2] with d hd1 hd2
    exact gap_nearbyPoints hs hs' hd1 hd2
  have hn : normSq (1 + (nearbyPoints c).2) ≠ 0 := fun h => by
    have h' := normSq_eq_zero.1 h
    exact hc2 (by simpa using congrArg conj h')
  have hρ : DifferentiableAt ℝ ρ c := by
    have h2 : Differentiable ℝ fun d : NearbyPair 1 => 1 + (nearbyPoints d).2 :=
      ((contDiff_snd.comp contDiff_nearbyPoints).differentiable (by simp)).const_add 1
    have hre : Differentiable ℝ fun d : NearbyPair 1 => (1 + (nearbyPoints d).2).re :=
      reCLM.differentiable.comp h2
    have him : Differentiable ℝ fun d : NearbyPair 1 => (1 + (nearbyPoints d).2).im :=
      imCLM.differentiable.comp h2
    have hN : Differentiable ℝ fun d : NearbyPair 1 => normSq (1 + (nearbyPoints d).2) :=
      (hre.mul hre).add (him.mul him)
    have ht : Differentiable ℝ fun d : NearbyPair 1 => d.2.1 :=
      differentiable_fst.comp differentiable_snd
    have hr : Differentiable ℝ fun d : NearbyPair 1 => d.2.2.2.1 := differentiable_fst.comp
      (differentiable_snd.comp (differentiable_snd.comp differentiable_snd))
    exact ((hN c).inv hn |>.const_mul 4).mul (((ht.pow 2).mul hr) c)
  have hρ0 : ρ c ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) hn)
    (mul_ne_zero (pow_ne_zero _ h0.ne') h1.ne')
  have hρ' : DifferentiableAt ℝ (fun d => (ρ d : ℂ)) c := ofRealCLM.differentiableAt.comp c hρ
  rw [argDeriv_congr hev, argDeriv_mul hρ' ((contDiffAt_spread s hc1).differentiableAt
    (by simp)) (ofReal_ne_zero.2 hρ0) (spread_ne_zero hs hc), argDeriv_ofReal hρ, zero_add]

/-- The kernel is smooth on the two-point space of the disc. -/
theorem isSmoothOnTwoPoints_kernel (ht : IsClopen t) :
    IsSmoothOnTwoPoints (closedDisc t ht) kernel := by
  refine ⟨fun q₀ z hz => ?_, fun x₀ => ?_⟩
  · exact (contDiffWithinAt_formInChart q₀ hz.1 (contDiffWithinAt_kernel hz.2)).mono
      (inter_subset_left.trans (extChartAt_target_subset_range q₀))
  · obtain ⟨s, hs, hs', hval⟩ := exists_point_extChartAt_symm x₀
    set G : NearbyPair 1 → ℂ × ℂ := fun c => discPair s (nearbyPairMap c)
    have hG : ∀ c ∈ nearbyPairDomain (closedDisc t ht) x₀,
        ContDiffAt ℝ ∞ (discPair s) (nearbyPairMap c) := fun c hc => by
      obtain ⟨h1, h2⟩ := re_nearbyPoints_nonneg hc
      exact contDiffAt_discPair s (h1.trans_eq (re_toComplex _)) (h2.trans_eq (re_toComplex _))
    refine ⟨fun c => ContinuousAlternatingMap.ofSubsingleton ℝ (NearbyPair 1) ℝ (0 : Fin 1)
      ((2 * π)⁻¹ • (argDeriv (spread s) c - sweep (G c) ∘L fderiv ℝ G c)), fun c hc => ?_,
      fun c hc h0 h1 => ?_⟩
    · have hGc : ContDiffAt ℝ ∞ G c := (hG c hc).comp c contDiff_nearbyPairMap.contDiffAt
      have h := ((contDiffAt_argDeriv (contDiffAt_spread s
        (one_add_conj_ne_zero (re_nearbyPoints_nonneg hc).1)) (spread_ne_zero hs hc)).sub
          ((sweep.contDiff.contDiffAt.comp c hGc).clm_comp (hGc.fderiv_right (by simp)))).const_smul
            (2 * π)⁻¹
      exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := NearbyPair 1) (F := ℝ)
        (0 : Fin 1)).contDiff.contDiffAt.comp c h).contDiffWithinAt
    · have hN : nearbyPairMap c ∈
          (extChartAt ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) (x₀, x₀)).target := by
        obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hc
        rw [extChartAt_prod]
        exact ⟨h1, h2⟩
      have hd := (hG c hc).differentiableAt (by simp)
      have hg := argDeriv_comp (contDiff_gap.contDiffAt.differentiableAt (by simp))
        (hd.comp c (contDiff_nearbyPairMap.differentiable (by simp) c))
      have hfd : fderiv ℝ G c = fderiv ℝ (discPair s) (nearbyPairMap c) ∘L
          fderiv ℝ nearbyPairMap c :=
        fderiv_comp c hd (contDiff_nearbyPairMap.differentiable (by simp) c)
      have hk : (2 * π)⁻¹ • (argDeriv (spread s) c - sweep (G c) ∘L fderiv ℝ G c) =
          planeKernel (G c) ∘L fderiv ℝ G c := by
        rw [← argDeriv_gap_nearby hs hs' hc h0 h1, planeKernel, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.sub_comp]
        exact congrArg (fun A => (2 * π)⁻¹ • (A - sweep (G c) ∘L fderiv ℝ G c)) hg
      refine Eq.trans (ContinuousAlternatingMap.ext fun v => ?_)
        (congrArg (fun A => A.compContinuousLinearMap (fderiv ℝ nearbyPairMap c))
          (formInChartB_kernel hval hN)).symm
      exact (DFunLike.congr_fun hk (v 0)).trans
        (congrArg (fun A => planeKernel (G c) (A (v 0))) hfd)

end BVBFV.ClosedDisc
