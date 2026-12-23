/-
Tube coordinates of a knot that bounds a continuous disc.
-/
import Canon.Bridge.Proofs.Manifold.TubeDisc
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Tube
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FamilyFraming
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Geometry.Manifold.SmoothApprox
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The tube of a knot with a spanning disc

A knot bounds a continuous disc that does not return to it, and near finitely many marks disc and
knot lie in given strips, on whose other side a set `X` meets them. Then the knot has tube
coordinates and a parallel `n` with the properties asked by `Canon.Smoothing.exists_tubeDisc`:
the real axis of the coordinates is the strip near the marks, `n` is `1` there, and a disc off
`X` and off the knot spans the middle parallel in the direction `n`.

The coordinates extend the strips by a third direction, with a positive frame. The parallel is a
smoothed direction, in the coordinates, of a circle of the disc close to its rim.

## Main results

* `Canon.Smoothing.exists_knotTube`: the coordinates, the parallel and the disc.
-/

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

open Set Filter Topology Metric Function Bundle Module
open scoped Manifold ContDiff ComplexConjugate Real

namespace Canon.Smoothing

open Canon.Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Periodic functions of one variable -/

/-- A periodic cut off function that is one near the turns of finitely many marks. -/
theorem exists_periodicCutoff {ι : Type*} [Finite ι] (a : ι → ℝ) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1 / 2) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Periodic β 1 ∧ (∀ t, β t ∈ Icc (0 : ℝ) 1) ∧
      (∀ i (k : ℤ) t, |t - k - a i| ≤ e / 4 → β t = 1) ∧
      ∀ t ∈ tsupport β, ∃ i, ∃ k : ℤ, |t - k - a i| ≤ e / 2 := by
  have := Fintype.ofFinite ι
  set c₀ := Real.cos (2 * π * (e / 4))
  set c₁ := Real.cos (2 * π * (e / 2))
  have hc : c₁ < c₀ := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  let χ : ι → ℝ → ℝ := fun i t =>
    Real.smoothTransition ((Real.cos (2 * π * (t - a i)) - c₁) / (c₀ - c₁))
  have hχ : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => Real.smoothTransition.contDiff.comp
    (((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
      contDiff_const).div_const _)
  refine ⟨fun t => 1 - ∏ i, (1 - χ i t),
    contDiff_const.sub (contDiff_prod fun i _ => contDiff_const.sub (hχ i)),
    fun t => ?_, fun t => ?_, fun i k t h => ?_, fun t ht => ?_⟩
  · simp only [χ, show ∀ i, 2 * π * (t + 1 - a i) = 2 * π * (t - a i) + 2 * π from
      fun i => by ring, Real.cos_add_two_pi]
  · have h0 : 0 ≤ ∏ i, (1 - χ i t) :=
      Finset.prod_nonneg fun i _ => sub_nonneg.2 (Real.smoothTransition.le_one _)
    have h1 : ∏ i, (1 - χ i t) ≤ 1 := Finset.prod_le_one
      (fun i _ => sub_nonneg.2 (Real.smoothTransition.le_one _))
      fun i _ => sub_le_self _ (Real.smoothTransition.nonneg _)
    exact ⟨sub_nonneg.2 h1, sub_le_self _ h0⟩
  · have h1 : c₀ ≤ Real.cos (2 * π * (t - a i)) := by
      rw [show 2 * π * (t - a i) = 2 * π * (t - k - a i) + k * (2 * π) by ring,
        Real.cos_add_int_mul_two_pi, ← Real.cos_abs (2 * π * _), abs_mul,
        abs_of_pos Real.two_pi_pos]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    have h2 : χ i t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hc)).2 (by linarith))
    change 1 - ∏ j, (1 - χ j t) = 1
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h2, sub_self]), sub_zero]
  · obtain ⟨i, hi⟩ : ∃ i, c₁ ≤ Real.cos (2 * π * (t - a i)) := by
      refine mem_iUnion.1 (closure_minimal (fun u hu => ?_) (isClosed_iUnion_of_finite fun i =>
        isClosed_le (g := fun u : ℝ => Real.cos (2 * π * (u - a i))) continuous_const
          (by fun_prop)) ht)
      by_contra h
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at h
      refine hu ?_
      have h0 : ∀ i, χ i u = 0 := fun i => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [h i]) (by linarith))
      simp [h0]
    refine ⟨i, round (t - a i), ?_⟩
    by_contra! h
    have hr : |t - round (t - a i) - a i| ≤ 1 / 2 := by
      rw [show t - round (t - a i) - a i = t - a i - round (t - a i) by ring]
      exact abs_sub_round _
    rw [show 2 * π * (t - a i) = 2 * π * (t - round (t - a i) - a i) +
        (round (t - a i) : ℤ) * (2 * π) by ring, Real.cos_add_int_mul_two_pi,
      ← Real.cos_abs (2 * π * _), abs_mul, abs_of_pos Real.two_pi_pos] at hi
    exact hi.not_gt (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))

/-- A smooth multiple of a smooth function of the fractional part is smooth if the multiplier
vanishes near the jumps. -/
theorem contDiffAt_smul_fract {μ : ℝ → ℝ} {g : ℝ → ℂ} (hμ : ContDiff ℝ ∞ μ)
    (hg : ContDiff ℝ ∞ g) {c t : ℝ} (h : Int.fract (t + c) = 0 → μ =ᶠ[𝓝 t] 0) :
    ContDiffAt ℝ ∞ (fun u => μ u • g (Int.fract (u + c) - c)) t := by
  by_cases ht : Int.fract (t + c) = 0
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      ((h ht).mono fun u hu => by simp [hu])
  · refine (hμ.contDiffAt.smul (hg.contDiffAt.comp t
      (contDiffAt_id.sub (contDiffAt_const (c := (⌊t + c⌋ : ℝ)))))).congr_of_eventuallyEq ?_
    have h1 : (⌊t + c⌋ : ℝ) < t + c :=
      (Int.floor_le _).lt_of_ne fun e => ht (by rw [Int.fract]; linarith)
    filter_upwards [(isOpen_Ioo.preimage (continuous_id.add continuous_const)).mem_nhds
      (show t ∈ (fun u => u + c) ⁻¹' Ioo (⌊t + c⌋ : ℝ) (⌊t + c⌋ + 1) from
        ⟨h1, Int.lt_floor_add_one _⟩)] with u hu
    have h2 : ⌊u + c⌋ = ⌊t + c⌋ := Int.floor_eq_iff.2 ⟨hu.1.le, hu.2⟩
    simp only [Pi.smul_apply', comp_apply, id, Int.fract, h2]
    congr 2
    ring

/-- A continuous periodic function is uniformly close to smooth periodic ones. -/
theorem exists_periodic_approx {m : ℝ → ℂ} (hm : Continuous m) (hper : Periodic m 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ Periodic f 1 ∧ ∀ t, ‖f t - m t‖ < ε := by
  obtain ⟨g, hg, hgm, -⟩ := hm.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => ε)
    continuous_const fun _ => hε
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (1 / 2 - Real.cos (2 * π * t))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hcos : ∀ {t : ℝ}, Int.fract t = 0 → Real.cos (2 * π * t) = 1 := fun {t} h => by
    obtain ⟨k, rfl⟩ := Int.fract_eq_zero_iff.1 h
    rw [mul_comm]
    exact Real.cos_int_mul_two_pi k
  have hχper : Periodic χ 1 := fun t => by
    simp only [χ, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, Real.cos_add_two_pi]
  refine ⟨fun t => (1 - χ t) • g (Int.fract (t + 1 / 2) - 1 / 2) +
      χ t • g (Int.fract (t + 0) - 0), ?_, fun t => ?_, fun t => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_smul_fract (contDiff_const.sub hχ) hg fun h => ?_).add
        (contDiffAt_smul_fract hχ hg fun h => ?_)
    · have h1 : Real.cos (2 * π * t) = -1 := by
        rw [show 2 * π * t = 2 * π * (t + 1 / 2) - π by ring, Real.cos_sub_pi, hcos h]
      filter_upwards [(isOpen_lt (f := fun u : ℝ => Real.cos (2 * π * u)) (by fun_prop)
        continuous_const).mem_nhds (show Real.cos (2 * π * t) < -(1 / 2) by rw [h1]; norm_num)]
        with u hu
      simp only [Pi.zero_apply, χ]
      rw [Real.smoothTransition.one_of_one_le
        (by linarith [show Real.cos (2 * π * u) < -(1 / 2) from hu]),
        sub_self]
    · rw [add_zero] at h
      filter_upwards [(isOpen_lt (g := fun u : ℝ => Real.cos (2 * π * u)) continuous_const
        (by fun_prop)).mem_nhds (show (1 / 2 : ℝ) < Real.cos (2 * π * t) by
          rw [hcos h]; norm_num)] with u hu
      exact Real.smoothTransition.zero_of_nonpos
        (by linarith [show 1 / 2 < Real.cos (2 * π * u) from hu])
  · simp only [hχper t, show t + 1 + 1 / 2 = t + 1 / 2 + 1 by ring, add_zero,
      Int.fract_add_one]
  · have hfr : ∀ c, ‖g (Int.fract (t + c) - c) - m t‖ < ε := fun c => by
      have h := hgm (Int.fract (t + c) - c)
      rw [dist_eq_norm, show m (Int.fract (t + c) - c) = m t by
        rw [show Int.fract (t + c) - c = t - (⌊t + c⌋ : ℤ) * 1 by rw [Int.fract]; ring]
        exact hper.sub_int_mul_eq _] at h
      exact h
    have := (convex_ball (m t) ε) (mem_ball_iff_norm.2 (hfr (1 / 2)))
      (mem_ball_iff_norm.2 (hfr 0)) (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg (1 / 2 - Real.cos (2 * π * t))) (by ring)
    exact mem_ball_iff_norm.1 this

/-! ### Polar coordinates -/

/-- A map of the disc is continuous if it is continuous in polar coordinates. -/
theorem continuousOn_closedBall_of_polar {Y : Type*} [TopologicalSpace Y] {F : ℂ → Y}
    (h : ContinuousOn (fun q : ℝ × ℝ => F (q.1 • turnPoint q.2)) (Icc 0 1 ×ˢ Icc 0 1)) :
    ContinuousOn F (closedBall 0 1) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  obtain ⟨u, hu, hut⟩ := continuousOn_iff_isClosed.1 h t ht
  have hφ : Continuous fun q : ℝ × ℝ => q.1 • turnPoint q.2 :=
    continuous_fst.smul (contDiff_turnPoint.continuous.comp continuous_snd)
  refine ⟨(fun q : ℝ × ℝ => q.1 • turnPoint q.2) '' (u ∩ Icc 0 1 ×ˢ Icc 0 1),
    (((isCompact_Icc.prod isCompact_Icc).inter_left hu).image hφ).isClosed, ?_⟩
  rw [← hut]
  ext z
  constructor
  · rintro ⟨hzt, hz⟩
    have e : ‖z‖ • turnPoint (Int.fract (turnAngle z)) = z := by
      conv_rhs => rw [← norm_smul_turnPoint_turnAngle z]
      rw [turnPoint_eq_iff.2 ⟨-⌊turnAngle z⌋, by rw [Int.fract]; push_cast; ring⟩]
    refine ⟨⟨(‖z‖, Int.fract (turnAngle z)), ⟨?_, ⟨norm_nonneg z, mem_closedBall_zero_iff.1 hz⟩,
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, e⟩, hz⟩
    change F (‖z‖ • turnPoint (Int.fract (turnAngle z))) ∈ t
    rw [e]
    exact hzt
  · rintro ⟨⟨q, ⟨hq, -⟩, rfl⟩, hz⟩
    exact ⟨hq, hz⟩

/-! ### Strips extended across -/

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- A strip extends across to a map of normal coordinates with a positive frame. -/
theorem exists_stripGerm (o : Canon.ManifoldOrientation (𝓡 3) N) {θ : ℝ × ℝ → N} {a d : ℝ}
    (hd : 0 < d)
    (hθ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ θ (Ioo (a - d) (a + d) ×ˢ Ioo (-d) d))
    (hθd : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) θ (a, 0))) :
    ∃ (e : ℝ) (O : Set (ℝ × (Fin 2 → ℝ))) (Θ : ℝ × (Fin 2 → ℝ) → N), 0 < e ∧ e ≤ d ∧ IsOpen O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) ∞ Θ O ∧
      (∀ (t : ℝ) (w : Fin 2 → ℝ), |t - a| < e → |w 0| < e → w 1 = 0 →
        (t, w) ∈ O ∧ Θ (t, w) = θ (t, w 0)) ∧
      ∀ t, |t - a| < e → IsPositiveFrame (o.orient (Θ (t, 0)))
        (tubeFrame (I := 𝓡 3) finrank_euclideanSpace_fin Θ (t, 0)) := by
  set B := Ioo (a - d) (a + d) ×ˢ Ioo (-d) d
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have ha0 : (a, (0 : ℝ)) ∈ B := ⟨⟨by linarith, by linarith⟩, by linarith, hd⟩
  set x₀ := θ (a, 0)
  set φ := extChartAt (𝓡 3) x₀
  set W := B ∩ θ ⁻¹' φ.source
  have hWo : IsOpen W :=
    hθ.continuousOn.isOpen_inter_preimage hBo (isOpen_extChartAt_source (I := 𝓡 3) x₀)
  have hW0 : (a, (0 : ℝ)) ∈ W := ⟨ha0, mem_extChartAt_source (I := 𝓡 3) x₀⟩
  set F : ℝ × ℝ → E3 := φ ∘ θ
  have hF : ContDiffOn ℝ ∞ F W :=
    ((contMDiffOn_extChartAt (n := ∞)).comp (hθ.mono inter_subset_left)
      fun p hp => by simpa [φ, extChartAt_source] using hp.2).contDiffOn
  have hφd : ∀ y ∈ φ.source, MDifferentiableAt (𝓡 3) 𝓘(ℝ, E3) φ y := fun y hy =>
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hy)
  have hinj : Injective (fderiv ℝ F (a, 0)) := by
    let D₁ : E3 →L[ℝ] E3 := mfderiv (𝓡 3) 𝓘(ℝ, E3) φ x₀
    let D₂ : ℝ × ℝ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) θ (a, 0)
    have h : HasFDerivAt F (D₁.comp D₂) (a, 0) := hasMFDerivAt_iff_hasFDerivAt.1
      ((hφd _ hW0.2).hasMFDerivAt.comp (a, 0)
        (((hθ.contMDiffAt (hBo.mem_nhds ha0)).mdifferentiableAt (by simp)).hasMFDerivAt))
    rw [h.fderiv]
    exact (injective_mfderiv_extChartAt hW0.2).comp hθd
  obtain ⟨D, hD, -, hDex, hev⟩ := exists_chart_det finrank_euclideanSpace_fin o x₀
  have hli : LinearIndependent ℝ ![fderiv ℝ F (a, 0) (1, 0), fderiv ℝ F (a, 0) (0, 1)] := by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hxy
    have := hinj (hxy.trans (map_zero _).symm)
    simpa using this
  obtain ⟨v, hv⟩ := hDex _ _ hli
  have hpos : ∀ᶠ t in 𝓝 a, (t, (0 : ℝ)) ∈ W ∧
      0 < D (fderiv ℝ F (t, 0) (1, 0)) (fderiv ℝ F (t, 0) (0, 1)) v ∧
      θ (t, 0) ∈ φ.source ∧ ∀ x y z : E3, IsPositiveFrame (o.orient (θ (t, 0)))
        (triple finrank_euclideanSpace_fin x y z) ↔
          0 < D (mfderiv (𝓡 3) 𝓘(ℝ, E3) φ (θ (t, 0)) x) (mfderiv (𝓡 3) 𝓘(ℝ, E3) φ (θ (t, 0)) y)
            (mfderiv (𝓡 3) 𝓘(ℝ, E3) φ (θ (t, 0)) z) := by
    have hline : ContinuousAt (fun t : ℝ => (t, (0 : ℝ))) a := by fun_prop
    have h1 := hline.eventually_mem (hWo.mem_nhds hW0)
    have hf' : ContinuousAt (fderiv ℝ F) (a, 0) :=
      (hF.continuousOn_fderiv_of_isOpen hWo (by simp)).continuousAt (hWo.mem_nhds hW0)
    have h2 : ∀ᶠ p in 𝓝 (a, (0 : ℝ)), 0 < D (fderiv ℝ F p (1, 0)) (fderiv ℝ F p (0, 1)) v :=
      (hD.continuousAt.comp_of_eq
        (f := fun p => (fderiv ℝ F p (1, 0), fderiv ℝ F p (0, 1), v))
        ((hf'.clm_apply continuousAt_const).prodMk
          ((hf'.clm_apply continuousAt_const).prodMk continuousAt_const))
        rfl).eventually_const_lt hv
    have h3 := ((hθ.continuousOn.continuousAt (hBo.mem_nhds ha0)).comp_of_eq hline rfl).eventually
      hev
    filter_upwards [h1, hline.eventually h2, h3] with t t1 t2 t3 using ⟨t1, t2, t3.1, t3.2⟩
  obtain ⟨e₁, he₁, hWe⟩ := Metric.mem_nhds_iff.1 (hWo.mem_nhds hW0)
  obtain ⟨e₂, he₂, hpe⟩ := Metric.eventually_nhds_iff.1 hpos
  set e := min (min e₁ e₂) d
  have he : 0 < e := lt_min (lt_min he₁ he₂) hd
  have hbox : ∀ t x : ℝ, |t - a| < e → |x| < e → (t, x) ∈ W := fun t x ht hx =>
    have h : e ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
    hWe (mem_ball.2 (max_lt (show dist t a < e₁ by rw [Real.dist_eq]; exact ht.trans_le h)
      (show dist x 0 < e₁ by rw [Real.dist_eq, sub_zero]; exact hx.trans_le h)))
  let π₁ : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).prod
    ((ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)))
  let π₂ : ℝ × (Fin 2 → ℝ) →L[ℝ] E3 :=
    ((ContinuousLinearMap.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).smulRight v
  let L : ℝ × (Fin 2 → ℝ) → E3 := fun z => F (π₁ z) + π₂ z
  set O₁ : Set (ℝ × (Fin 2 → ℝ)) := π₁ ⁻¹' (Ioo (a - e) (a + e) ×ˢ Ioo (-e) e)
  have hO₁W : ∀ z ∈ O₁, π₁ z ∈ W := fun z hz =>
    hbox (π₁ z).1 (π₁ z).2 (abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩) (abs_lt.2 hz.2)
  have hL : ContDiffOn ℝ ∞ L O₁ :=
    (hF.comp π₁.contDiff.contDiffOn hO₁W).add π₂.contDiff.contDiffOn
  set O := O₁ ∩ L ⁻¹' φ.target
  have hO : IsOpen O := hL.continuousOn.isOpen_inter_preimage
    ((isOpen_Ioo.prod isOpen_Ioo).preimage π₁.continuous)
    (isOpen_extChartAt_target_of_boundaryless x₀)
  set Θ : ℝ × (Fin 2 → ℝ) → N := φ.symm ∘ L
  have hΘ : ContMDiffOn 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) ∞ Θ O :=
    (contMDiffOn_extChartAt_symm x₀).comp (hL.mono inter_subset_left).contMDiffOn fun z hz => hz.2
  have hax : ∀ (t : ℝ) (w : Fin 2 → ℝ), |t - a| < e → |w 0| < e → w 1 = 0 →
      (t, w) ∈ O ∧ Θ (t, w) = θ (t, w 0) := fun t w ht hw hw1 => by
    have hL' : L (t, w) = φ (θ (t, w 0)) := by simp [L, π₁, π₂, F, hw1]
    have hs : θ (t, w 0) ∈ φ.source := (hbox t (w 0) ht hw).2
    refine ⟨⟨⟨⟨?_, ?_⟩, abs_lt.1 hw⟩, ?_⟩, ?_⟩
    · change a - e < t
      linarith [(abs_lt.1 ht).1]
    · change t < a + e
      linarith [(abs_lt.1 ht).2]
    · change L (t, w) ∈ φ.target
      rw [hL']
      exact φ.map_source hs
    · change φ.symm (L (t, w)) = _
      rw [hL', φ.left_inv hs]
  refine ⟨e, O, Θ, he, min_le_right _ _, hO, hΘ, hax, fun t ht => ?_⟩
  obtain ⟨htO, hte⟩ := hax t 0 ht (by simpa using he) rfl
  have hte' : Θ (t, 0) = θ (t, 0) := by simpa using hte
  obtain ⟨htW, htD, hts, hiff⟩ := hpe (y := t)
    (by rw [Real.dist_eq]; exact ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  let D₃ : E3 →L[ℝ] E3 := mfderiv (𝓡 3) 𝓘(ℝ, E3) φ (θ (t, 0))
  let D₄ : ℝ × (Fin 2 → ℝ) →L[ℝ] E3 :=
    differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) Θ (t, 0)
  have h₁ : HasFDerivAt L (D₃.comp D₄) (t, 0) := by
    have hd' := (hφd _ hts).hasMFDerivAt
    rw [← hte'] at hd'
    have := hasMFDerivAt_iff_hasFDerivAt.1 (hd'.comp (t, (0 : Fin 2 → ℝ))
      ((hΘ.contMDiffAt (hO.mem_nhds htO)).mdifferentiableAt (by simp)).hasMFDerivAt)
    rw [hte'] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds htO] with z hz
    exact (φ.right_inv hz.2).symm
  have h₂ : HasFDerivAt L ((fderiv ℝ F (t, 0)).comp π₁ + π₂) (t, 0) := by
    have hF' : HasFDerivAt F (fderiv ℝ F (t, 0)) (π₁ (t, 0)) := by
      simpa [π₁] using ((hF.differentiableOn (by simp)).differentiableAt
        (hWo.mem_nhds htW)).hasFDerivAt
    exact (hF'.comp _ π₁.hasFDerivAt).add π₂.hasFDerivAt
  have he' := fun z => DFunLike.congr_fun (h₁.unique h₂) z
  rw [hte']
  unfold tubeFrame
  refine (hiff _ _ _).2 ?_
  change 0 < D (D₃ (D₄ (1, 0))) (D₃ (D₄ (0, ![1, 0]))) (D₃ (D₄ (0, ![0, 1])))
  simp only [ContinuousLinearMap.comp_apply] at he'
  rw [he', he', he']
  simpa [π₁, π₂, Prod.mk_zero_zero] using htD

/-! ### The tube -/

/-- A knot has a tube that extends given strips along it. -/
theorem exists_stripTube [T2Space N] (o : Canon.ManifoldOrientation (𝓡 3) N) {g : ℝ → N}
    (hg : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ g) (hgper : Periodic g 1)
    (hgi : ∀ t t', g t = g t' → ∃ k : ℤ, t = t' + k)
    (hgd : ∀ t, Injective (mfderiv 𝓘(ℝ) (𝓡 3) g t))
    {ι : Type*} [Finite ι] {a : ι → ℝ} (ha : ∀ i j (k : ℤ), a i = a j + k → i = j)
    {θ : ι → ℝ × ℝ → N} {d : ℝ} (hd : 0 < d)
    (hθ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (θ i) (Ioo (a i - d) (a i + d) ×ˢ Ioo (-d) d))
    (hθd : ∀ i, ∀ p ∈ Ioo (a i - d) (a i + d) ×ˢ Ioo (-d) d,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (θ i) p))
    (hθ0 : ∀ i, ∀ t ∈ Ioo (a i - d) (a i + d), θ i (t, 0) = g t) :
    ∃ (ψ : ℝ × (Fin 2 → ℝ) → N) (ε e : ℝ), 0 < ε ∧ 0 < e ∧ e ≤ 1 / 4 ∧ e ≤ d ∧
      (∀ t w, ψ (t + 1, w) = ψ (t, w)) ∧ (∀ t, ψ (t, 0) = g t) ∧
      (∀ i (k : ℤ) t w, |t - k - a i| < e → ‖w‖ < ε → w 1 = 0 →
        ψ (t, w) = θ i (t - k, w 0)) ∧
      (∀ t w, ‖w‖ < ε → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) ∞ ψ (t, w)) ∧
      ∀ t t' w w', ‖w‖ < ε → ‖w'‖ < ε → ψ (t, w) = ψ (t', w') →
        w = w' ∧ ∃ k : ℤ, t = t' + k := by
  classical
  have hE : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  choose e₁ O Θ he₁ he₁d hO hΘ hax hfr using fun i =>
    exists_stripGerm o hd (hθ i) (hθd i (a i, 0) ⟨⟨by linarith, by linarith⟩, by linarith, hd⟩)
  -- a radius that separates the marks
  obtain ⟨e, he, hed, he₂, hee₁, hsep⟩ : ∃ e > 0, e ≤ d ∧ e ≤ 1 / 2 ∧ (∀ i, e ≤ e₁ i) ∧
      ∀ i j (k : ℤ), |a i - a j - k| < 2 * e → a i - a j = k := by
    have hpair : ∀ i j, ∀ᶠ e in 𝓝[>] (0 : ℝ),
        ∀ k : ℤ, |a i - a j - k| < 2 * e → a i - a j = k := by
      intro i j
      set x := a i - a j
      by_cases hx : x = round x
      · filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
          with e he k hk
        rw [hx] at hk
        have h2 : |((round x - k : ℤ) : ℝ)| < 1 := by push_cast; linarith
        have h : round x = k := by
          have : |round x - k| < 1 := by exact_mod_cast h2
          have := Int.abs_lt_one_iff.1 this
          omega
        rw [hx, h]
      · have hδ : 0 < |x - round x| := abs_pos.2 (sub_ne_zero.2 hx)
        filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (half_pos hδ))] with e he k hk
        exact absurd (round_le x k) (by linarith)
    obtain ⟨e, he, h1, h2, h3, h4⟩ :=
      ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
      (((eventually_le_nhds hd).filter_mono nhdsWithin_le_nhds).and
        (((eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono
            nhdsWithin_le_nhds).and
          ((eventually_all.2 fun i =>
              (eventually_le_nhds (he₁ i)).filter_mono nhdsWithin_le_nhds).and
            (eventually_all.2 fun i => eventually_all.2 (hpair i)))))).exists
    exact ⟨e, he, h1, h2, h3, h4⟩
  have huniq : ∀ {t : ℝ} {i j : ι} {k l : ℤ}, |t - k - a i| < e → |t - l - a j| < e →
      i = j ∧ k = l := by
    intro t i j k l h h'
    have hk : a i - a j = ((l - k : ℤ) : ℝ) := hsep i j _ (by
      rw [abs_lt] at h h' ⊢
      push_cast
      constructor <;> linarith)
    obtain rfl : i = j := ha i j (l - k) (by linarith)
    refine ⟨rfl, ?_⟩
    rw [sub_self] at hk
    have : l - k = 0 := by exact_mod_cast hk.symm
    omega
  -- the strips as one periodic germ
  let θp : ℝ × (Fin 2 → ℝ) → N := fun z =>
    if h : ∃ p : ι × ℤ, |z.1 - p.2 - a p.1| < e then Θ h.choose.1 (z.1 - h.choose.2, z.2)
    else g z.1
  have hθp : ∀ {z : ℝ × (Fin 2 → ℝ)} {i : ι} {k : ℤ}, |z.1 - k - a i| < e →
      θp z = Θ i (z.1 - k, z.2) := by
    intro z i k hz
    have h : ∃ p : ι × ℤ, |z.1 - p.2 - a p.1| < e := ⟨(i, k), hz⟩
    obtain ⟨h1, h2⟩ := huniq h.choose_spec hz
    simp only [θp, dif_pos h, h1, h2]
  have hgk : ∀ t (k : ℤ), g (t - k) = g t := fun t k => by
    simpa using hgper.sub_int_mul_eq (x := t) k
  have hθp0 : ∀ t, θp (t, 0) = g t := fun t => by
    by_cases h : ∃ p : ι × ℤ, |t - p.2 - a p.1| < e
    · obtain ⟨⟨i, k⟩, h⟩ := h
      rw [hθp (z := (t, 0)) h, (hax i _ 0 (h.trans_le (hee₁ i)) (by simpa using he₁ i) rfl).2]
      have hd' := abs_lt.1 (h.trans_le hed)
      exact (hθ0 i _ ⟨by linarith [hd'.1], by linarith [hd'.2]⟩).trans (hgk t k)
    · exact dif_neg h
  have hθper : ∀ t w, θp (t + 1, w) = θp (t, w) := fun t w => by
    by_cases h : ∃ p : ι × ℤ, |t - p.2 - a p.1| < e
    · obtain ⟨⟨i, k⟩, h⟩ := h
      have h' : |t + 1 - (k + 1 : ℤ) - a i| < e := by
        push_cast
        rwa [show t + 1 - (k + 1 : ℝ) - a i = t - k - a i by ring]
      rw [hθp (z := (t + 1, w)) h', hθp (z := (t, w)) h]
      push_cast
      ring_nf
    · have h' : ¬∃ p : ι × ℤ, |t + 1 - p.2 - a p.1| < e := fun ⟨⟨i, k⟩, hk⟩ =>
        h ⟨(i, k - 1), by push_cast; rwa [show t - (k - 1 : ℝ) - a i = t + 1 - k - a i by ring]⟩
      simp only [θp, dif_neg h, dif_neg h', hgper t]
  set U : Set ℝ := {t | ∃ i, ∃ k : ℤ, |t - k - a i| < e}
  set Ω : Set (ℝ × (Fin 2 → ℝ)) :=
    ⋃ i, ⋃ k : ℤ, {z | |z.1 - k - a i| < e ∧ (z.1 - k, z.2) ∈ O i}
  have hΩ : IsOpen Ω := isOpen_iUnion fun i => isOpen_iUnion fun k =>
    (isOpen_lt (f := fun z : ℝ × (Fin 2 → ℝ) => |z.1 - k - a i|) (by fun_prop)
      continuous_const).inter
        ((hO i).preimage (f := fun z : ℝ × (Fin 2 → ℝ) => (z.1 - k, z.2)) (by fun_prop))
  have hU : IsOpen U := by
    rw [show U = ⋃ i, ⋃ k : ℤ, {t | |t - k - a i| < e} by ext; simp [U]]
    exact isOpen_iUnion fun i => isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
  have hΩ0 : ∀ t ∈ U, (t, (0 : Fin 2 → ℝ)) ∈ Ω := fun t ⟨i, k, h⟩ => mem_iUnion₂.2
    ⟨i, k, h, (hax i _ 0 (h.trans_le (hee₁ i)) (by simpa using he₁ i) rfl).1⟩
  have hev : ∀ {z : ℝ × (Fin 2 → ℝ)} {i : ι} {k : ℤ}, |z.1 - k - a i| < e →
      θp =ᶠ[𝓝 z] Θ i ∘ fun y => id y + ((-k : ℝ), (0 : Fin 2 → ℝ)) := by
    intro z i k hz
    filter_upwards [(isOpen_lt (f := fun y : ℝ × (Fin 2 → ℝ) => |y.1 - k - a i|) (by fun_prop)
      continuous_const).mem_nhds hz] with y hy
    rw [hθp hy, comp_apply]
    refine congrArg (Θ i) (Prod.ext ?_ ?_) <;> simp [sub_eq_add_neg]
  have hθps : ContMDiffOn 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) ∞ θp Ω := fun z hz => by
    obtain ⟨i, k, hz1, hz2⟩ := mem_iUnion₂.1 hz
    refine ((((hΘ i).contMDiffAt ((hO i).mem_nhds ?_)).comp z
      (contDiff_id.add contDiff_const).contMDiff.contMDiffAt).congr_of_eventuallyEq
        (hev hz1)).contMDiffWithinAt
    rwa [show id z + ((-k : ℝ), (0 : Fin 2 → ℝ)) = (z.1 - k, z.2) by
      simp [sub_eq_add_neg, Prod.ext_iff]]
  let Dp : ℝ → ℝ × (Fin 2 → ℝ) →L[ℝ] E3 := fun t =>
    differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) θp (t, 0)
  have hDp : ∀ {t : ℝ} {i : ι} {k : ℤ}, |t - k - a i| < e →
      Dp t = differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) (Θ i) (t - k, 0) := by
    intro t i k h
    have hsh := ((hasFDerivAt_id (𝕜 := ℝ) ((t, 0) : ℝ × (Fin 2 → ℝ))).add_const
      ((-k : ℝ), (0 : Fin 2 → ℝ))).hasMFDerivAt
    have hm := (hΘ i).contMDiffAt ((hO i).mem_nhds
      (hax i (t - k) 0 (h.trans_le (hee₁ i)) (by simpa using he₁ i) rfl).1)
    have e' : id (t, (0 : Fin 2 → ℝ)) + ((-k : ℝ), (0 : Fin 2 → ℝ)) = (t - k, 0) := by
      simp [sub_eq_add_neg]
    rw [← e'] at hm
    have hd' := ((hm.mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (f := fun y : ℝ × (Fin 2 → ℝ) => id y + ((-k : ℝ), (0 : Fin 2 → ℝ))) (t, 0) hsh
      ).congr_of_eventuallyEq (hev (z := (t, 0)) h)
    rw [e'] at hd'
    exact hd'.mfderiv.trans (ContinuousLinearMap.comp_id _)
  have hθpd : ∀ t ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) θp (t, 0) := fun t ht =>
    (hθps.contMDiffAt (hΩ.mem_nhds (hΩ0 t ht))).mdifferentiableAt (by simp)
  have hframe : ∀ t ∈ U, IsPositiveFrame (o.orient (g t))
      (triple hE (Dp t (1, 0)) (Dp t (0, ![1, 0])) (Dp t (0, ![0, 1]))) := by
    rintro t ⟨i, k, h⟩
    have h' := hfr i (t - k) (h.trans_le (hee₁ i))
    rw [← hθp (z := (t, 0)) h, hθp0] at h'
    rw [hDp h]
    exact h'
  have hvel : ∀ t ∈ U, (curveVelocity (𝓡 3) g t : E3) = Dp t (1, 0) := fun t ht => by
    have h := (hθpd t ht).hasMFDerivAt.comp (f := fun u : ℝ => (id u, (0 : Fin 2 → ℝ))) t
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : Fin 2 → ℝ) t)).hasMFDerivAt
    rw [show g = θp ∘ fun u : ℝ => (id u, (0 : Fin 2 → ℝ)) from funext fun u => (hθp0 u).symm]
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) _ t (1 : ℝ) = _
    rw [h.mfderiv]
    rfl
  have hacross : ∀ t ∈ U, ∀ v,
      differential 𝓘(ℝ, Fin 2 → ℝ) (𝓡 3) (fun w => θp (t, w)) 0 v = Dp t (0, v) := fun t ht v => by
    have h := (hθpd t ht).hasMFDerivAt.comp (f := fun w : Fin 2 → ℝ => (t, id w)) 0
      ((hasFDerivAt_const t (0 : Fin 2 → ℝ)).prodMk (hasFDerivAt_id 0)).hasMFDerivAt
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 3) (θp ∘ fun w : Fin 2 → ℝ => (t, id w)) 0 v = _
    rw [h.mfderiv]
    rfl
  -- a framing that follows the strips
  obtain ⟨β', hβ', hβ'per, -, hβ'1, hβ's⟩ := exists_periodicCutoff a he he₂
  obtain ⟨β, hβ, hβper, hβ01, hβ1, hβs⟩ :=
    exists_periodicCutoff a (e := e / 4) (by linarith) (by linarith)
  have hsuppU : ∀ t ∈ tsupport β', t ∈ U := fun t ht => by
    obtain ⟨i, k, h⟩ := hβ's t ht
    exact ⟨i, k, h.trans_lt (by linarith)⟩
  let zb : ℝ × ℝ → TangentBundle (𝓡 3) N := fun p => ⟨g p.2, 0⟩
  let sect : ℝ × ℝ → TangentBundle 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (ℝ × (Fin 2 → ℝ)) := fun p =>
    ⟨(p.2, 0), (0, β' p.2 • ![1, 0])⟩
  let b₀ : ℝ × ℝ → TangentBundle (𝓡 3) N := fun p =>
    if β' p.2 = 0 then zb p else tangentMap 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) θp (sect p)
  have hb₀p : ∀ p, (b₀ p).proj = g p.2 := fun p => by
    simp only [b₀]
    split_ifs
    exacts [rfl, hθp0 _]
  have hb₀U : ∀ p : ℝ × ℝ, p.2 ∈ U →
      b₀ p = tangentMap 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) θp (sect p) := fun p _ => by
    by_cases h : β' p.2 = 0
    · simp only [b₀, if_pos h]
      refine TotalSpace.ext (hθp0 _).symm (heq_of_eq ?_)
      change (0 : E3) = Dp p.2 (0, β' p.2 • ![1, 0])
      rw [h, zero_smul, Prod.mk_zero_zero, map_zero]
    · exact if_neg h
  have hb₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ b₀ := fun p => by
    by_cases hp : p.2 ∈ tsupport β'
    · have hUo : IsOpen (Prod.snd ⁻¹' U : Set (ℝ × ℝ)) := hU.preimage continuous_snd
      have hT := (hθps.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hΩ.uniqueMDiffOn).congr
        fun q hq => (tangentMapWithin_eq_tangentMap (hΩ.uniqueMDiffWithinAt hq)
          ((hθps.contMDiffAt (hΩ.mem_nhds hq)).mdifferentiableAt (by simp))).symm
      have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.2, (0 : Fin 2 → ℝ)),
          ((0 : ℝ), β' q.2 • (![1, 0] : Fin 2 → ℝ))) :=
        (contDiff_snd.prodMk contDiff_const).prodMk
          (contDiff_const.prodMk ((hβ'.comp contDiff_snd).smul contDiff_const))
      have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × (Fin 2 → ℝ))).tangent ∞ sect :=
        (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℝ × (Fin 2 → ℝ)))
          (n := ∞)).comp hc.contMDiff
      exact ((hT.comp hs.contMDiffOn fun q hq => hΩ0 _ hq).congr fun q hq => hb₀U q hq
        ).contMDiffAt (hUo.mem_nhds (hsuppU _ hp))
    · refine (((contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : N → Type _)).comp
        (hg.comp contDiff_snd.contMDiff)) p).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport β').isOpen_compl.preimage continuous_snd).mem_nhds hp]
        with q hq
      exact if_pos (image_eq_zero_of_notMem_tsupport hq)
  have hb₀per : ∀ s, Periodic (fun t => b₀ (s, t)) 1 := fun s t => by
    simp only [b₀, hβ'per t]
    split_ifs with h
    · exact congrArg (fun x : N => (⟨x, 0⟩ : TangentBundle (𝓡 3) N)) (hgper t)
    · obtain ⟨i, k, hk⟩ := hsuppU t (subset_tsupport _ h)
      have hk' : |t + 1 - (k + 1 : ℤ) - a i| < e := by
        push_cast
        rwa [show t + 1 - (k + 1 : ℝ) - a i = t - k - a i by ring]
      refine TotalSpace.ext (hθper t 0) (heq_of_eq ?_)
      change Dp (t + 1) (0, β' (t + 1) • ![1, 0]) = Dp t (0, β' t • ![1, 0])
      rw [hDp hk', hDp hk, hβ'per t]
      push_cast
      ring_nf
  have hDU : ∀ t, β' t = 1 → t ∈ U := fun t h => hsuppU t (subset_tsupport _ (by simp [h]))
  have hb₀D : ∀ t, β' t = 1 → ((b₀ (0, t)).2 : E3) = Dp t (0, ![1, 0]) := fun t h => by
    rw [hb₀U (0, t) (hDU t h)]
    change Dp t (0, β' t • ![1, 0]) = _
    rw [h, one_smul]
  have hcur : (fun u => (b₀ (0, u)).proj) = g := funext fun u => hb₀p _
  have himm : ∀ t, curveVelocity (𝓡 3) g t ≠ 0 := fun t h =>
    (one_ne_zero (α := ℝ)) (hgd t (h.trans (map_zero _).symm))
  obtain ⟨b', hb', hb'per, hb'p, hb'D, hb'ind⟩ := exists_framing_extend hE hb₀ hb₀per (s₀ := 0)
    (by rw [hcur]; exact himm) (D := {t | β' t = 1})
    (isClosed_eq hβ'.continuous continuous_const)
    (fun t k ht => ((by simpa using (hβ'per.int_mul k) t : β' (t + k) = β' t)).trans ht)
    fun t ht => by
      rw [hcur]
      change LinearIndependent ℝ (M := E3) ![(curveVelocity (𝓡 3) g t : E3), ((b₀ (0, t)).2 : E3)]
      rw [hvel t (hDU t ht), hb₀D t ht]
      obtain ⟨f, -, -, hf⟩ := hframe t (hDU t ht)
      have hli := (linearIndependent_triple_iff hE).1
        (by_contra fun hn => hf.ne' (f.map_linearDependent _ hn))
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      have h := Fintype.linearIndependent_iff.1 hli ![x, y, 0] (by
        simp only [Fin.sum_univ_three]
        simpa using hxy)
      exact ⟨h 0, h 1⟩
  let b : ℝ → TangentBundle (𝓡 3) N := fun t => b' (0, t)
  have hb : ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞ b :=
    hb'.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hbp : ∀ t, (b t).proj = g t := fun t => (hb'p _).trans (hb₀p _)
  have hbcur : (fun u => (b u).proj) = g := funext hbp
  have hbind : ∀ t, LinearIndependent ℝ
      ![curveVelocity (𝓡 3) (fun u => (b u).proj) t, (b t).2] := fun t => by
    have hi := hb'ind _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [show (fun u => (b' (0, u)).proj) = g from hbcur] at hi
    have hb2 : b t = b' (0, Int.fract t) := by
      change b' (0, t) = _
      conv_lhs => rw [← Int.fract_add_floor t]
      simpa using ((hb'per 0).int_mul ⌊t⌋) (Int.fract t)
    have hv : (curveVelocity (𝓡 3) g t : E3) = curveVelocity (𝓡 3) g (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      exact curveVelocity_add_intCast hg hgper _ _
    rw [hbcur]
    change LinearIndependent ℝ (M := E3) ![(curveVelocity (𝓡 3) g t : E3), ((b t).2 : E3)]
    rw [hv, congrArg (fun z : TangentBundle (𝓡 3) N => (z.2 : E3)) hb2]
    exact hi
  have hβU : ∀ t ∈ tsupport β, β' t = 1 ∧ t ∈ U := fun t ht => by
    obtain ⟨i, k, h⟩ := hβs t ht
    have h1 := hβ'1 i k t (h.trans (by linarith))
    exact ⟨h1, hDU t h1⟩
  have hb2 : ∀ t ∈ tsupport β, ((b t).2 : E3) = Dp t (0, ![1, 0]) := fun t ht => by
    change ((b' (0, t)).2 : E3) = _
    rw [hb'D (0, t) (hβU t ht).1]
    exact hb₀D t (hβU t ht).1
  obtain ⟨ψ, hψ, hψper, hψ0, hψ1, hψpos, η, hη, hψe⟩ := exists_tube hE o hb
    (hb'per 0) hbind hβ hβper hβ01 hΩ (fun t ht => hΩ0 t (hβU t ht).2) hθps hθper
    (fun t _ => (hθp0 t).trans (hbp t).symm)
    (fun t ht => by rw [hacross t (hβU t ht).2, hb2 t ht])
    (fun t ht => by
      rw [hbp, hbcur, hvel t (hβU t ht).2, hb2 t ht, hacross t (hβU t ht).2]
      exact hframe t (hβU t ht).2)
  let K : Canon.FramedLink (𝓡 3) N :=
    { numComponents := 1
      band := fun _ => b
      isFramedLinkBand := ⟨fun _ => hb, fun _ => hb'per 0, fun i j s t h => by
        rw [hbp, hbp] at h
        obtain ⟨k, hk⟩ := hgi t s h.symm
        exact ⟨Subsingleton.elim (α := Fin 1) i j, k, hk⟩, fun _ => hbind⟩ }
  obtain ⟨ε₀, hε₀, hεd, hεi⟩ := exists_tube_radius hE o K (ψ := fun _ => ψ) (fun _ => hψ)
    (fun _ => hψper) (fun _ => hψ0) fun c t => by
      rw [tubeFrame_middle hE hψ, hψ1, show (fun t => ψ (t, 0)) = fun u => (b u).proj from
        funext hψ0]
      exact hψpos t
  have hinj : ∀ t t' w w', ‖w‖ ≤ ε₀ → ‖w'‖ ≤ ε₀ → ψ (t, w) = ψ (t', w') →
      w = w' ∧ ∃ k : ℤ, t = t' + k := fun t t' w w' hw hw' h => by
    obtain ⟨-, hww, k, hk⟩ := hεi ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t t' w w' hw hw' h
    exact ⟨hww, -k, by rw [hk]; push_cast; ring⟩
  refine ⟨ψ, min ε₀ (min η e), e / 16, lt_min hε₀ (lt_min hη he), by linarith, by linarith,
    by linarith, hψper, fun t => (hψ0 t).trans (hbp t), fun i k t w ht hw hw1 => ?_,
    fun t w hw => ?_, fun t t' w w' hw hw' h => hinj t t' w w' (hw.le.trans (min_le_left _ _))
      (hw'.le.trans (min_le_left _ _)) h⟩
  · have hte : |t - k - a i| < e := ht.trans_le (by linarith)
    have hwe : ‖w‖ < e := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [hψe t w (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hβ1 i k t (by linarith)), hθp (z := (t, w)) hte]
    exact (hax i _ w (hte.trans_le (hee₁ i))
      (((norm_le_pi_norm w 0).trans_lt hwe).trans_le (hee₁ i)) hw1).2
  · refine isLocalDiffeomorphAt_of_injOn
      (U := {z : ℝ × (Fin 2 → ℝ) | |z.1 - t| < 1 / 2 ∧ ‖z.2‖ < ε₀})
      ((isOpen_lt (f := fun z : ℝ × (Fin 2 → ℝ) => |z.1 - t|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun z : ℝ × (Fin 2 → ℝ) => ‖z.2‖) (by fun_prop) continuous_const))
      hψ.contMDiffOn (fun z hz z' hz' h => ?_) (fun z hz => ?_)
      ⟨by simp, hw.trans_le (min_le_left _ _)⟩
    · obtain ⟨hww, k, hk⟩ := hinj z.1 z'.1 z.2 z'.2 hz.2.le hz'.2.le h
      refine Prod.ext ?_ hww
      have h1 := abs_lt.1 hz.1
      have h2 := abs_lt.1 hz'.1
      have h3 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
      rw [hk, this, Int.cast_zero, add_zero]
    · have hi : Injective (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) ψ z) :=
        (hεd ⟨0, Nat.one_pos⟩ z.1 z.2 hz.2.le).2
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) ψ z).toLinearMap)
        (by rw [hE]; simp)).1 hi⟩

/-! ### The parallel and the disc -/

/-- **Tube coordinates of a knot with a spanning disc.**  The knot `g` bounds the disc `G`, which
does not return to it and misses `X`. Near the marks `a i` the disc is the side `x > 0` of the
strip `θ i`, and `X` comes to the knot only there, on the lines `x < 0` of the strips. The result
is a tube `Ψ`, a parallel `n` and a disc `G'` off `X` and off the knot that spans the middle
parallel in the direction `n`; near the marks the real axis of `Ψ` is the strip and `n` is `1`. -/
theorem exists_knotTube [T2Space N] (o : Canon.ManifoldOrientation (𝓡 3) N) {g : ℝ → N}
    (hg : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ g) (hgper : Periodic g 1)
    (hgi : ∀ t t', g t = g t' → ∃ k : ℤ, t = t' + k)
    (hgd : ∀ t, Injective (mfderiv 𝓘(ℝ) (𝓡 3) g t))
    {X : Set N} {G : ℂ → N} (hG : ContinuousOn G (closedBall 0 1))
    (hGrim : ∀ t, G (turnPoint t) = g t)
    (hGg : ∀ z ∈ ball (0 : ℂ) 1, G z ∉ range g) (hGX : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∉ X)
    {ι : Type*} [Finite ι] {a : ι → ℝ} (ha : ∀ i j (k : ℤ), a i = a j + k → i = j)
    {θ : ι → ℝ × ℝ → N} {d : ℝ} (hd : 0 < d)
    (hθ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (θ i) (Ioo (a i - d) (a i + d) ×ˢ Ioo (-d) d))
    (hθd : ∀ i, ∀ p ∈ Ioo (a i - d) (a i + d) ×ˢ Ioo (-d) d,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (θ i) p))
    (hθ0 : ∀ i, ∀ t ∈ Ioo (a i - d) (a i + d), θ i (t, 0) = g t)
    (hGθ : ∀ i, ∃ c > 0, ∀ t ∈ Ioo (a i - d) (a i + d), ∀ ρ ∈ Ioc (1 - d) 1,
      G (ρ • turnPoint t) = θ i (t, c * (1 - ρ)))
    (hXloc : ∀ t, g t ∈ closure X → ∃ i, ∃ k : ℤ, t = a i + k)
    (hXθ : ∀ i, ∀ r > 0, ∀ᶠ y in 𝓝 (g (a i)), y ∈ X → ∃ x ∈ Ioo (-r) 0, y = θ i (a i, x)) :
    ∃ (Ψ : ℝ × ℂ → N) (n : ℝ → ℂ) (G' : ℂ → N) (c d' : ℝ), 0 < c ∧ c ≤ d ∧ 0 < d' ∧ d' ≤ d ∧
      (∀ t w, Ψ (t + 1, w) = Ψ (t, w)) ∧ (∀ t, Ψ (t, 0) = g t) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ p) ∧
      (∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
        w = w' ∧ ∃ k : ℤ, t = t' + k) ∧
      ContDiff ℝ ∞ n ∧ Periodic n 1 ∧ (∀ t, ‖n t‖ = 1) ∧
      (∀ (t : ℝ) (ζ : ℂ), ‖ζ‖ < 1 → Ψ (t, ζ * n t) ∈ X → ζ.re ≤ 0) ∧
      (∀ i, ∀ t ∈ Ioo (a i - d') (a i + d'), n t = 1 ∧
        ∀ x ∈ Ioo (-1 : ℝ) 1, Ψ (t, (x : ℂ)) = θ i (t, c * x)) ∧
      ContinuousOn G' (closedBall 0 1) ∧
      (∀ t, G' (turnPoint t) = Ψ (t, ((1 / 2 : ℝ) : ℂ) * n t)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, G' z ∉ X ∪ range fun t => Ψ (t, 0) := by
  obtain ⟨ψ, ε₀, e, hε₀, he, he4, hed, hψper, hψ0, hψθ, hψd, hψi⟩ :=
    exists_stripTube o hg hgper hgi hgd ha hd hθ hθd hθ0
  -- a thinner tube meets `X` only on the lines behind the marks
  obtain ⟨ε, hε, hεε₀, hεd, hXψ⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ d ∧ ∀ (t : ℝ) (w : Fin 2 → ℝ), ‖w‖ < ε →
      ψ (t, w) ∈ X → ∃ i, ∃ k : ℤ, t = a i + k ∧ w 1 = 0 ∧ w 0 < 0 := by
    have hev : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 (t₀, 0),
        ψ q ∈ X → ∃ i, ∃ k : ℤ, q.1 = a i + k ∧ q.2 1 = 0 ∧ q.2 0 < 0 := by
      intro t₀ _
      have hc : ContinuousAt ψ (t₀, 0) :=
        (hψd t₀ 0 (by simpa using hε₀)).contMDiffAt.continuousAt
      by_cases h : g t₀ ∈ closure X
      · obtain ⟨i, k, rfl⟩ := hXloc t₀ h
        have hgi' : ψ (a i + k, 0) = g (a i) := by
          rw [hψ0]
          simpa using (hgper.int_mul k) (a i)
        filter_upwards [hc.eventually (hgi' ▸ hXθ i ε₀ hε₀),
          (isOpen_lt (f := fun q : ℝ × (Fin 2 → ℝ) => ‖q.2‖) (by fun_prop)
            continuous_const).mem_nhds (show ‖(0 : Fin 2 → ℝ)‖ < ε₀ by simpa using hε₀)]
          with q hq hq2 hqX
        obtain ⟨x, hx, hqe⟩ := hq hqX
        have hxn : ‖(![x, 0] : Fin 2 → ℝ)‖ < ε₀ := (pi_norm_lt_iff hε₀).2 fun j => by
          fin_cases j
          · simpa [abs_of_neg hx.2] using neg_lt.1 hx.1
          · simpa using hε₀
        have hθψ : ψ (a i, ![x, 0]) = θ i (a i, x) := by
          simpa using hψθ i 0 (a i) ![x, 0] (by simpa using he) hxn rfl
        obtain ⟨hw, k', hk'⟩ := hψi q.1 (a i) q.2 ![x, 0] hq2 hxn (hqe.trans hθψ.symm)
        exact ⟨i, k', hk', by simp [hw], by simpa [hw] using hx.2⟩
      · filter_upwards [hc.eventually (isClosed_closure.isOpen_compl.mem_nhds
          (show ψ (t₀, 0) ∈ (closure X)ᶜ by rw [hψ0]; exact h))] with q hq hqX
        exact absurd (subset_closure hqX) hq
    have hev' : ∀ᶠ w : Fin 2 → ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1,
        ψ (t, w) ∈ X → ∃ i, ∃ k : ℤ, t = a i + k ∧ w 1 = 0 ∧ w 0 < 0 :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
        (continuous_swap.tendsto ((0 : Fin 2 → ℝ), t)).eventually (hev t ht)
    obtain ⟨ε₁, hε₁, h⟩ := Metric.eventually_nhds_iff.1 hev'
    refine ⟨min (min ε₁ d) ε₀, lt_min (lt_min hε₁ hd) hε₀, min_le_right _ _,
      (min_le_left _ _).trans (min_le_right _ _), fun t w hw hX => ?_⟩
    have hper : ψ (Int.fract t, w) = ψ (t, w) := by
      have hp : Periodic (fun u => ψ (u, w)) 1 := fun u => hψper u w
      rw [Int.fract]
      simpa using hp.sub_int_mul_eq ⌊t⌋ (x := t)
    obtain ⟨i, k, hk, h1, h2⟩ := h (y := w)
      (by rw [dist_zero_right]; exact hw.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (Int.fract t)
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (hper ▸ hX)
    refine ⟨i, k + ⌊t⌋, ?_, h1, h2⟩
    rw [Int.fract] at hk
    push_cast
    linarith
  -- complex coordinates
  let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
    (Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm).trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε.ne'))
  have hL0 : ∀ z : ℂ, L z 0 = ε * z.re := fun z => by simp [L]
  have hL1 : ∀ z : ℂ, L z 1 = ε * z.im := fun z => by simp [L]
  have hLn : ∀ z : ℂ, ‖z‖ < 1 → ‖L z‖ < ε := fun z hz => (pi_norm_lt_iff hε).2 fun j => by
    fin_cases j
    · change ‖L z 0‖ < ε
      rw [hL0, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε ((Complex.abs_re_le_norm z).trans_lt hz)
    · change ‖L z 1‖ < ε
      rw [hL1, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε ((Complex.abs_im_le_norm z).trans_lt hz)
  let Ψ : ℝ × ℂ → N := fun p => ψ (p.1, L p.2)
  have hΨ0 : ∀ t, Ψ (t, 0) = g t := fun t => by simp [Ψ, hψ0]
  have hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ p := fun p hp =>
    ((((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L).toDiffeomorph.isLocalDiffeomorph p).comp
      (K := 𝓡 3) (P := N) (hψd p.1 (L p.2) ((hLn _ hp).trans_le hεε₀)))
  have hΨi : ∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
      w = w' ∧ ∃ k : ℤ, t = t' + k := fun t t' w w' hw hw' h => by
    obtain ⟨h1, h2⟩ := hψi t t' (L w) (L w') ((hLn w hw).trans_le hεε₀)
      ((hLn w' hw').trans_le hεε₀) h
    exact ⟨L.injective h1, h2⟩
  have hΨper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w) := fun t w => hψper t (L w)
  have hΨk : ∀ t (k : ℤ) w, Ψ (t + k, w) = Ψ (t, w) := fun t k w => by
    simpa using (show Periodic (fun u => Ψ (u, w)) 1 from fun u => hΨper u w).int_mul k t
  have hΨθ : ∀ i (k : ℤ) (t x : ℝ), |t - k - a i| < e → |x| < 1 →
      Ψ (t, (x : ℂ)) = θ i (t - k, ε * x) := fun i k t x ht hx => by
    have h := hψθ i k t (L x) ht ((hLn _ (by simpa using hx)).trans_le hεε₀) (by simp [hL1])
    simpa [Ψ, hL0] using h
  have hΨX : ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 → Ψ (t, w) ∈ X →
      ∃ i, ∃ k : ℤ, t = a i + k ∧ w.re < 0 := fun t w hw h => by
    obtain ⟨i, k, h1, -, h3⟩ := hXψ t (L w) (hLn w hw) h
    rw [hL0] at h3
    exact ⟨i, k, h1, neg_of_mul_neg_right h3 hε.le⟩
  -- a circle of the disc in the tube
  have htp : Continuous fun z : ℝ × ℝ => z.1 • turnPoint z.2 :=
    continuous_fst.smul (contDiff_turnPoint.continuous.comp continuous_snd)
  have hball : ∀ {ρ : ℝ}, ρ ∈ Icc (0 : ℝ) 1 → ∀ t, ρ • turnPoint t ∈ closedBall (0 : ℂ) 1 :=
    fun hρ t => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg hρ.1]
      exact hρ.2
  have hlift : ∀ᶠ ρ in 𝓝 (1 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ρ ∈ Icc (0 : ℝ) 1 →
      ∃ q : ℝ × ℂ, |q.1 - t| < e / 4 ∧ ‖q.2‖ < 1 ∧ Ψ q = G (ρ • turnPoint t) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ _ => ?_
    obtain ⟨Φ, hΦ0, hΦ⟩ := hΨd (t₀, 0) (by simp)
    set V : Set (ℝ × ℂ) := Φ.source ∩ {q | |q.1 - t₀| < e / 8 ∧ ‖q.2‖ < 1}
    have hVo : IsOpen V := Φ.open_source.inter
      ((isOpen_lt (f := fun q : ℝ × ℂ => |q.1 - t₀|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun q : ℝ × ℂ => ‖q.2‖) (by fun_prop) continuous_const))
    have hVn : Φ '' V ∈ 𝓝 (G ((1 : ℝ) • turnPoint t₀)) :=
      (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hVo inter_subset_left).mem_nhds
        ⟨(t₀, 0), ⟨hΦ0, by simpa using he, by simp⟩,
          by rw [one_smul, hGrim, ← hΨ0, hΦ hΦ0]; rfl⟩
    have h1 := (htp.tendsto ((1 : ℝ), t₀)).eventually (eventually_nhdsWithin_iff.1
      ((hG _ (hball (right_mem_Icc.2 zero_le_one) t₀)).eventually_mem hVn))
    filter_upwards [h1, (isOpen_lt (f := fun z : ℝ × ℝ => |z.2 - t₀|) (by fun_prop)
      continuous_const).mem_nhds (show |((1 : ℝ), t₀).2 - t₀| < e / 8 by simpa using he)]
      with z hz hz2 hzI
    obtain ⟨q, ⟨hqΦ, hq1, hq2⟩, hqe⟩ := hz (hball hzI z.2)
    refine ⟨q, ?_, hq2, (hΦ hqΦ).trans hqe⟩
    have hz2' : |t₀ - z.2| < e / 8 := by rw [abs_sub_comm]; exact hz2
    linarith [abs_sub_le q.1 t₀ z.2]
  choose cθ hcθ hGθ' using hGθ
  obtain ⟨ρ₀, hρ0, hρ1, hρd, hρc, hρlift⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ 1 - d < ρ₀ ∧
      (∀ i, cθ i * (1 - ρ₀) < ε) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ρ₀ ∈ Icc (0 : ℝ) 1 →
        ∃ q : ℝ × ℂ, |q.1 - t| < e / 4 ∧ ‖q.2‖ < 1 ∧ Ψ q = G (ρ₀ • turnPoint t) := by
    have h1 : ∀ᶠ ρ in 𝓝 (1 : ℝ), ∀ i, cθ i * (1 - ρ) < ε := eventually_all.2 fun i =>
      (Continuous.tendsto' (f := fun ρ => cθ i * (1 - ρ)) (by fun_prop) 1 0
        (by simp)).eventually (eventually_lt_nhds hε)
    obtain ⟨ρ, hρ1, h0, h2, h3, h4⟩ := ((eventually_mem_nhdsWithin (s := Iio (1 : ℝ)) (a := 1)).and
      (((eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).and
        ((eventually_gt_nhds (show 1 - d < (1 : ℝ) by linarith)).and (h1.and hlift))
        ).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨ρ, h0, hρ1, h2, h3, h4⟩
  have hρI : ρ₀ ∈ Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ1.le⟩
  let γ : ℝ → N := fun t => G (ρ₀ • turnPoint t)
  have hγk : ∀ t (k : ℤ), γ (t + k) = γ t := fun t k => by
    simp only [γ, turnPoint_eq_iff.2 ⟨k, rfl⟩]
  have hγc : Continuous γ := hG.comp_continuous
    (contDiff_turnPoint.continuous.const_smul ρ₀) (hball hρI)
  have hlift' : ∀ t, ∃ q : ℝ × ℂ, |q.1 - t| < e / 4 ∧ ‖q.2‖ < 1 ∧ Ψ q = γ t := fun t => by
    obtain ⟨q, h1, h2, h3⟩ :=
      hρlift (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ hρI
    refine ⟨(q.1 + ⌊t⌋, q.2), ?_, h2, ?_⟩
    · rwa [show q.1 + ⌊t⌋ - t = q.1 - Int.fract t by rw [Int.fract]; ring]
    · rw [hΨk, show Ψ (q.1, q.2) = γ (Int.fract t) from h3, ← hγk _ ⌊t⌋, Int.fract_add_floor]
  choose q hq1 hq2 hqγ using hlift'
  have hquniq : ∀ {t : ℝ} {p : ℝ × ℂ}, |p.1 - t| < e / 4 → ‖p.2‖ < 1 → Ψ p = γ t → q t = p := by
    intro t p h1 h2 h3
    obtain ⟨hw, k, hk⟩ := hΨi (q t).1 p.1 (q t).2 p.2 (hq2 t) h2 ((hqγ t).trans h3.symm)
    refine Prod.ext ?_ hw
    have h4 : |(k : ℝ)| < 1 := by
      have := abs_lt.1 (hq1 t)
      have := abs_lt.1 h1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [hk, this, Int.cast_zero, add_zero]
  have hqper : ∀ t, q (t + 1) = ((q t).1 + 1, (q t).2) := fun t =>
    hquniq (by simpa using hq1 t) (hq2 t)
      (by rw [hΨper]; exact (hqγ t).trans (by simpa using (hγk t 1).symm))
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun t₁ => by
    have hl := hΨd (q t₁) (hq2 t₁)
    have hinv := hl.localInverse_contMDiffAt.continuousAt
    have hval : hl.localInverse (Ψ (q t₁)) = q t₁ :=
      hl.localInverse_left_inv hl.localInverse_mem_target
    rw [hqγ t₁] at hinv hval
    have hcand : ContinuousAt (hl.localInverse ∘ γ) t₁ := hinv.comp hγc.continuousAt
    refine hcand.congr ?_
    have hright := hl.localInverse_eventuallyEq_right
    rw [hqγ t₁] at hright
    filter_upwards [hγc.continuousAt.eventually hright,
      (hcand.fst.sub continuousAt_id).abs.eventually (eventually_lt_nhds
        (show |(hl.localInverse (γ t₁)).1 - id t₁| < e / 4 by rw [hval]; exact hq1 t₁)),
      hcand.snd.norm.eventually (eventually_lt_nhds
        (show ‖(hl.localInverse (γ t₁)).2‖ < 1 by rw [hval]; exact hq2 t₁))] with t h1 h2 h3
    exact (hquniq h2 h3 h1).symm
  have hqmark : ∀ i (k : ℤ) t, |t - k - a i| < e →
      ∃ x : ℝ, 0 < x ∧ q t = (t, (x : ℂ)) := by
    intro i k t ht
    have hx : 0 < cθ i * (1 - ρ₀) / ε := div_pos (mul_pos (hcθ i) (by linarith)) hε
    refine ⟨cθ i * (1 - ρ₀) / ε, hx, hquniq (by simpa using he) ?_ ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg hx.le, div_lt_one hε]
      exact hρc i
    · rw [hΨθ i k t _ ht (by rw [abs_of_pos hx, div_lt_one hε]; exact hρc i),
        mul_div_cancel₀ _ hε.ne', ← hGθ' i (t - k) ?_ ρ₀ ⟨hρd, hρ1.le⟩]
      · simpa [γ, sub_eq_add_neg] using hγk t (-k)
      · have h' := abs_lt.1 (ht.trans_le hed)
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hq0 : ∀ t, (q t).2 ≠ 0 := fun t h => by
    refine hGg (ρ₀ • turnPoint t) ?_ ⟨(q t).1, ?_⟩
    · rwa [mem_ball_zero_iff, norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg hρ0.le]
    · rw [← hΨ0, ← h]
      exact hqγ t
  -- the smoothed direction
  let m : ℝ → ℂ := fun t => (‖(q t).2‖⁻¹ : ℝ) • (q t).2
  have hmc : Continuous m :=
    (hqc.snd.norm.inv₀ fun t => norm_ne_zero_iff.2 (hq0 t)).smul hqc.snd
  obtain ⟨f, hf, hfper, hfm⟩ := exists_periodic_approx hmc (fun t => by simp [m, hqper])
    (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨β, hβ, hβper, hβ01, hβ1, hβs⟩ := exists_periodicCutoff a he (by linarith)
  let f₁ : ℝ → ℂ := fun t => (1 - β t) • f t + β t • (1 : ℂ)
  have hf₁ : ContDiff ℝ ∞ f₁ :=
    ((contDiff_const.sub hβ).smul hf).add (hβ.smul contDiff_const)
  have hm1 : ∀ t, ‖m t‖ = 1 := fun t => norm_inv_norm_smul (hq0 t)
  have hf₁m : ∀ t, ‖f₁ t - m t‖ < 1 / 4 := fun t => by
    by_cases hb : β t = 0
    · simpa [f₁, hb] using hfm t
    · obtain ⟨i, k, hk⟩ := hβs t (subset_tsupport _ hb)
      obtain ⟨x, hx, hqx⟩ := hqmark i k t (hk.trans_lt (by linarith))
      have hm : m t = 1 := by
        simp [m, hqx, Real.norm_of_nonneg hx.le, hx.ne']
      have h := hfm t
      rw [hm] at h ⊢
      rw [show f₁ t - 1 = (1 - β t) • (f t - 1) by
        simp only [f₁, sub_smul, one_smul, smul_sub]; abel, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 (hβ01 t).2)]
      nlinarith [(hβ01 t).1, (hβ01 t).2, norm_nonneg (f t - 1)]
  have hf₁0 : ∀ t, f₁ t ≠ 0 := fun t h => by
    have := hf₁m t
    rw [h, zero_sub, norm_neg, hm1] at this
    norm_num at this
  let n : ℝ → ℂ := fun t => (‖f₁ t‖⁻¹ : ℝ) • f₁ t
  have hn : ContDiff ℝ ∞ n := ((hf₁.norm ℝ hf₁0).inv fun t => norm_ne_zero_iff.2 (hf₁0 t)).smul hf₁
  have hn1 : ∀ t, ‖n t‖ = 1 := fun t => norm_inv_norm_smul (hf₁0 t)
  have hnper : Periodic n 1 := fun t => by simp [n, f₁, hfper t, hβper t]
  have hnm : ∀ t, ‖n t - m t‖ < 1 / 2 := fun t => by
    have h0 := norm_pos_iff.2 (hf₁0 t)
    have h1 : ‖n t - f₁ t‖ = |1 - ‖f₁ t‖| := by
      rw [show n t - f₁ t = (‖f₁ t‖⁻¹ - 1) • f₁ t by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, ← abs_of_pos h0, ← abs_mul, abs_of_pos h0, sub_mul,
        inv_mul_cancel₀ h0.ne', one_mul]
    have h2 : |1 - ‖f₁ t‖| ≤ ‖f₁ t - m t‖ := by
      rw [← hm1 t, abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
    linarith [norm_sub_le_norm_sub_add_norm_sub (n t) (f₁ t) (m t), hf₁m t]
  have hnmark : ∀ i (k : ℤ) t, |t - k - a i| ≤ e / 4 → n t = 1 := fun i k t h => by
    simp [n, f₁, hβ1 i k t h]
  -- from the circle to the parallel, along segments in the tube
  let seg : ℝ → ℝ → ℝ × ℂ := fun u t =>
    ((q t).1 + u * (t - (q t).1), (1 - u) • (q t).2 + u • (((1 / 2 : ℝ) : ℂ) * n t))
  have hseg1 : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ∀ t, ‖(seg u t).2‖ < 1 := fun {u} hu t => by
    have := (convex_ball (0 : ℂ) 1) (mem_ball_zero_iff.2 (hq2 t))
      (show ((1 / 2 : ℝ) : ℂ) * n t ∈ ball (0 : ℂ) 1 by
        rw [mem_ball_zero_iff, norm_mul, hn1, Complex.norm_real]; norm_num)
      (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
    exact mem_ball_zero_iff.1 this
  have hseg0 : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ∀ t, (seg u t).2 ≠ 0 := fun {u} hu t h => by
    set A := (1 - u) * ‖(q t).2‖
    have hA : 0 ≤ A := mul_nonneg (sub_nonneg.2 hu.2) (norm_nonneg _)
    have h1 : A • m t + (u / 2) • n t = 0 := by
      rw [← h]
      change A • m t + (u / 2) • n t = (1 - u) • (q t).2 + u • (((1 / 2 : ℝ) : ℂ) * n t)
      simp only [A, m, smul_smul, ← Complex.real_smul]
      rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hq0 t)), mul_one, ← div_eq_mul_one_div]
    have h2 : A = u / 2 := by
      have := congrArg norm (eq_neg_of_add_eq_zero_left h1)
      rwa [norm_neg, norm_smul A, hm1, norm_smul (u / 2), hn1, mul_one, mul_one,
        Real.norm_of_nonneg hA,
        Real.norm_of_nonneg (by linarith [hu.1])] at this
    rcases hu.1.eq_or_lt with rfl | hu0
    · have : ‖(q t).2‖ = 0 := by simpa [A] using h2
      exact hq0 t (norm_eq_zero.1 this)
    · rw [h2, ← smul_add, smul_eq_zero] at h1
      have hh := h1.resolve_left (by linarith)
      have := hnm t
      rw [eq_neg_of_add_eq_zero_left hh, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hn1] at this
      norm_num at this
  have hsegX : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ∀ t, Ψ (seg u t) ∉ X := fun {u} hu t h => by
    obtain ⟨i, k, hk, hre⟩ := hΨX _ _ (hseg1 hu t) h
    have ht : |t - k - a i| < e / 4 := by
      rw [show t - k - a i = t - (a i + k) by ring, ← hk,
        show t - ((q t).1 + u * (t - (q t).1)) = (1 - u) * (t - (q t).1) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.2 hu.2), abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.1])).trans_lt (hq1 t)
    obtain ⟨x, hx, hqx⟩ := hqmark i k t (ht.trans (by linarith))
    simp [seg, hqx, hnmark i k t ht.le] at hre
    nlinarith [hu.1, hu.2]
  let Φ : ℝ → ℝ → N := fun ρ t =>
    if ρ ≤ 1 / 2 then G ((2 * ρ * ρ₀) • turnPoint t) else Ψ (seg (2 * ρ - 1) t)
  have hΦper : ∀ ρ t (k : ℤ), Φ ρ (t + k) = Φ ρ t := fun ρ t k => by
    have hp : Periodic (Φ ρ) 1 := fun t => by
      simp only [Φ]
      split_ifs
      · rw [show turnPoint (t + 1) = turnPoint t from turnPoint_eq_iff.2 ⟨1, by simp⟩]
      · simp only [seg, hqper, hnper t]
        rw [show (q t).1 + 1 + (2 * ρ - 1) * (t + 1 - ((q t).1 + 1)) =
          (q t).1 + (2 * ρ - 1) * (t - (q t).1) + 1 by ring]
        exact hΨper _ _
    simpa using hp.int_mul k t
  let G' : ℂ → N := fun z => Φ ‖z‖ (turnAngle z)
  have hG'polar : ∀ ρ t : ℝ, 0 ≤ ρ → G' (ρ • turnPoint t) = Φ ρ t := fun ρ t hρ => by
    rcases hρ.eq_or_lt with rfl | hρ'
    · simp [G', Φ]
    · obtain ⟨k, hk⟩ := turnAngle_smul_turnPoint hρ' t
      simp only [G', hk, hΦper, norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg hρ]
  refine ⟨Ψ, n, G', ε, e / 4, hε, hεd, by linarith, by linarith, hΨper, hΨ0, hΨd, hΨi, hn, hnper,
    hn1,
    fun t ζ hζ h => ?_, fun i t ht => ?_, ?_, fun t => ?_, fun z hz => ?_⟩
  · obtain ⟨i, k, hk, hre⟩ := hΨX t (ζ * n t) (by rwa [norm_mul, hn1, mul_one]) h
    rw [hnmark i k t (by simp [hk]; linarith), mul_one] at hre
    exact hre.le
  · have ht' : |t - (0 : ℤ) - a i| < e / 4 := by
      rw [Int.cast_zero, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hnmark i 0 t ht'.le, fun x hx => ?_⟩
    simpa using hΨθ i 0 t x (ht'.trans (by linarith)) (abs_lt.2 hx)
  · refine continuousOn_closedBall_of_polar (ContinuousOn.congr (f := fun p => Φ p.1 p.2) ?_
      fun p hp => hG'polar p.1 p.2 hp.1.1)
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have hp' := frontier_le_subset_eq continuous_fst continuous_const hp.2
      simp only [mem_ofPred_eq] at hp'
      simp only [hp', seg]
      norm_num
      exact (hqγ p.2).symm
    · refine hG.comp (((continuous_const.mul continuous_fst).mul continuous_const).smul
        (contDiff_turnPoint.continuous.comp continuous_snd)).continuousOn fun p hp => ?_
      have hp2 : p.1 ≤ 1 / 2 := closure_minimal (fun x hx => hx)
        (isClosed_le continuous_fst continuous_const) hp.2
      exact hball ⟨by nlinarith [hp.1.1.1], by nlinarith [hp.1.1.1]⟩ p.2
    · intro p hp
      have hp2 : 1 / 2 ≤ p.1 := closure_minimal (fun x hx => le_of_lt (not_le.1 hx))
        (isClosed_le continuous_const continuous_fst) hp.2
      have hs : Continuous fun p : ℝ × ℝ => seg (2 * p.1 - 1) p.2 := by
        have := hn.continuous
        fun_prop
      exact ((hΨd _ (hseg1 ⟨by linarith, by linarith [hp.1.1.2]⟩ p.2)).contMDiffAt.continuousAt.comp
        (f := fun p : ℝ × ℝ => seg (2 * p.1 - 1) p.2) (x := p) hs.continuousAt).continuousWithinAt
  · have h := hG'polar 1 t zero_le_one
    rw [one_smul] at h
    rw [h]
    norm_num [Φ, seg]
  · have hz1 := mem_closedBall_zero_iff.1 hz
    change Φ _ _ ∉ _
    simp only [Φ]
    split_ifs with h2
    · have hy : ‖(2 * ‖z‖ * ρ₀) • turnPoint (turnAngle z)‖ < 1 := by
        rw [norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg (by positivity)]
        nlinarith [norm_nonneg z]
      rintro (hX | ⟨t, ht⟩)
      · exact hGX _ (ball_subset_closedBall (mem_ball_zero_iff.2 hy)) hX
      · exact hGg _ (mem_ball_zero_iff.2 hy) ⟨t, (hΨ0 t).symm.trans ht⟩
    · have hu : 2 * ‖z‖ - 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [not_le.1 h2], by linarith⟩
      rintro (hX | ⟨t, ht⟩)
      · exact hsegX hu _ hX
      · exact hseg0 hu _ (hΨi t _ 0 _ (by simp) (hseg1 hu _) ht).1.symm

end Canon.Smoothing

end
