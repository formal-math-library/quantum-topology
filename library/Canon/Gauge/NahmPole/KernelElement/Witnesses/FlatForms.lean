/-
Closed and coclosed one-forms on the flat ball in the charts of an atlas.
-/
import Canon.Gauge.NahmPole.EdgeSobolev.Sanity
import Canon.Gauge.NahmPole.KernelElement.Witnesses.EuclideanBall
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Pairs of one-forms on the flat ball

## Main definitions and results

* `KapustinWitten.BallModel.dxZero`: the components of `(dx⁰, 0)` in the charts of an atlas.
* `KapustinWitten.BallModel.memLp_dxZero_iff`: `y^{-λ} dx⁰` is square integrable for `λ < 1/2` only.
* `KapustinWitten.BallModel.exists_bump`: a bump times `dx⁰` in one chart.
* `KapustinWitten.BallModel.halfSquarePair`: the components of `(x⁰ dx⁰, 0)`, closed and of
  divergence one.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff Bundle Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.BallModel

open EdgeSobolevSanity

/-- The Lie algebra of all reals is everything. -/
theorem mem_fieldValues_top (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    p ∈ fieldValues (⊤ : Submonoid ℝ) := fun _ =>
  ⟨Submodule.subset_span (Gauge.mem_lieAlgebra_top _),
    Submodule.subset_span (Gauge.mem_lieAlgebra_top _)⟩

/-- A bump times `dx⁰` in one chart, zero in the others: continuously differentiable, square
integrable for every weight, and following the rule of change. -/
theorem exists_bump (lam : ℝ) :
    ∃ (𝒲 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (b : Coord → ℝ)
      (ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)) (e₀ : Fin 𝒲.size),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ 𝒲.region e₀ ∧ (∃ z₀, b z₀ ≠ 0) ∧
      ψ e₀ = (fun z => b z • ((Pi.single 0 1, 0) : (Fin 4 → ℝ) × (Fin 4 → ℝ))) ∧
      (∀ e, ContDiffOn ℝ 1 (ψ e) (𝒲.region e)) ∧
      (∀ e, MemLp (fun z => z 3 ^ (-lam) • ψ e z) 2 (volume.restrict (𝒲.region e))) ∧
      ∀ e d, ∀ᵐ z ∂volume.restrict (𝒲.region e), param (𝒲.chart e) z ∈ 𝒲.core d → ∀ μ,
        (ψ e z).1 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).1 ν) ∧
        (ψ e z).2 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).2 ν) := by
  have := nonempty_ball
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, hb, hbc, hbs, hbd, z₀, hb₀⟩ :=
    exists_chartCover_bump (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)
  set 𝒲 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4) :=
    ⟨n + 1, φ, i, O, h1, h2, h3, h4, h5, h6⟩
  set ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    fun e z => if e = (0 : Fin (n + 1)) then b z • (Pi.single 0 1, 0) else 0 with hψ
  have hC : ∀ e, ContDiffOn ℝ 1 (ψ e) (𝒲.region e) := fun e => by
    simp only [hψ]
    split_ifs
    · exact ((hb.of_le (by simp)).smul contDiff_const).contDiffOn
    · exact contDiffOn_const
  have hM : ∀ e, MemLp (fun z => z 3 ^ (-lam) • ψ e z) 2 (volume.restrict (𝒲.region e)) := by
    intro e
    simp only [hψ]
    split_ifs with he
    · have hsupp : ∀ z ∉ tsupport b,
          z 3 ^ (-lam) • b z • ((Pi.single 0 1, 0) : (Fin 4 → ℝ) × (Fin 4 → ℝ)) = 0 :=
        fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
      refine (Continuous.memLp_of_hasCompactSupport ?_
        (HasCompactSupport.intro hbc hsupp)).restrict _
      refine continuous_of_tsupport fun z hz => ?_
      have hzb : z ∈ tsupport b := closure_minimal
        (fun w (hw : _ ≠ _) => by_contra fun hw' => hw (hsupp w hw')) (isClosed_tsupport b) hz
      exact ((continuous_apply 3).continuousAt.rpow_const (Or.inl (hbs hzb).2.ne')).smul
        (hb.continuous.continuousAt.smul continuousAt_const)
    · simp
  have hch : ∀ e d, ∀ᵐ z ∂volume.restrict (𝒲.region e), param (𝒲.chart e) z ∈ 𝒲.core d → ∀ μ,
      (ψ e z).1 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).1 ν) ∧
      (ψ e z).2 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).2 ν) := by
    intro e d
    filter_upwards [ae_restrict_mem (𝒲.isOpen_region e).measurableSet] with z hz hd μ
    by_cases hed : e = d
    · subst hed
      have hev : 𝒲.change e e =ᶠ[𝓝 z] id := by
        filter_upwards [(𝒲.isOpen_region e).mem_nhds hz] with v hv using coords_param hv.1.1
      have hc : ∀ X : ℝ, 𝒲.carry e e z X = X := fun X => by
        change (1 : ℝ) * X * 1 = X
        simp
      rw [hev.eq_of_nhds]
      simp [Atlas.jacobian, hev.fderiv_eq, hc, Pi.single_apply]
    · have he0 : ψ e z = 0 := by
        simp only [hψ]
        split_ifs with he
        · subst he
          simp [image_eq_zero_of_notMem_tsupport fun h => hbd d (Ne.symm hed) z h hd]
        · rfl
      have hd0 : ψ d (𝒲.change e d z) = 0 := by
        simp only [hψ]
        split_ifs with hd'
        · subst hd'
          have hb0 : b (𝒲.change e (0 : Fin (n + 1)) z) = 0 :=
            image_eq_zero_of_notMem_tsupport fun h => hbd e hed _ h (by
              have := 𝒲.param_change ⟨hz, hd⟩
              show param (𝒲.chart _) _ ∈ 𝒲.core e
              rw [this]
              exact hz.1.2)
          simp [hb0]
        · rfl
      simp [he0, hd0, Atlas.carry_zero]
  exact ⟨𝒲, b, ψ, (0 : Fin (n + 1)), hb, hbc, hbs, ⟨z₀, by rw [hb₀]; exact one_ne_zero⟩,
    funext fun z => if_pos rfl, hC, hM, hch⟩

variable {G : Submonoid ℝ} (lam : ℝ) (𝒱 : Atlas (bundle G) (Manifold.ClosedBall.orientation 4))

/-- The pair `(dx⁰, 0)` of the ball. -/
def dxZero (e : Fin 𝒱.size) (z : Coord) : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (fun μ => ambientDeriv (𝒱.chart e) z μ 0, 0)

theorem contDiffOn_dxZero (e : Fin 𝒱.size) : ContDiffOn ℝ 1 (dxZero 𝒱 e) (𝒱.region e) := by
  refine ContDiffOn.prodMk (contDiffOn_pi.2 fun μ => ?_) contDiffOn_const
  have h := (((contDiffOn_ambient (𝒱.isOrientedChart e).1).fderivWithin (m := 1)
    (uniqueDiffOn_domain _) (by norm_cast)).clm_apply
      (contDiffOn_const (c := (Pi.single μ 1 : Coord))))
  exact ((contDiffOn_pi.1 h 0).congr fun z hz =>
    ambientDeriv_eq (𝒱.isOrientedChart e).1 hz μ 0).mono fun z hz => hz.1.1

/-- On the interior `(dx⁰, 0)` solves the equation at zero fields. -/
theorem linearization_dxZero {e : Fin 𝒱.size} {z : Coord} (hz : z ∈ 𝒱.region e) :
    linearization euclideanMetric (zeroFields G) (𝒱.chart e) (𝒱.triv e) z
      (jet (fun v => (dxZero 𝒱 e v).1) z, jet (fun v => (dxZero 𝒱 e v).2) z) = 0 := by
  have h := fun μ ν => ambientDeriv_closed_coclosed (𝒱.isOrientedChart e) hz.1.1 hz.2 μ ν 0
  have hcl := (h 0 0).2
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · simp [linearization, jetLinearization, connectionIn_higgsIn_zeroFields, starTwo, jet, dxZero,
      (h μ ν).1]
  · simp [linearization, jetLinearization, connectionIn_higgsIn_zeroFields, divergence, jet, dxZero]
  · simp [linearization, jetLinearization, connectionIn_higgsIn_zeroFields, divergence, jet, dxZero]
    linarith

/-- `(dx⁰, 0)` follows the rule of change. -/
theorem dxZero_change (e d : Fin 𝒱.size) {z : Coord} (hz : z ∈ 𝒱.region e)
    (hd : param (𝒱.chart e) z ∈ 𝒱.core d) (μ : Fin 4) :
    (dxZero 𝒱 e z).1 μ =
        ∑ ν, 𝒱.jacobian e d z μ ν • 𝒱.carry e d z ((dxZero 𝒱 d (𝒱.change e d z)).1 ν) ∧
      (dxZero 𝒱 e z).2 μ =
        ∑ ν, 𝒱.jacobian e d z μ ν • 𝒱.carry e d z ((dxZero 𝒱 d (𝒱.change e d z)).2 ν) := by
  refine ⟨?_, by simp [dxZero, Atlas.carry_zero]⟩
  have hc : ∀ X : ℝ, 𝒱.carry e d z X = X := fun X => by
    change (1 : ℝ) * X * 1 = X
    simp
  have hO : domain (𝒱.chart e) ∩ param (𝒱.chart e) ⁻¹' (𝒱.chart d).source ∈ 𝓝 z :=
    mem_of_superset ((𝒱.isOpen_overlap e d).mem_nhds ⟨hz, hd⟩) fun w hw =>
      ⟨hw.1.1.1, 𝒱.mem_source_of_mem_core hw.2⟩
  have h := frame_eq_sum (𝒱.isOrientedChart e).1 (𝒱.isOrientedChart d).1 hz.1.1
    (𝒱.mem_source_of_mem_core hd) μ
  rw [fderivWithin_of_mem_nhds hO] at h
  have hp : param (𝒱.chart d) (𝒱.change e d z) = param (𝒱.chart e) z :=
    param_coords (𝒱.mem_source_of_mem_core hd)
  have h' := (congrArg (valDeriv (param (𝒱.chart e) z)) h).trans
    ((map_sum (valDeriv (param (𝒱.chart e) z)) _ _).trans
      (Finset.sum_congr rfl fun ν _ => (valDeriv (param (𝒱.chart e) z)).map_smul _ _))
  simp only [dxZero, hc, ambientDeriv, hp]
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h').trans ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun ν _ => rfl

/-- A power of `y` is integrable near a boundary point exactly above `-1`. -/
theorem integrableOn_rpow_box_iff (s : ℝ) (x : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : Coord => z 3 ^ s) (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 3 ⁻¹'
      (Ioo 0 r ×ˢ Metric.ball x r)) ↔ -1 < s := by
  rw [← intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 3
  have hB : volume (Metric.ball x r) < ⊤ := measure_ball_lt_top
  have h1 : IntegrableOn (fun z : Coord => z 3 ^ s) (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 3 ⁻¹'
      (Ioo 0 r ×ˢ Metric.ball x r)) ↔
      IntegrableOn (fun p : ℝ × (Fin 3 → ℝ) => p.1 ^ s) (Ioo 0 r ×ˢ Metric.ball x r)
        (volume.prod volume) :=
    (he.integrableOn_comp_preimage
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).measurableEmbedding
      (f := fun p : ℝ × (Fin 3 → ℝ) => p.1 ^ s))
  rw [h1, IntegrableOn, ← Measure.prod_restrict]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : (ae (volume.restrict (Metric.ball x r))).NeBot := ae_neBot.2 fun h0 =>
      (Metric.measure_ball_pos volume x hr).ne' (Measure.restrict_eq_zero.1 h0)
    exact h.prod_left_ae.exists.choose_spec
  · have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
      isFiniteMeasure_restrict.2 hB.ne
    exact h.comp_fst _

/-- `y^{-λ} dx⁰` is square integrable exactly for `λ < 1/2`. -/
theorem memLp_dxZero_iff :
    (∀ e, MemLp (fun z => z 3 ^ (-lam) • dxZero 𝒱 e z) 2 (volume.restrict (𝒱.region e))) ↔
      lam < 1 / 2 := by
  have hJ : ∀ e μ, ContinuousOn (fun z => ambientDeriv (𝒱.chart e) z μ 0)
      (domain (𝒱.chart e)) := fun e μ =>
    (continuousOn_pi.1 (((contDiffOn_ambient (𝒱.isOrientedChart e).1).continuousOn_fderivWithin
      (uniqueDiffOn_domain _) (by simp)).clm_apply
        (continuousOn_const (c := (Pi.single μ 1 : Coord)))) 0).congr fun z hz =>
      ambientDeriv_eq (𝒱.isOrientedChart e).1 hz μ 0
  constructor
  · intro h
    let x : Ball := Manifold.ClosedBall.mk (EuclideanSpace.single 0 1) (by simp)
    obtain ⟨e, he⟩ := 𝒱.exists_mem_core x
    have hxs := 𝒱.mem_source_of_mem_core he
    set z₀ := coords (𝒱.chart e) x with hz₀
    have hdom : z₀ ∈ domain (𝒱.chart e) := coords_mem_domain hxs
    have h0 : z₀ 3 = 0 := by
      refine le_antisymm (not_lt.1 fun hp => ?_) (nonneg_of_mem_domain hdom)
      have hi := (param_mem_interior_iff (𝒱.isOrientedChart e).1 hdom).2 hp
      rw [hz₀, param_coords hxs, Manifold.ClosedBall.interior_eq] at hi
      simp [x, Manifold.ClosedBall.val_mk] at hi
    obtain ⟨μ, hμ⟩ : ∃ μ, ambientDeriv (𝒱.chart e) z₀ μ 0 ≠ 0 := by
      by_contra! hall
      exact det_ambientDeriv_ne_zero (𝒱.isOrientedChart e) hdom
        (Matrix.det_eq_zero_of_column_eq_zero 0 hall)
    set m := |ambientDeriv (𝒱.chart e) z₀ μ 0| / 2 with hm
    have hm0 : 0 < m := half_pos (abs_pos.2 hμ)
    have hS : domain (𝒱.chart e) ∩ param (𝒱.chart e) ⁻¹' 𝒱.core e ∩
        {z | m < |ambientDeriv (𝒱.chart e) z μ 0|} ∈ 𝓝[domain (𝒱.chart e)] z₀ := by
      have hc : ContinuousWithinAt (param (𝒱.chart e)) (domain (𝒱.chart e)) z₀ :=
        (contMDiffOn_param (𝒱.isOrientedChart e).1).continuousOn z₀ hdom
      refine inter_mem (inter_mem self_mem_nhdsWithin (hc.preimage_mem_nhdsWithin
        ((𝒱.isOpen_core e).mem_nhds ?_))) (((hJ e μ z₀ hdom).abs).preimage_mem_nhdsWithin
          (Ioi_mem_nhds (half_lt_self (abs_pos.2 hμ))))
      rw [param_coords hxs]
      exact he
    obtain ⟨U, hU, hUd⟩ := exists_isOpen_domain_eq (𝒱.chart e)
    obtain ⟨V, hV, hVS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hS
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1
      (inter_mem hV (hU.mem_nhds (hUd ▸ hdom : z₀ ∈ U ∩ _).1))
    set B := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3 ⁻¹'
      (Ioo 0 r ×ˢ Metric.ball (Fin.init z₀) r) with hB
    have hBS : B ⊆ 𝒱.region e ∩ {z | m < |ambientDeriv (𝒱.chart e) z μ 0|} := by
      intro z hz
      have hz3 : 0 < z 3 ∧ z 3 < r := hz.1
      have hball : z ∈ Metric.ball z₀ r := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        refine Fin.lastCases ?_ fun i => ?_
        · change dist (z 3) (z₀ 3) < r
          rw [h0, dist_zero_right, Real.norm_of_nonneg hz3.1.le]
          exact hz3.2
        · have := (dist_pi_lt_iff hr).1 (Metric.mem_ball.1 hz.2) i
          fin_cases i <;> exact this
      have hzd : z ∈ domain (𝒱.chart e) := hUd.symm ▸ ⟨(hrV hball).2, hz3.1.le⟩
      have := hVS ⟨(hrV hball).1, hzd⟩
      exact ⟨⟨this.1, hz3.1⟩, this.2⟩
    have hBm : MeasurableSet B :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).measurable
        (measurableSet_Ioo.prod measurableSet_ball)
    have h2 : Integrable (fun z => ‖z 3 ^ (-lam) • dxZero 𝒱 e z‖ ^ (2 : ℕ))
        (volume.restrict B) :=
      ((h e).mono_measure (Measure.restrict_mono (hBS.trans inter_subset_left) le_rfl)
        ).integrable_norm_pow two_ne_zero
    have h3 : IntegrableOn (fun z : Coord => z 3 ^ (-lam * 2)) B := by
      refine Integrable.mono' (h2.const_mul (m ^ 2)⁻¹)
        (((measurable_pi_apply 3).pow_const _).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hBm] with z hz
      have hy : 0 < z 3 := hz.1.1
      have hle : m ≤ ‖dxZero 𝒱 e z‖ :=
        (hBS hz).2.le.trans ((norm_le_pi_norm (dxZero 𝒱 e z).1 μ).trans (norm_fst_le _))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _), norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hy.le _), mul_pow, ← Real.rpow_natCast (z 3 ^ (-lam)),
        ← Real.rpow_mul hy.le]
      rw [← mul_assoc, mul_comm (m ^ 2)⁻¹, mul_assoc]
      refine le_mul_of_one_le_right (Real.rpow_nonneg hy.le _) ?_
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hm0.le hle 2
    have := (integrableOn_rpow_box_iff _ _ hr).1 h3
    linarith
  · intro hl e
    set K := coords (𝒱.chart e) '' closure (𝒱.core e)
    have hK : IsCompact K := (𝒱.isCompact_closure_core e).image_of_continuousOn
      ((contMDiffOn_coords (𝒱.isOrientedChart e).1).continuousOn.mono (𝒱.closure_core_subset e))
    have hKd : K ⊆ domain (𝒱.chart e) := by
      rintro _ ⟨x, hx, rfl⟩
      exact coords_mem_domain (𝒱.closure_core_subset e hx)
    have hRK : 𝒱.region e ⊆ K := fun z hz =>
      ⟨param (𝒱.chart e) z, subset_closure hz.1.2, coords_param hz.1.1⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (f := fun z => dxZero 𝒱 e z)
      (((continuousOn_pi.2 (hJ e)).mono hKd).prodMk continuousOn_const)
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : Coord)
    set B := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3 ⁻¹'
      (Ioo 0 R ×ˢ Metric.ball (0 : Fin 3 → ℝ) R)
    have hRB : 𝒱.region e ⊆ B := fun z hz => by
      have hzR := (dist_pi_lt_iff hR).1 (Metric.mem_ball.1 (hKR (hRK hz)))
      refine ⟨⟨hz.2, (le_abs_self _).trans_lt (by simpa using hzR 3)⟩,
        Metric.mem_ball.2 ((dist_pi_lt_iff hR).2 fun i => ?_)⟩
      exact hzR (Fin.succAbove 3 i)
    have hmeas : AEStronglyMeasurable (fun z => z 3 ^ (-lam) • dxZero 𝒱 e z)
        (volume.restrict (𝒱.region e)) :=
      (((continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl hz.2.ne').smul
        (contDiffOn_dxZero 𝒱 e).continuousOn).aestronglyMeasurable
          (𝒱.isOpen_region e).measurableSet
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 (Integrable.mono'
      ((((integrableOn_rpow_box_iff (-lam * 2) 0 hR).2 (by linarith)).mono_set hRB).const_mul
        (C ^ 2))
      (hmeas.norm.pow 2) ?_)
    filter_upwards [ae_restrict_mem (𝒱.isOpen_region e).measurableSet] with z hz
    have hy : 0 < z 3 := hz.2
    rw [norm_pow, norm_norm, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _), mul_pow,
      ← Real.rpow_natCast (z 3 ^ (-lam)), ← Real.rpow_mul hy.le, mul_comm (C ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC z (hRK hz)) 2)
      (Real.rpow_nonneg hy.le _)

/-- The pair `(x⁰ dx⁰, 0)` of the ball. -/
def halfSquarePair (e : Fin 𝒱.size) (z : Coord) : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  ambient (𝒱.chart e) z 0 • dxZero 𝒱 e z

theorem contDiffOn_halfSquarePair (e : Fin 𝒱.size) :
    ContDiffOn ℝ 1 (halfSquarePair 𝒱 e) (𝒱.region e) :=
  ((((contDiffOn_pi.1 (contDiffOn_ambient (𝒱.isOrientedChart e).1)) 0).of_le (by norm_cast)).mono
    fun _ hz => hz.1.1).smul (contDiffOn_dxZero 𝒱 e)

/-- At zero fields `L (x⁰ dx⁰, 0) = (0, 0, -1)`: only the gauge fixing component is not zero. -/
theorem linearization_halfSquarePair {e : Fin 𝒱.size} {z : Coord} (hz : z ∈ 𝒱.region e) :
    linearization euclideanMetric (zeroFields G) (𝒱.chart e) (𝒱.triv e) z
      (jet (fun v => (halfSquarePair 𝒱 e v).1) z, jet (fun v => (halfSquarePair 𝒱 e v).2) z) =
      (0, 0, -1) := by
  have hφ := 𝒱.isOrientedChart e
  set φ := 𝒱.chart e
  have hev := ambientDeriv_eventuallyEq hφ.1 hz.1.1 hz.2
  have hdom : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz.1.1, hz.2⟩) inter_subset_left
  have hA : DifferentiableAt ℝ (ambient φ) z :=
    ((contDiffOn_ambient hφ.1).contDiffAt hdom).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (fun w => ambient φ w 0) z := differentiableAt_pi.1 hA 0
  have hJ : ∀ ν, DifferentiableAt ℝ (fun w => ambientDeriv φ w ν 0) z := fun ν =>
    (differentiableAt_jacobianOf (((contDiffOn_ambient hφ.1).contDiffAt hdom).of_le
      (by norm_cast)) ν 0).congr_of_eventuallyEq (hev.mono fun w hw => congrFun (congrFun hw ν) 0)
  have hfd : ∀ μ, fderiv ℝ (fun w => ambient φ w 0) z (Pi.single μ 1) = ambientDeriv φ z μ 0 :=
    fun μ => by
      rw [hev.self_of_nhds, jacobianOf,
        (hasFDerivAt_pi'.1 hA.hasFDerivAt 0).fderiv]
      rfl
  have hd : ∀ ν μ, fderiv ℝ (fun w => ambient φ w 0 * ambientDeriv φ w ν 0) z (Pi.single μ 1) =
      ambientDeriv φ z μ 0 * ambientDeriv φ z ν 0 +
        ambient φ z 0 * fderiv ℝ (fun w => ambientDeriv φ w ν 0) z (Pi.single μ 1) := fun ν μ => by
    rw [fderiv_fun_mul hf (hJ ν)]
    simp [← hfd]
    ring
  have h := fun μ ν => ambientDeriv_closed_coclosed hφ hz.1.1 hz.2 μ ν 0
  have hcl := (h 0 0).2
  have hone : ∑ m, ∑ n, (gram euclideanMetric φ z)⁻¹ m n *
      (ambientDeriv φ z m 0 * ambientDeriv φ z n 0) = 1 := by
    set J := ambientDeriv φ z
    have hu : IsUnit J.det := isUnit_iff_ne_zero.2 (det_ambientDeriv_ne_zero hφ hz.1.1)
    have hinv : Jᵀ * (gram euclideanMetric φ z)⁻¹ * J = 1 := by
      rw [gram_euclideanMetric, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_transpose _ hu), Matrix.one_mul,
        Matrix.nonsing_inv_mul _ hu]
    have h00 : (Jᵀ * (gram euclideanMetric φ z)⁻¹ * J) 0 0 = 1 := by rw [hinv, Matrix.one_apply_eq]
    rw [← h00]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · simp [linearization, jetLinearization, connectionIn_higgsIn_zeroFields, starTwo, jet,
      halfSquarePair, dxZero, φ, hd, (h μ ν).1]
    ring
  · simp [linearization, jetLinearization, connectionIn_higgsIn_zeroFields, divergence, jet,
      halfSquarePair, dxZero, φ]
  · have e1 : ∑ n, divCoeff (gram euclideanMetric φ) (domain φ) z n *
        (ambient φ z 0 * ambientDeriv φ z n 0) + ∑ m, ∑ n, (gram euclideanMetric φ z)⁻¹ m n *
          (ambientDeriv φ z m 0 * ambientDeriv φ z n 0 + ambient φ z 0 *
            fderiv ℝ (fun w => ambientDeriv φ w n 0) z (Pi.single m 1)) = 1 := by
      simp only [mul_add, Finset.sum_add_distrib, hone, mul_left_comm _ (ambient φ z 0),
        ← Finset.mul_sum]
      linear_combination (ambient φ z 0) * hcl
    simp [linearization, jetLinearization, connectionIn_higgsIn_zeroFields, divergence, jet,
      halfSquarePair, dxZero, φ, hd]
    linarith

/-- `(x⁰ dx⁰, 0)` follows the rule of change. -/
theorem halfSquarePair_change (e d : Fin 𝒱.size) {z : Coord} (hz : z ∈ 𝒱.region e)
    (hd : param (𝒱.chart e) z ∈ 𝒱.core d) (μ : Fin 4) :
    (halfSquarePair 𝒱 e z).1 μ =
        ∑ ν, 𝒱.jacobian e d z μ ν • 𝒱.carry e d z ((halfSquarePair 𝒱 d (𝒱.change e d z)).1 ν) ∧
      (halfSquarePair 𝒱 e z).2 μ =
        ∑ ν, 𝒱.jacobian e d z μ ν • 𝒱.carry e d z ((halfSquarePair 𝒱 d (𝒱.change e d z)).2 ν) := by
  have hp : ambient (𝒱.chart d) (𝒱.change e d z) 0 = ambient (𝒱.chart e) z 0 := by
    unfold ambient
    rw [show param (𝒱.chart d) (𝒱.change e d z) = param (𝒱.chart e) z from
      param_coords (𝒱.mem_source_of_mem_core hd)]
  obtain ⟨h1, h2⟩ := dxZero_change 𝒱 e d hz hd μ
  simp only [halfSquarePair, hp, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Atlas.carry_smul,
    h1, h2, Finset.smul_sum]
  exact ⟨Finset.sum_congr rfl fun _ _ => smul_comm _ _ _,
    Finset.sum_congr rfl fun _ _ => smul_comm _ _ _⟩

/-- `x⁰ dx⁰` is square integrable. -/
theorem memLp_halfSquarePair (e : Fin 𝒱.size) :
    MemLp (fun z => z 3 ^ (-(0 : ℝ)) • halfSquarePair 𝒱 e z) 2
      (volume.restrict (𝒱.region e)) := by
  have h := (memLp_dxZero_iff 0 𝒱).2 (by norm_num) e
  refine MemLp.of_le h ?_ ((ae_restrict_mem (𝒱.isOpen_region e).measurableSet).mono fun z hz => ?_)
  · exact (((continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl hz.2.ne').smul
      (contDiffOn_halfSquarePair 𝒱 e).continuousOn).aestronglyMeasurable
        (𝒱.isOpen_region e).measurableSet
  · have hb : |ambient (𝒱.chart e) z 0| ≤ 1 := by
      have h0 := PiLp.norm_apply_le (Manifold.ClosedBall.val (param (𝒱.chart e) z)) 0
      exact h0.trans (Manifold.ClosedBall.norm_val_le _)
    simp only [halfSquarePair, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hb) (abs_nonneg _)

end KapustinWitten.BallModel

end
