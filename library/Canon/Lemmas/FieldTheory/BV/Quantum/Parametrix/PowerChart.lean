/-
Coordinates on a power of a manifold with a smooth positive density.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Periodization
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Density
import Canon.Lemmas.FieldTheory.BV.Power
import Canon.Lemmas.WittenVolume.TupleChart
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Coordinates on powers of a manifold

Near a point of `M^k` there are coordinates in the open cube, one block for each place, in which
the product of a smooth positive density has a smooth density.

## Main definitions

* `BVTheory.PowerChart`: the coordinates with what they satisfy.

## Main results

* `BVTheory.exists_powerChart`: they exist.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Filter Set EllipticTorus

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {k : ℕ}

/-- Coordinates near the point `x₀` of `M^k` inside `O`, with the density of `μ^k` in them. -/
structure PowerChart (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (μ : Measure M) (x₀ : Fin k → M) (O : Set (Fin k → M)) where
  /-- The coordinates of each place, extended to all of `M`. -/
  coord : Fin k → M → Fin n → ℝ
  /-- They are smooth. -/
  contMDiff_coord : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (coord i)
  /-- The inverse, extended to all of the coordinate space. -/
  param : (Fin k × Fin n → ℝ) → Fin k → M
  /-- It is smooth. -/
  contMDiff_param : ContMDiff 𝓘(ℝ, Fin k × Fin n → ℝ) (powModel n k) ∞ param
  /-- The values of the coordinates. -/
  domain : Set (Fin k × Fin n → ℝ)
  /-- They form an open set. -/
  isOpen_domain : IsOpen domain
  /-- It lies in the cube. -/
  domain_subset : domain ⊆ openCube (Fin k × Fin n)
  /-- The neighbourhood of the point. -/
  window : Set (Fin k → M)
  /-- It is open. -/
  isOpen_window : IsOpen window
  /-- It lies in the given set. -/
  window_subset : window ⊆ O
  /-- It contains the point. -/
  mem_window : x₀ ∈ window
  /-- The coordinates take the neighbourhood into their values. -/
  mapsTo_window : ∀ x ∈ window, (fun p => coord p.1 (x p.1) p.2) ∈ domain
  /-- The inverse inverts them. -/
  param_coord : ∀ x ∈ window, param (fun p => coord p.1 (x p.1) p.2) = x
  /-- The inverse maps the values into the neighbourhood. -/
  mapsTo_domain : ∀ z ∈ domain, param z ∈ window
  /-- It is inverted by the coordinates. -/
  coord_param : ∀ z ∈ domain, (fun p : Fin k × Fin n => coord p.1 (param z p.1) p.2) = z
  /-- A cut-off function. -/
  cutoff : (Fin k → M) → ℝ
  /-- It is smooth. -/
  contMDiff_cutoff : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ cutoff
  /-- It has compact support. -/
  hasCompactSupport_cutoff : HasCompactSupport cutoff
  /-- It is one on the neighbourhood. -/
  cutoff_eq_one : ∀ x ∈ window, cutoff x = 1
  /-- Where it is not zero only the neighbourhood has its values of the coordinates. -/
  mem_of_cutoff_ne_zero : ∀ x, cutoff x ≠ 0 → (fun p => coord p.1 (x p.1) p.2) ∈ domain →
    x ∈ window
  /-- The density. -/
  density : (Fin k × Fin n → ℝ) → ℝ
  /-- It is smooth. -/
  contDiffOn_density : ContDiffOn ℝ ∞ density domain
  /-- It has no zero. -/
  density_ne_zero : ∀ z ∈ domain, density z ≠ 0
  /-- It is the density of the product measure. -/
  integral_eq : ∀ G : (Fin k → M) → ℝ, Continuous G → (∀ x ∉ window, G x = 0) →
    ∫ x, G x ∂(Measure.pi fun _ : Fin k => μ) = ∫ z in domain, density z * G (param z)
  /-- No combination of the coordinates of a place is critical at the point. -/
  mfderiv_coord_ne_zero : ∀ i, ∀ ξ : Fin n → ℝ, ξ ≠ 0 → ∀ c : ℝ,
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => ∑ l, ξ l * coord i y l + c) (x₀ i) ≠ 0

omit [MeasurableSpace M] in
/-- A combination of chart coordinates is not critical at the centre. -/
theorem mfderiv_ne_zero_of_chart [IsManifold (𝓡 n) ∞ M] {x₀ : M} {h : M → ℝ}
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) {ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {a : ℝ} (he : h ∘ (extChartAt (𝓡 n) x₀).symm =ᶠ[𝓝 (extChartAt (𝓡 n) x₀ x₀)] fun w => ℓ w + a) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) h x₀ ≠ 0 := by
  rw [((hh x₀).mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rw [he.fderiv_eq]
  intro h0
  rw [((ℓ.hasFDerivAt (x := extChartAt (𝓡 n) x₀ x₀)).add_const a).fderiv] at h0
  exact hℓ h0

variable (n k) in
/-- The model space of a power read in coordinates. -/
def blockEquiv : (Fin k × Fin n → ℝ) ≃L[ℝ] (Fin k → EuclideanSpace ℝ (Fin n)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z i => WithLp.toLp 2 fun l => z (i, l)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w p => w p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M]
  {μ : Measure M}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The integral against the product of a smooth positive density of a function zero outside a
product of chart sources, in the charts. -/
theorem exists_density_pow_chart (hμ : IsSmoothPositiveDensity n μ) (x₀ : Fin k → M) :
    ∃ ρ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (ρ i) (extChartAt (𝓡 n) (x₀ i)).target) ∧
      (∀ i, ∀ y ∈ (extChartAt (𝓡 n) (x₀ i)).target, 0 < ρ i y) ∧
      ∀ G : (Fin k → M) → ℝ, Continuous G →
        (∀ x, (∃ i, x i ∉ (extChartAt (𝓡 n) (x₀ i)).source) → G x = 0) →
          ∫ x, G x ∂(Measure.pi fun _ : Fin k => μ) =
            ∫ v in univ.pi fun i => (extChartAt (𝓡 n) (x₀ i)).target,
              (∏ i, ρ i (v i)) * G fun i => (extChartAt (𝓡 n) (x₀ i)).symm (v i) := by
  classical
  have := hμ.isLocallyFiniteMeasure
  choose ρ hρ hpos hmap using fun i => hμ (x₀ i)
  refine ⟨ρ, hρ, hpos, fun G hG h0 => ?_⟩
  have hT : ∀ i, MeasurableSet (extChartAt (𝓡 n) (x₀ i)).target := fun i =>
    (isOpen_extChartAt_target (x₀ i)).measurableSet
  let σ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ := fun i =>
    (extChartAt (𝓡 n) (x₀ i)).target.piecewise (ρ i) 0
  have hσ : ∀ i, Measurable (σ i) := fun i =>
    (hρ i).continuousOn.measurable_piecewise continuous_const.continuousOn (hT i)
  have hσ0 : ∀ i v, 0 ≤ σ i v := fun i v => by
    by_cases h : v ∈ (extChartAt (𝓡 n) (x₀ i)).target
    · simp only [σ, piecewise_eq_of_mem _ _ _ h, (hpos i v h).le]
    · simp only [σ, piecewise_eq_of_notMem _ _ _ h, Pi.zero_apply, le_refl]
  have hσeq : ∀ i, μ.restrict (extChartAt (𝓡 n) (x₀ i)).source =
      Measure.map (extChartAt (𝓡 n) (x₀ i)).symm
        ((volume.restrict (extChartAt (𝓡 n) (x₀ i)).target).withDensity
          fun y => ENNReal.ofReal (σ i y)) := fun i => by
    rw [hmap i, withDensity_congr_ae ((ae_restrict_mem (hT i)).mono fun y hy =>
      show ENNReal.ofReal (ρ i y) = ENNReal.ofReal (σ i y) by
        simp only [σ, piecewise_eq_of_mem _ _ _ hy])]
  have hsm : ∀ i, AEMeasurable (extChartAt (𝓡 n) (x₀ i)).symm
      ((volume.restrict (extChartAt (𝓡 n) (x₀ i)).target).withDensity
        fun y => ENNReal.ofReal (σ i y)) := fun i =>
    ((continuousOn_extChartAt_symm (x₀ i)).aemeasurable (hT i)).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have : ∀ i, SigmaFinite (Measure.map (extChartAt (𝓡 n) (x₀ i)).symm
      ((volume.restrict (extChartAt (𝓡 n) (x₀ i)).target).withDensity
        fun y => ENNReal.ofReal (σ i y))) := fun i => hσeq i ▸ inferInstance
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := univ.pi fun i => (extChartAt (𝓡 n) (x₀ i)).source) fun x hx => h0 x (by
        simpa [Set.mem_univ_pi] using hx),
    Measure.restrict_pi_pi]
  simp only [hσeq]
  have hmap' : AEMeasurable (fun (v : Fin k → EuclideanSpace ℝ (Fin n)) i =>
      (extChartAt (𝓡 n) (x₀ i)).symm (v i)) (Measure.pi fun i =>
        (volume.restrict (extChartAt (𝓡 n) (x₀ i)).target).withDensity
          fun y => ENNReal.ofReal (σ i y)) :=
    aemeasurable_pi_lambda _ fun i => (hsm i).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ i)
  rw [← Measure.pi_map_pi hsm, integral_map hmap' hG.aestronglyMeasurable,
    MeasureTheory.pi_withDensity _ fun i => (hσ i).ennreal_ofReal, ← Measure.restrict_pi_pi,
    ← volume_pi]
  have hm : Measurable fun v : Fin k → EuclideanSpace ℝ (Fin n) =>
      ∏ i, ENNReal.ofReal (σ i (v i)) :=
    Finset.measurable_prod _ fun i _ => (hσ i).ennreal_ofReal.comp (measurable_pi_apply i)
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun v =>
    ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi hT) fun v hv => ?_
  have e : ∀ i, (ENNReal.ofReal (σ i (v i))).toReal = ρ i (v i) := fun i => by
    rw [ENNReal.toReal_ofReal (hσ0 i _)]
    simp only [σ, piecewise_eq_of_mem _ _ _ (hv i (mem_univ i))]
  simp only [ENNReal.toReal_prod, e, smul_eq_mul]

/-- Coordinates exist near every point. -/
theorem exists_powerChart (hμ : IsSmoothPositiveDensity n μ) {O : Set (Fin k → M)}
    (hO : IsOpen O) {x₀ : Fin k → M} (hx₀ : x₀ ∈ O) : Nonempty (PowerChart n μ x₀ O) := by
  classical
  obtain ⟨ρ, hρ, hρpos, hint⟩ := exists_density_pow_chart hμ x₀
  set φ := fun i => extChartAt (𝓡 n) (x₀ i) with hφ
  set w : Fin k → EuclideanSpace ℝ (Fin n) := fun i => φ i (x₀ i) with hw
  set T := univ.pi fun i => (φ i).target with hT
  have hTo : IsOpen T := isOpen_set_pi finite_univ fun i _ => isOpen_extChartAt_target (x₀ i)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hTo w fun i _ => mem_extChartAt_target (x₀ i)
  set r := min R (1 / 2) with hrdef
  have hr : 0 < r := lt_min hR (by norm_num)
  have hrT : Metric.ball w r ⊆ T := (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  -- the global inverse
  obtain ⟨b, hbi, hbo⟩ : ∃ b : ContDiffBump w, b.rIn = r / 4 ∧ b.rOut = r / 2 :=
    ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, rfl, rfl⟩
  let q : (Fin k → EuclideanSpace ℝ (Fin n)) → Fin k → EuclideanSpace ℝ (Fin n) :=
    fun v => w + b v • (v - w)
  have hq : ∀ v, q v ∈ T := fun v => hrT <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg]
    rcases lt_or_ge ‖v - w‖ r with hz | hz
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hz
    · rw [b.zero_of_le_dist (by rw [dist_eq_norm, hbo]; linarith), zero_mul]
      exact hr
  have hqid : ∀ v, dist v w ≤ r / 4 → q v = v := fun v hv => by
    simp [q, b.one_of_mem_closedBall (by rw [hbi]; exact hv)]
  have hqs : ContDiff ℝ ∞ q :=
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  let g : (Fin k → EuclideanSpace ℝ (Fin n)) → Fin k → M := fun v i => (φ i).symm (q v i)
  have hg : ContMDiff 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) (powModel n k) ∞ g :=
    contMDiff_pow_iff.2 fun i => (contMDiffOn_extChartAt_symm (x₀ i)).comp_contMDiff
      ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) i).comp hqs).contMDiff
      fun v => hq v i (mem_univ i)
  have hgw : g w = x₀ := funext fun i => by
    show (φ i).symm (q w i) = x₀ i
    rw [hqid w (by rw [dist_self]; positivity)]
    exact (φ i).left_inv (mem_extChartAt_source (x₀ i))
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 (hO.preimage hg.continuous) w
    (show g w ∈ O by rwa [hgw])
  set s := min δ (r / 8) with hsdef
  have hs : 0 < s := lt_min hδ (by positivity)
  have hsr : s ≤ r / 8 := min_le_right _ _
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  have hsub : ∀ i t, t < r → Metric.closedBall (φ i (x₀ i)) t ∩ range (𝓡 n) ⊆ (φ i).target :=
    fun i t ht => inter_subset_left.trans fun v hv => by
      have := hrT (Metric.mem_ball.2 (show dist (Function.update w i v) w < r from
        (dist_pi_lt_iff hr).2 fun j => by
          rcases eq_or_ne j i with rfl | hj
          · simpa [hw] using (Metric.mem_closedBall.1 hv).trans_lt ht
          · simp [hj, hr]))
      simpa using this i (mem_univ i)
  let c : ∀ i, SmoothBumpFunction (𝓡 n) (x₀ i) := fun i =>
    ⟨⟨r / 8, r / 4, by positivity, by linarith⟩, hsub i _ (by linarith)⟩
  let c' : ∀ i, SmoothBumpFunction (𝓡 n) (x₀ i) := fun i =>
    ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, hsub i _ (by linarith)⟩
  have hsrc : ∀ i, (φ i).source = (chartAt (EuclideanSpace ℝ (Fin n)) (x₀ i)).source :=
    fun i => extChartAt_source _ _
  let coord : Fin k → M → Fin n → ℝ := fun i y l => (c' i y • φ i y) l - w i l + 1 / 2
  have hcoord : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (coord i) := fun i =>
    contMDiff_pi_space.2 fun l => (((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contMDiff.comp
      ((c' i).contMDiff_smul contMDiffOn_extChartAt)).sub contMDiff_const).add contMDiff_const
  -- the coordinates near the point
  let L := blockEquiv n k
  let z₀ : Fin k × Fin n → ℝ := fun _ => 1 / 2
  let Ψ : (Fin k × Fin n → ℝ) → Fin k → EuclideanSpace ℝ (Fin n) := fun z => w + L (z - z₀)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hΨa : ∀ z i l, Ψ z i l = w i l + (z (i, l) - 1 / 2) := fun z i l => rfl
  let W : Set (Fin k → M) :=
    univ.pi fun i => (φ i).source ∩ φ i ⁻¹' Metric.ball (w i) s
  have hW : ∀ x, x ∈ W ↔ ∀ i, x i ∈ (φ i).source ∧ dist (φ i (x i)) (w i) < s := fun x => by
    simp [W]
  have hcoordeq : ∀ i y, y ∈ (φ i).source → dist (φ i y) (w i) ≤ r / 4 →
      ∀ l, coord i y l = φ i y l - w i l + 1 / 2 := fun i y hy hd l => by
    have h1 : c' i y = 1 := (c' i).one_of_dist_le (hsrc i ▸ hy) hd
    simp [coord, h1]
  have hΨκ : ∀ x : Fin k → M, (∀ i, x i ∈ (φ i).source ∧ dist (φ i (x i)) (w i) ≤ r / 4) →
      Ψ (fun p => coord p.1 (x p.1) p.2) = fun i => φ i (x i) := fun x hx => funext fun i =>
    PiLp.ext fun l => by
      rw [hΨa]
      simp only [hcoordeq i (x i) (hx i).1 (hx i).2 l]
      ring
  have hU : ∀ v ∈ Metric.ball w s, q v = v ∧ ∀ i, v i ∈ (φ i).target ∧ dist (v i) (w i) < s :=
    fun v hv => ⟨hqid v (by linarith [Metric.mem_ball.1 hv]), fun i =>
      ⟨hrT (Metric.ball_subset_ball (by linarith) hv) i (mem_univ i),
        (dist_le_pi_dist v w i).trans_lt hv⟩⟩
  have hgW : ∀ v ∈ Metric.ball w s, g v ∈ W ∧ ∀ i, φ i (g v i) = v i := fun v hv => by
    obtain ⟨e, h⟩ := hU v hv
    have e' : ∀ i, φ i (g v i) = v i := fun i => by
      show φ i ((φ i).symm (q v i)) = v i
      rw [e, (φ i).right_inv (h i).1]
    exact ⟨(hW _).2 fun i => ⟨(φ i).map_target (by rw [e]; exact (h i).1),
      by rw [e' i]; exact (h i).2⟩, e'⟩
  -- the cut-off
  obtain ⟨hχ, -, hχs⟩ := prod_bump (n := n) (x := x₀) (fun i => ⇑(c i)) (fun i => (c i).contMDiff)
    fun i => (c i).eventuallyEq_one
  -- the density
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, C ≠ 0 ∧ ∀ f : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ,
      ∫ v, f v = C * ∫ z, f (Ψ z) := by
    have : (Measure.map L volume).IsAddHaarMeasure := L.isAddHaarMeasure_map volume
    have e := Measure.isAddLeftInvariant_eq_smul (volume : Measure (Fin k → EuclideanSpace ℝ (Fin n)))
      (Measure.map L volume)
    set t := Measure.addHaarScalarFactor (volume : Measure (Fin k → EuclideanSpace ℝ (Fin n)))
      (Measure.map L volume)
    refine ⟨t, NNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
      fun f => ?_⟩
    calc ∫ v, f v = ∫ v, f (w + v) := (integral_add_left_eq_self f w).symm
      _ = (t : ℝ) * ∫ v, f (w + v) ∂(Measure.map L volume) := by
        conv_lhs => rw [e]
        rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
      _ = (t : ℝ) * ∫ z, f (w + L z) :=
        congrArg _ (integral_map_equiv L.toHomeomorph.toMeasurableEquiv fun v => f (w + v))
      _ = (t : ℝ) * ∫ z, f (Ψ z) :=
        congrArg _ (integral_sub_right_eq_self (fun z => f (w + L z)) z₀).symm
  refine ⟨{
    coord := coord
    contMDiff_coord := hcoord
    param := g ∘ Ψ
    contMDiff_param := hg.comp hΨ.contMDiff
    domain := Ψ ⁻¹' Metric.ball w s
    isOpen_domain := Metric.isOpen_ball.preimage hΨ.continuous
    domain_subset := fun z hz p _ => ?_
    window := W
    isOpen_window := isOpen_set_pi finite_univ fun i _ =>
      isOpen_extChartAt_preimage' (x₀ i) Metric.isOpen_ball
    window_subset := fun x hx => ?_
    mem_window := (hW _).2 fun i => ⟨mem_extChartAt_source (x₀ i), by simp [hw, hs]⟩
    mapsTo_window := fun x hx => ?_
    param_coord := fun x hx => ?_
    mapsTo_domain := fun z hz => (hgW _ hz).1
    coord_param := fun z hz => ?_
    cutoff := fun x => ∏ i, c i (x i)
    contMDiff_cutoff := hχ
    hasCompactSupport_cutoff := (isCompact_univ_pi fun i => (c i).hasCompactSupport)
      |>.of_isClosed_subset (isClosed_tsupport _) hχs
    cutoff_eq_one := fun x hx => Finset.prod_eq_one fun i _ => ?_
    mem_of_cutoff_ne_zero := fun x hx hxU => ?_
    density := fun z => C * ∏ i, ρ i (Ψ z i)
    contDiffOn_density := ?_
    density_ne_zero := fun z hz => mul_ne_zero hC0
      (Finset.prod_ne_zero_iff.2 fun i _ => (hρpos i _ ((hU _ hz).2 i).1).ne')
    integral_eq := fun G hG h0 => ?_
    mfderiv_coord_ne_zero := fun i ξ hξ t => ?_ }⟩
  · have h1 : dist (Ψ z p.1) (w p.1) < s := ((hU _ hz).2 p.1).2
    rw [dist_eq_norm] at h1
    have h2 : |z p - 1 / 2| ≤ ‖Ψ z p.1 - w p.1‖ := by
      refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le (Ψ z p.1 - w p.1) p.2)
      simp [hΨa]
    have := abs_lt.1 (h2.trans_lt h1)
    exact ⟨by linarith, by linarith⟩
  · have h : (fun i => φ i (x i)) ∈ Metric.ball w s :=
      (dist_pi_lt_iff hs).2 fun i => ((hW x).1 hx i).2
    have e : g (fun i => φ i (x i)) = x := funext fun i => by
      show (φ i).symm (q _ i) = x i
      rw [(hU _ h).1]
      exact (φ i).left_inv ((hW x).1 hx i).1
    exact e ▸ hδO (Metric.ball_subset_ball (min_le_left _ _) h)
  · show Ψ _ ∈ Metric.ball w s
    rw [hΨκ x fun i => ⟨((hW x).1 hx i).1, by linarith [((hW x).1 hx i).2]⟩]
    exact (dist_pi_lt_iff hs).2 fun i => ((hW x).1 hx i).2
  · show g (Ψ _) = x
    rw [hΨκ x fun i => ⟨((hW x).1 hx i).1, by linarith [((hW x).1 hx i).2]⟩]
    funext i
    show (φ i).symm (q _ i) = x i
    rw [(hU _ ((dist_pi_lt_iff hs).2 fun i => ((hW x).1 hx i).2)).1]
    exact (φ i).left_inv ((hW x).1 hx i).1
  · funext p
    obtain ⟨hm, e⟩ := hgW _ hz
    show coord p.1 (g (Ψ z) p.1) p.2 = z p
    rw [hcoordeq _ _ ((hW _).1 hm p.1).1 (by linarith [((hW _).1 hm p.1).2]), e p.1, hΨa]
    ring
  · exact (c i).one_of_dist_le (hsrc i ▸ ((hW x).1 hx i).1)
      (show dist (φ i (x i)) (w i) ≤ r / 8 by linarith [((hW x).1 hx i).2])
  · have h : ∀ i, x i ∈ (φ i).source ∧ dist (φ i (x i)) (w i) < r / 4 := fun i => by
      have hx' : x i ∈ Function.support (c i) :=
        (Finset.prod_ne_zero_iff.1 hx) i (Finset.mem_univ i)
      rw [(c i).support_eq_inter_preimage, ← hsrc i] at hx'
      exact hx'
    refine (hW x).2 fun i => ⟨(h i).1, ?_⟩
    have := hΨκ x fun j => ⟨(h j).1, (h j).2.le⟩
    have h2 : Ψ (fun p => coord p.1 (x p.1) p.2) ∈ Metric.ball w s := hxU
    rw [this] at h2
    exact (dist_pi_lt_iff hs).1 h2 i
  · refine contDiffOn_const.mul (contDiffOn_prod fun i _ => ?_)
    exact (hρ i).comp ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) i).comp hΨ).contDiffOn
      fun z hz => ((hU _ hz).2 i).1
  · have hBT : Metric.ball w s ⊆ T := fun v hv i _ => ((hU v hv).2 i).1
    rw [hint G hG fun x ⟨i, hi⟩ => h0 x fun hx => hi ((hW x).1 hx i).1]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTo.measurableSet hBT fun v hv => by
      rw [h0 _ fun hm => hv.2 ((dist_pi_lt_iff hs).2 fun i => ?_), mul_zero]
      have := ((hW _).1 hm i).2
      rwa [(φ i).right_inv (hv.1 i (mem_univ i))] at this]
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator (Metric.isOpen_ball.preimage hΨ.continuous).measurableSet, hC,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : Ψ z ∈ Metric.ball w s
    · have e : g (Ψ z) = fun i => (φ i).symm (Ψ z i) := funext fun i =>
        congrArg (φ i).symm (congrFun (hU _ hz).1 i)
      simp only [indicator_of_mem hz, indicator_of_mem (show z ∈ Ψ ⁻¹' Metric.ball w s from hz),
        Function.comp_apply, e, hφ]
      ring
    · simp [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Ψ ⁻¹' Metric.ball w s from hz)]
  · let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ∑ l, ξ l • EuclideanSpace.proj (𝕜 := ℝ) l
    have hℓ : ℓ ≠ 0 := fun h => hξ (funext fun l => by
      have := DFunLike.congr_fun h (EuclideanSpace.single l (1 : ℝ))
      simpa [ℓ] using this)
    refine mfderiv_ne_zero_of_chart (ℓ := ℓ) (a := ∑ l, ξ l * (1 / 2 - w i l) + t)
      ((contMDiff_finsetSum fun l _ => contMDiff_const.mul (contMDiff_pi_space.1 (hcoord i) l)).add
        contMDiff_const)
      hℓ ?_
    filter_upwards [Metric.ball_mem_nhds (w i) (show 0 < r / 4 by positivity)] with v hv
    have hvT : v ∈ (φ i).target := hsub i (r / 4) (by linarith)
      ⟨Metric.ball_subset_closedBall hv, ⟨v, rfl⟩⟩
    simp only [Function.comp_apply, ℓ, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
      ← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (· + t) (Finset.sum_congr rfl fun l _ => ?_)
    rw [hcoordeq i _ ((φ i).map_target hvT)
      (by rw [(φ i).right_inv hvT]; exact (Metric.mem_ball.1 hv).le), (φ i).right_inv hvT]
    ring

end BVTheory
