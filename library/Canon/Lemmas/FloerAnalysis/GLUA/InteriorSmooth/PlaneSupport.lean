/-
The plane estimate and Morrey's bound for maps of class `W^{1,p}` with small support.
-/
import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.FloerAnalysis.LP.Mollify
import Canon.Lemmas.FloerAnalysis.LP.MorreyLimit
import Canon.Lemmas.FloerAnalysis.LP.PlaneEstimate
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Maps of class `W^{1,p}` with small support

A continuous map of the plane into `ℂ^d`, supported in a ball of radius `r` and with weak partial
derivatives `a`, `b` in `L^p`, `2 < p < ∞`, is bounded by `C r^(1-2/p) ‖a + i b‖_p`, and its
derivatives by `C ‖a + i b‖_p`.  With a small radius this absorbs perturbations of the
Cauchy-Riemann operator, also a zero order term with coefficient in `L^p`.
-/

open MeasureTheory Filter Set Metric ContinuousLinearMap
open Complex (I)
open scoped Topology ENNReal NNReal ContDiff Convolution

noncomputable section

namespace FloerAnalysis.GLUA

/-- Lebesgue measure on `ℝ × ℝ` is a Haar measure. -/
theorem isAddHaarMeasure_plane : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] isAddHaarMeasure_plane

/-- Bump functions on the plane with shrinking support. -/
def shrinkingBump (n : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
    by gcongr; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩

/-- The supports of the bump functions shrink to the origin. -/
theorem tendsto_shrinkingBump_rOut : Tendsto (fun n => (shrinkingBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Convolutions with the bumps converge pointwise to a continuous map. -/
theorem tendsto_shrinkingBump_convolution [CompleteSpace V] {f : ℝ × ℝ → V} (hf : Continuous f)
    (x : ℝ × ℝ) :
    Tendsto (fun n => ((shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x) atTop
      (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous tendsto_shrinkingBump_rOut hf x

/-- Mollified weak partial derivatives are the partial derivatives of the mollified map. -/
theorem fderiv_shrinkingBump_convolution [CompleteSpace V] {f g : ℝ × ℝ → V} {v : ℝ × ℝ}
    (hf : LocallyIntegrable f volume) (h : HasWeakPartial univ v f g) (n : ℕ) (x : ℝ × ℝ) :
    fderiv ℝ ((shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x v =
      ((shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] g) x :=
  LP.fderiv_convolution_eq_convolution_of_weak hf
    (fun φ hφ hc => by simpa using (h φ hφ hc (by simp)).2.2)
    (shrinkingBump n).contDiff_normed (shrinkingBump n).hasCompactSupport_normed x

/-- The mollification of a compactly supported continuous map is smooth with compact support. -/
theorem contDiff_shrinkingBump_convolution [CompleteSpace V] {f : ℝ × ℝ → V} (hf : Continuous f)
    (hc : HasCompactSupport f) (n : ℕ) :
    ContDiff ℝ ∞ ((shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) ∧
      HasCompactSupport ((shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
  ⟨(shrinkingBump n).hasCompactSupport_normed.contDiff_convolution_left _
      (shrinkingBump n).contDiff_normed hf.locallyIntegrable,
    HasCompactSupport.convolution (lsmul ℝ ℝ) (shrinkingBump n).hasCompactSupport_normed hc⟩

/-- The real linear map of the plane with values `a` and `b` on the coordinate vectors. -/
def planeMap (a b : V) : ℝ × ℝ →L[ℝ] V :=
  (fst ℝ ℝ ℝ).smulRight a + (snd ℝ ℝ ℝ).smulRight b

/-- A linear map of the plane is determined by its values on the coordinate vectors. -/
theorem planeMap_apply_basis (L : ℝ × ℝ →L[ℝ] V) : planeMap (L (1, 0)) (L (0, 1)) = L := by
  ext <;> simp [planeMap]

/-- The map is bounded by its values on the coordinate vectors. -/
theorem norm_planeMap_le (a b : V) : ‖planeMap a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  calc ‖planeMap a b x‖ = ‖x.1 • a + x.2 • b‖ := by simp [planeMap]
    _ ≤ ‖x.1‖ * ‖a‖ + ‖x.2‖ * ‖b‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    _ ≤ ‖x‖ * ‖a‖ + ‖x‖ * ‖b‖ := by gcongr <;> [exact norm_fst_le x; exact norm_snd_le x]
    _ = _ := by ring

/-- The values on the coordinate vectors are bounded by the map. -/
theorem norm_le_norm_planeMap (a b : V) : ‖a‖ ≤ ‖planeMap a b‖ ∧ ‖b‖ ≤ ‖planeMap a b‖ := by
  constructor
  · simpa [planeMap, Prod.norm_def] using (planeMap a b).le_opNorm (1, 0)
  · simpa [planeMap, Prod.norm_def] using (planeMap a b).le_opNorm (0, 1)

/-- Morrey's bound for differences of a `C¹` map on a square of half side `2 r`. -/
theorem exists_morrey_closedBall {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) [CompleteSpace V] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (h : ℝ × ℝ → V) (c : ℝ × ℝ) (r : ℝ), 0 < r → ContDiff ℝ 1 h →
      ∀ u ∈ closedBall c (2 * r), ∀ v ∈ closedBall c (2 * r), ‖h v - h u‖ₑ ≤
        ENNReal.ofReal (A * r ^ (1 - 2 / p.toReal)) * eLpNorm (fderiv ℝ h) p volume := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp
  have h2 : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
  have hq : 0 ≤ p.toReal / (p.toReal - 2) := div_nonneg (by linarith) (by linarith)
  set A : ℝ := 4 * (p.toReal / (p.toReal - 2)) * 4 ^ (1 - 2 / p.toReal)
  refine ⟨A, by positivity, fun h c r hr hh u hu v hv => ?_⟩
  have hR : ∀ u ∈ closedBall c (2 * r), ∀ v ∈ closedBall c (2 * r), ‖v - u‖ ≤ 4 * r := by
    intro u hu v hv
    rw [← dist_eq_norm]
    linarith [dist_triangle_right v u c, mem_closedBall.1 hu, mem_closedBall.1 hv]
  have hvol : volume (closedBall c (2 * r)) = ENNReal.ofReal ((4 * r) ^ 2) := by
    rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
      Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have hD0 : volume (closedBall c (2 * r)) ≠ 0 := by
    rw [hvol, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hdim : (Module.finrank ℝ (ℝ × ℝ) : ℝ) = 2 := by simp [Module.finrank_prod]
  refine (enorm_sub_le_eLpNorm_morrey (convex_closedBall c (2 * r)) measurableSet_closedBall hR
    hp1 hp' (by rw [hdim]; exact h2) hD0
    (fun z _ => (hh.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    (hh.continuous_fderiv one_ne_zero).continuousOn hu hv).trans ?_
  rw [hdim, hvol, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  calc 4 * (p.toReal / (p.toReal - 2)) * (4 * r) ^ (2 / p.toReal) *
        ‖v - u‖ ^ (1 - 2 / p.toReal) * ((4 * r) ^ 2) ^ (-(1 / p.toReal))
      ≤ 4 * (p.toReal / (p.toReal - 2)) * (4 * r) ^ (2 / p.toReal) *
        (4 * r) ^ (1 - 2 / p.toReal) * ((4 * r) ^ 2) ^ (-(1 / p.toReal)) := by
        gcongr
        · rw [sub_nonneg, div_le_one (by linarith)]; linarith
        · exact hR u hu v hv
    _ = 4 * (p.toReal / (p.toReal - 2)) * (4 * r) ^ (1 - 2 / p.toReal) := by
        rw [← Real.rpow_natCast (4 * r) 2, ← Real.rpow_mul (by positivity)]
        have : (4 * r) ^ (2 / p.toReal) * (4 * r) ^ (((2 : ℕ) : ℝ) * -(1 / p.toReal)) = 1 := by
          rw [← Real.rpow_add (by positivity)]
          norm_num
          ring_nf
          simp
        linear_combination (4 * (p.toReal / (p.toReal - 2)) * (4 * r) ^ (1 - 2 / p.toReal)) * this
    _ = A * r ^ (1 - 2 / p.toReal) := by
        rw [Real.mul_rpow (by norm_num) hr.le]; ring

variable {d : ℕ}

/-- For maps of class `W^{1,p}` into `ℂ^d` with compact support, the mollified differentials
converge in `L^p` and the differential is bounded by `∂ₛ + i ∂ₜ`. -/
theorem tendsto_mollified_fderiv {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {C : ℝ≥0}
    (hC : ∀ h : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
      eLpNorm (fderiv ℝ h) p volume ≤
        C * eLpNorm (fun x => fderiv ℝ h x (1, 0) + I • fderiv ℝ h x (0, 1)) p volume)
    {f a b : ℝ × ℝ → Fin d → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (ha : MemLp a p volume) (hb : MemLp b p volume)
    (hwa : HasWeakPartial univ (1, 0) f a) (hwb : HasWeakPartial univ (0, 1) f b) :
    MemLp (fun x => planeMap (a x) (b x)) p volume ∧
      Tendsto (fun n => eLpNorm (fderiv ℝ ((shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f)
        - fun x => planeMap (a x) (b x)) p volume) atTop (𝓝 0) ∧
      eLpNorm (fun x => planeMap (a x) (b x)) p volume ≤
        C * eLpNorm (fun x => a x + I • b x) p volume := by
  set k := fun n => (shrinkingBump n).normed (volume : Measure (ℝ × ℝ))
  set fn := fun n => k n ⋆[lsmul ℝ ℝ, volume] f
  set an := fun n => k n ⋆[lsmul ℝ ℝ, volume] a
  set bn := fun n => k n ⋆[lsmul ℝ ℝ, volume] b
  set g : ℝ × ℝ → Fin d → ℂ := fun x => a x + I • b x with hgdef
  set G : ℝ × ℝ → ℝ × ℝ →L[ℝ] Fin d → ℂ := fun x => planeMap (a x) (b x) with hGdef
  have hgm : MemLp g p volume := ha.add (hb.const_smul I)
  have hGm : MemLp G p volume := by
    refine (ha.norm.add hb.norm).of_le ?_ (.of_forall fun x => ?_)
    · exact ((smulRightL ℝ (ℝ × ℝ) (Fin d → ℂ) (fst ℝ ℝ ℝ)).continuous.comp_aestronglyMeasurable
        ha.1).add
          ((smulRightL ℝ (ℝ × ℝ) (Fin d → ℂ) (snd ℝ ℝ ℝ)).continuous.comp_aestronglyMeasurable hb.1)
    · simpa [abs_of_nonneg (add_nonneg (norm_nonneg (a x)) (norm_nonneg (b x)))] using
        norm_planeMap_le (a x) (b x)
  have hsm := fun n => contDiff_shrinkingBump_convolution hf hfc n
  have hfd : ∀ n x, fderiv ℝ (fn n) x (1, 0) = an n x ∧ fderiv ℝ (fn n) x (0, 1) = bn n x :=
    fun n x => ⟨fderiv_shrinkingBump_convolution hf.locallyIntegrable hwa n x,
      fderiv_shrinkingBump_convolution hf.locallyIntegrable hwb n x⟩
  have hta := LP.tendsto_eLpNorm_normed_convolution_sub (φ := shrinkingBump)
    tendsto_shrinkingBump_rOut hp hp' ha
  have htb := LP.tendsto_eLpNorm_normed_convolution_sub (φ := shrinkingBump)
    tendsto_shrinkingBump_rOut hp hp' hb
  have htab : Tendsto (fun n => eLpNorm (an n - a) p volume + eLpNorm (bn n - b) p volume)
      atTop (𝓝 0) := by simpa using hta.add htb
  have hcont : ∀ n, Continuous (fderiv ℝ (fn n)) := fun n =>
    (hsm n).1.continuous_fderiv (by simp)
  have hanb : ∀ n, Continuous (an n) ∧ Continuous (bn n) := fun n =>
    ⟨((hcont n).clm_apply continuous_const).congr fun x => (hfd n x).1,
      ((hcont n).clm_apply continuous_const).congr fun x => (hfd n x).2⟩
  have hGdiff : ∀ n, eLpNorm (fderiv ℝ (fn n) - G) p volume ≤
      eLpNorm (an n - a) p volume + eLpNorm (bn n - b) p volume := fun n => by
    rw [← eLpNorm_norm (f := an n - a), ← eLpNorm_norm (f := bn n - b)]
    refine le_trans (eLpNorm_mono_real fun x => ?_)
      (eLpNorm_add_le ((hanb n).1.aestronglyMeasurable.sub ha.1).norm
        ((hanb n).2.aestronglyMeasurable.sub hb.1).norm hp)
    rw [Pi.sub_apply, ← planeMap_apply_basis (fderiv ℝ (fn n) x), (hfd n x).1, (hfd n x).2, hGdef]
    have e : planeMap (an n x) (bn n x) - planeMap (a x) (b x) =
        planeMap (an n x - a x) (bn n x - b x) := by ext <;> simp [planeMap]
    simpa [e] using norm_planeMap_le (an n x - a x) (bn n x - b x)
  have htG : Tendsto (fun n => eLpNorm (fderiv ℝ (fn n) - G) p volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htab (fun n => zero_le) hGdiff
  have hGle : eLpNorm G p volume ≤ C * eLpNorm g p volume := by
    have hb' : ∀ n, eLpNorm G p volume ≤ C * eLpNorm g p volume +
        (eLpNorm (fderiv ℝ (fn n) - G) p volume +
          C * (eLpNorm (an n - a) p volume + eLpNorm (bn n - b) p volume)) := fun n => by
      have h1 : eLpNorm G p volume ≤
          eLpNorm (fderiv ℝ (fn n) - G) p volume + eLpNorm (fderiv ℝ (fn n)) p volume := by
        rw [eLpNorm_sub_comm]
        refine le_trans (le_of_eq ?_) (eLpNorm_add_le (hGm.1.sub (hcont n).aestronglyMeasurable)
          (hcont n).aestronglyMeasurable hp)
        rw [sub_add_cancel]
      have hd : (fun x => fderiv ℝ (fn n) x (1, 0) + I • fderiv ℝ (fn n) x (0, 1)) =
          g + ((an n - a) + I • (bn n - b)) := by
        funext x
        simp only [(hfd n x).1, (hfd n x).2, hgdef, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_sub]
        abel
      have h2 := hC (fn n) (hsm n).1 (hsm n).2
      rw [hd] at h2
      have h3 : eLpNorm (g + ((an n - a) + I • (bn n - b))) p volume ≤ eLpNorm g p volume +
          (eLpNorm (an n - a) p volume + eLpNorm (bn n - b) p volume) := by
        refine (eLpNorm_add_le hgm.1 (((hanb n).1.aestronglyMeasurable.sub ha.1).add
          (((hanb n).2.aestronglyMeasurable.sub hb.1).const_smul I)) hp).trans ?_
        gcongr
        refine (eLpNorm_add_le ((hanb n).1.aestronglyMeasurable.sub ha.1)
          (((hanb n).2.aestronglyMeasurable.sub hb.1).const_smul I) hp).trans (le_of_eq ?_)
        simp [eLpNorm_const_smul, Complex.norm_I, ← ofReal_norm]
      refine h1.trans ((add_le_add le_rfl (h2.trans (mul_le_mul' le_rfl h3))).trans (le_of_eq ?_))
      ring
    refine ge_of_tendsto' (x := atTop) ?_ hb'
    simpa using (tendsto_const_nhds (x := (C : ℝ≥0∞) * eLpNorm g p volume)).add
      (htG.add (ENNReal.Tendsto.const_mul htab (Or.inr ENNReal.coe_ne_top)))
  exact ⟨hGm, htG, hGle⟩

/-- For a map into `ℂ^d` of class `W^{1,p}` supported in a ball of radius `r`: the sup bound with
a positive power of `r` and the bound of the derivatives, both by `∂ₛ + i ∂ₜ`. -/
theorem exists_bound_of_small_support {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ × ℝ) (r : ℝ) (f a b : ℝ × ℝ → Fin d → ℂ), 0 < r →
      Continuous f → tsupport f ⊆ closedBall c r → MemLp a p volume → MemLp b p volume →
      HasWeakPartial univ (1, 0) f a → HasWeakPartial univ (0, 1) f b →
      (∀ x, ‖f x‖ ≤ C * r ^ (1 - 2 / p.toReal) *
          (eLpNorm (fun x => a x + I • b x) p volume).toReal) ∧
        (eLpNorm a p volume).toReal ≤ C * (eLpNorm (fun x => a x + I • b x) p volume).toReal ∧
        (eLpNorm b p volume).toReal ≤ C * (eLpNorm (fun x => a x + I • b x) p volume).toReal := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp
  obtain ⟨C, hC⟩ := LP.exists_eLpNorm_fderiv_le_prod hp.le hp' d
  obtain ⟨A, hA, hmor⟩ := exists_morrey_closedBall (V := Fin d → ℂ) hp hp'
  refine ⟨(A + 1) * C, by positivity, fun c r f a b hr hf hsupp ha hb hwa hwb => ?_⟩
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport f) hsupp
  obtain ⟨hGm, htG, hGle⟩ := tendsto_mollified_fderiv hp1.le hp' hC hf hfc ha hb hwa hwb
  set g : ℝ × ℝ → Fin d → ℂ := fun x => a x + I • b x
  set G : ℝ × ℝ → ℝ × ℝ →L[ℝ] Fin d → ℂ := fun x => planeMap (a x) (b x)
  have hgm : MemLp g p volume := ha.add (hb.const_smul I)
  set fn := fun n => (shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hsm : ∀ n, ContDiff ℝ ∞ (fn n) := fun n => (contDiff_shrinkingBump_convolution hf hfc n).1
  have hN := hgm.eLpNorm_lt_top.ne
  have hGle' : (eLpNorm G p volume).toReal ≤ C * (eLpNorm g p volume).toReal := by
    simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hN) hGle
  have hderiv : ∀ {h : ℝ × ℝ → Fin d → ℂ}, (∀ x, ‖h x‖ ≤ ‖G x‖) →
      (eLpNorm h p volume).toReal ≤ (A + 1) * C * (eLpNorm g p volume).toReal := fun hh => by
    have := ENNReal.toReal_mono hGm.eLpNorm_lt_top.ne (eLpNorm_mono hh (μ := volume) (p := p))
    nlinarith [mul_nonneg (mul_nonneg hA C.coe_nonneg)
      (ENNReal.toReal_nonneg (a := eLpNorm g p volume))]
  refine ⟨fun x => ?_, hderiv fun x => (norm_le_norm_planeMap _ _).1,
    hderiv fun x => (norm_le_norm_planeMap _ _).2⟩
  by_cases hx : x ∈ closedBall c r
  swap
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h), norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _))
      ENNReal.toReal_nonneg
  have hmem : x ∈ ball c (2 * r) := closedBall_subset_ball (by linarith) hx
  set y : ℝ × ℝ := c + (3 / 2 * r, 0)
  have hyd : dist y c = 3 / 2 * r := by
    simp [y, dist_eq_norm, Prod.norm_def, abs_of_pos hr, hr.le]
  have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hsupp h
    rw [mem_closedBall, hyd] at this
    linarith
  have hyD : y ∈ ball c (2 * r) := by rw [mem_ball, hyd]; linarith
  have hlim : ‖f x - f y‖ₑ ≤
      ENNReal.ofReal (A * r ^ (1 - 2 / p.toReal)) * eLpNorm G p volume := by
    refine le_of_tendsto_of_tendsto
      (((tendsto_shrinkingBump_convolution hf x).sub
        (tendsto_shrinkingBump_convolution hf y)).enorm)
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (A * r ^ (1 - 2 / p.toReal)))
        (show Tendsto (fun n => eLpNorm G p volume + eLpNorm (fderiv ℝ (fn n) - G) p volume) atTop
          (𝓝 (eLpNorm G p volume)) by simpa using tendsto_const_nhds.add htG)
        (Or.inr ENNReal.ofReal_ne_top))
      (Eventually.of_forall fun n => ?_)
    refine (hmor (fn n) c r hr ((hsm n).of_le (by simp)) y
      (ball_subset_closedBall hyD) x (ball_subset_closedBall hmem)).trans
      (mul_le_mul' le_rfl ?_)
    have hm : AEStronglyMeasurable (fderiv ℝ (fn n) - G) volume :=
      ((hsm n).continuous_fderiv (by simp)).aestronglyMeasurable.sub hGm.1
    have h := eLpNorm_add_le hGm.1 hm hp1.le
    rwa [add_sub_cancel] at h
  rw [hfy, sub_zero] at hlim
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGm.eLpNorm_lt_top.ne) hlim
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine this.trans ?_
  calc A * r ^ (1 - 2 / p.toReal) * (eLpNorm G p volume).toReal
      ≤ A * r ^ (1 - 2 / p.toReal) * (C * (eLpNorm g p volume).toReal) := by gcongr
    _ ≤ (A + 1) * C * r ^ (1 - 2 / p.toReal) * (eLpNorm g p volume).toReal := by
        nlinarith [mul_nonneg (mul_nonneg C.coe_nonneg (Real.rpow_nonneg hr.le (1 - 2 / p.toReal)))
          (ENNReal.toReal_nonneg (a := eLpNorm g p volume))]

end FloerAnalysis.GLUA
