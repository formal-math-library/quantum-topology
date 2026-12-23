/-
The Banach spaces of the good sections of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.SectionEmbedding
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest
import Canon.Lemmas.FloerAnalysis.TRI.WeightedScale
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The triangle realised on the strip without the origin

The good unknowns of the triangle lie in the sections of class `W^{1,p}` of the strip without the
origin, and the good right-hand sides, times the quotient of the scale of that strip by the weight
of the triangle, densely in `L^p` of the measure of the cylindrical metric: that quotient is
bounded, as both have the order of the distance to the origin there and tend to one far out.

## Main definitions

* `FarFloer.Signs.scaleRatio`: the scale over the weight.
* `FarFloer.Signs.triangleEval`: the evaluation of a section at a point.
* `FarFloer.Signs.triangleTargetEmb`: the good right-hand sides as classes.
* `FarFloer.Signs.triangleRealisation`: the Banach spaces of the triangle.

## Main results

* `FarFloer.Signs.exists_scaleRatio_le`: the bound on the quotient.
* `FarFloer.Signs.denseRange_triangleTargetEmb`: density.
-/

open Set Filter MeasureTheory Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence
open scoped ContDiff Real Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The scale of the strip without the origin over the weight of the triangle. -/
def scaleRatio (x : ℝ × ℝ) : ℝ :=
  Punctured.scale ({0} : Finset ℝ) x / triangleWeight x

/-- The open strip lies in the triangle. -/
theorem openStrip_subset_triangleStrip : openStrip ⊆ triangleStrip := fun x hx =>
  ⟨⟨Ioo_subset_Icc_self hx.1, hx.2⟩, fun h => by simpa [mem_singleton_iff.1 h] using hx.1.1⟩

/-- The quotient is positive on the triangle. -/
theorem scaleRatio_pos {x : ℝ × ℝ} (hx : x ∈ triangleStrip) : 0 < scaleRatio x :=
  div_pos (Punctured.scale_spec _ x).1 (triangleWeight_pos hx.2)

/-- The quotient is continuous on the triangle. -/
theorem continuousOn_scaleRatio : ContinuousOn scaleRatio triangleStrip := by
  have hden : ContinuousOn (puncturedDensity ({0} : Finset ℝ)) triangleStrip := by
    have h := Punctured.continuousOn_puncturedDensity (C := ({0} : Finset ℝ))
    rwa [puncturedStrip_zero] at h
  refine ContinuousOn.div ?_ (fun x hx =>
    (contDiffAt_triangleWeight hx.2).continuousAt.continuousWithinAt)
    fun x hx => (triangleWeight_pos hx.2).ne'
  exact ((Real.continuous_sqrt.comp_continuousOn hden).inv₀ fun x _ =>
    (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_puncturedDensity _ x))).ne')

/-- **The quotient is bounded.** -/
theorem exists_scaleRatio_le : ∃ M, ∀ x ∈ triangleStrip, scaleRatio x ≤ M := by
  obtain ⟨l, l', -, hm⟩ := exists_endLimit_cornerFactor
  obtain ⟨T, -, -, hT, -, -, -, hb, -⟩ := hm.exists_bounds_ge 1
  obtain ⟨C, hC⟩ := hb.2 0
  obtain ⟨S, hS, hSs, hcases⟩ := triangle_cases T
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (continuousOn_scaleRatio.mono hSs)
  refine ⟨max D (max (Real.sqrt (1 - Real.exp (-1)))⁻¹ (2 * C)), fun x hx => ?_⟩
  rcases hcases x hx with hm' | ht | ⟨q, hq, hq0, hqT, rfl⟩
  · exact ((le_abs_self _).trans (hD x hm')).trans (le_max_left _ _)
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    have h1 : Real.sqrt (1 - Real.exp (-1)) ≤ triangleWeight x := by
      refine Real.sqrt_le_sqrt (sub_le_sub_left (Real.exp_le_exp.2 ?_) 1)
      have := hT.trans ht
      nlinarith [sq_abs x.2, sq_nonneg x.1]
    have h0 : 0 < Real.sqrt (1 - Real.exp (-1)) :=
      Real.sqrt_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num)))
    rw [scaleRatio, div_eq_mul_inv]
    refine (mul_le_of_le_one_left (inv_nonneg.2 (h0.trans_le h1).le)
      (Punctured.scale_spec _ x).2.1).trans (inv_anti₀ h0 h1)
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    set w := halfPlanePoint q
    set ρ := triangleWeight (cornerPoint q)
    have hp := ContactIndependence.add_one_ne_zero hq0
    have hm1 := ContactIndependence.sub_one_ne_zero hq0
    have hρ : 0 < ρ := triangleWeight_pos hx.2
    have hk := cornerDerivative_ne_zero hq0
    have hw : 1 < ‖w‖ := one_lt_norm_halfPlanePoint hq0
    -- the inverse factor
    have hfac : ‖cornerDerivative q‖ / ρ ≤ C := by
      have h := hC (Transverse.endMap (-1) q) ⟨(Transverse.endMap_mem_strip (-1) hq).1, by
        simp [Transverse.endMap_apply]; linarith⟩
      rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, Transverse.endMap_endMap,
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at h
      exact h
    -- the scale
    have hscale : Punctured.scale ({0} : Finset ℝ) (cornerPoint q) ≤ 2 / ‖w - 1‖ := by
      have hk0 : cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint q)) = (w - 1) / 2 := by
        rw [cornerDeriv, cornerExp_zero, halfPlanePoint_cornerPoint hq0]
        rw [one_sub_div hp, show w + 1 - (w - 1) = 2 by ring, div_div_div_cancel_right₀ hp]
      rw [Punctured.scale, Punctured.unscale, show (2 : ℝ) / ‖w - 1‖ = (‖w - 1‖ / 2)⁻¹ by
        rw [inv_div]]
      refine inv_anti₀ (by positivity) (Real.le_sqrt_of_sq_le ?_)
      rw [puncturedDensity, Finset.sum_singleton, hk0, norm_div, Complex.norm_ofNat]
      linarith
    have hn₁ : ‖w + 1‖ ≠ 0 := norm_ne_zero_iff.2 hp
    have hn₂ : ‖w - 1‖ ≠ 0 := norm_ne_zero_iff.2 hm1
    have hn₃ : ‖w‖ ≠ 0 := by linarith
    have hk' : ‖cornerDerivative q‖ * ‖w + 1‖ * ‖w - 1‖ = 2 * ‖w‖ := by
      rw [show cornerDerivative q = 2 * w / ((w + 1) * (w - 1)) by
        rw [cornerDerivative]; ring_nf; rfl, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
      field_simp
    have hupper : ‖w + 1‖ ≤ 2 * ‖w‖ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    calc scaleRatio (cornerPoint q) ≤ 2 / ‖w - 1‖ / ρ := by
          rw [scaleRatio]; gcongr
      _ = (‖cornerDerivative q‖ / ρ) * (‖w + 1‖ / ‖w‖) := by
          field_simp
          linear_combination -hk'
      _ ≤ C * 2 := by
          refine mul_le_mul hfac ?_ (by positivity)
            (le_trans (by positivity) hfac)
          rwa [div_le_iff₀ (by positivity)]
      _ = 2 * C := mul_comm _ _

/-- Almost every point lies in the open strip. -/
theorem ae_mem_openStrip :
    ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), x ∈ openStrip :=
  (Punctured.ae_mem_interior _).mono fun _ hx => Punctured.interior_strip_eq_openStrip ▸ hx

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A good right-hand side times the quotient is in `L^p`. -/
theorem memLp_scaleRatio_smul (hp' : p ≠ ⊤) {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ triangleTargets d) :
    MemLp (fun x => scaleRatio x • f x) p (puncturedMeasure ({0} : Finset ℝ)) := by
  obtain ⟨k, hk, K, hK⟩ := exists_le_exp_endWeight hf
  obtain ⟨M, hM⟩ := exists_scaleRatio_le
  have hmf : AEStronglyMeasurable f (puncturedMeasure ({0} : Finset ℝ)) := by
    refine AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _) ?_
    have h := (hf.2.1.continuousOn.mono openStrip_subset_triangleStrip).aestronglyMeasurable
      (μ := volume) isOpen_openStrip.measurableSet
    rwa [restrict_openStrip] at h
  have hρ : Measurable triangleWeight := by
    unfold triangleWeight
    fun_prop
  refine (memLp_exp_endWeight (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp' hk (M * K)).mono
    ((((Punctured.measurable_scale _).1.div hρ).aestronglyMeasurable).smul hmf) ?_
  filter_upwards [ae_mem_openStrip] with x hx
  have hx' := openStrip_subset_triangleStrip hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scaleRatio_pos hx')]
  refine le_trans ?_ (Real.le_norm_self _)
  rw [mul_assoc]
  exact mul_le_mul (hM x hx') (hK x) (norm_nonneg _) ((scaleRatio_pos hx').le.trans (hM x hx'))

/-- The good right-hand sides, times the quotient, as classes. -/
def triangleTargetEmb (hp' : p ≠ ⊤) : triangleTargetSubmodule d →ₗ[ℝ]
    Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) where
  toFun f := (memLp_scaleRatio_smul hp' f.2).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => smul_add _ _ _)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp [smul_comm c])

/-- The class of a good right-hand side. -/
theorem triangleTargetEmb_ae_eq (hp' : p ≠ ⊤) (f : triangleTargetSubmodule d) :
    ⇑(triangleTargetEmb (p := p) hp' f) =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
      fun x => scaleRatio x • (f : ℝ × ℝ → Fin d → ℂ) x :=
  (memLp_scaleRatio_smul hp' f.2).coeFn_toLp

/-- Continuous maps of the triangle that agree almost everywhere agree. -/
theorem eqOn_triangleStrip {f g : ℝ × ℝ → Fin d → ℂ} (hf : ContinuousOn f triangleStrip)
    (hg : ContinuousOn g triangleStrip) (h : f =ᵐ[puncturedMeasure ({0} : Finset ℝ)] g) :
    EqOn f g triangleStrip := by
  have hopen : EqOn f g openStrip := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_openStrip
      (hf.mono openStrip_subset_triangleStrip) (hg.mono openStrip_subset_triangleStrip)
    rw [restrict_openStrip]
    exact Punctured.absolutelyContinuous_puncturedMeasure.ae_le h
  refine hopen.of_subset_closure hf hg openStrip_subset_triangleStrip fun x hx => ?_
  rw [openStrip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  exact hx.1

/-- The classes determine the good right-hand sides. -/
theorem triangleTargetEmb_injective (hp' : p ≠ ⊤) :
    Function.Injective (triangleTargetEmb (d := d) (p := p) hp') := by
  intro f g h
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ triangleStrip
  · refine eqOn_triangleStrip f.2.2.1.continuousOn g.2.2.1.continuousOn ?_ hx
    filter_upwards [triangleTargetEmb_ae_eq hp' f,
      h ▸ triangleTargetEmb_ae_eq hp' g, ae_mem_openStrip] with y e₁ e₂ hy
    exact smul_right_injective (Fin d → ℂ) (scaleRatio_pos (openStrip_subset_triangleStrip hy)).ne'
      (e₁.symm.trans e₂)
  · rw [f.2.1 x hx, g.2.1 x hx]

/-- The weight times a smooth map with compact support is a good right-hand side. -/
theorem indicator_weight_smul_mem_targets {g : ℝ × ℝ → Fin d → ℂ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ ∞ g) :
    triangleStrip.indicator (fun x => triangleWeight x • g x) ∈ triangleTargets d := by
  refine mem_triangleTargets_iff.2 ⟨fun x hx => indicator_of_notMem hx _,
    ((show ContDiffOn ℝ ∞ triangleWeight triangleStrip from fun x hx =>
      (contDiffAt_triangleWeight hx.2).contDiffWithinAt).smul hg.contDiffOn).congr
        fun x hx => indicator_of_mem hx _, fun σ => ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hgc.isBounded.exists_norm_le
    refine (EndLimit.const 0 σ).congr (T₀ := |R| + 1) fun x hx ht => ?_
    have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have h1 : ((σ : ℤ) : ℝ) * x.2 ≤ |x.2| := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
      have h2 := (norm_snd_le x).trans (hR x hm)
      rw [Real.norm_eq_abs] at h2
      linarith [le_abs_self R]
    by_cases h : x ∈ triangleStrip <;> simp [h, hgx]
  · obtain ⟨l, -, hm, -⟩ := exists_endLimit_cornerFactor
    have hk : EndLimit cornerDerivative (fun _ => 0) (-1) := by
      refine ((endLimit_inv_halfPlanePoint.comp (Φ := fun a : ℝ × ℂ => 2 * a.2 / (1 - a.2 ^ 2))
        (V := univ ×ˢ Metric.ball 0 1) (isOpen_univ.prod Metric.isOpen_ball) ?_
        fun _ _ => ⟨mem_univ _, Metric.mem_ball_self one_pos⟩).congr_limit fun _ _ => by simp).congr
          (T₀ := 1) fun q _ _ => ?_
      · simp only [div_eq_mul_inv]
        refine ((contDiff_const.mul contDiff_snd).contDiffOn).mul
          (((contDiff_const.sub (contDiff_snd.pow 2)).contDiffOn).inv fun a ha h => ?_)
        have h1 := mem_ball_zero_iff.1 ha.2.2
        have h2 : ‖a.2 ^ 2‖ = 1 := by
          rw [show a.2 ^ 2 = 1 from (sub_eq_zero.1 h).symm, norm_one]
        rw [norm_pow] at h2
        nlinarith [norm_nonneg a.2]
      · have hw : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
        rw [cornerDerivative, ← mul_div_mul_right (2 * (halfPlanePoint q)⁻¹)
          (1 - (halfPlanePoint q)⁻¹ ^ 2) (pow_ne_zero 2 hw)]
        congr 1 <;> field_simp
    have hρ : EndLimit (fun q => triangleWeight (cornerPoint q)) (fun _ => 0) (-1) := by
      refine (((hm.prodMk hk).comp_contDiff (Φ := fun a : ℂ × ℂ => (a.1 * a.2).re)
        (reCLM.contDiff.comp (contDiff_fst.mul contDiff_snd))).congr_limit
          fun _ _ => by simp).congr (T₀ := 1) fun q _ ht => ?_
      rw [div_mul_cancel₀ _ (cornerDerivative_ne_zero (by simp at ht; linarith)), ofReal_re]
    have hgp := endLimit_cornerPoint.comp_contDiff hg
    refine ((((hρ.prodMk hgp).comp_contDiff (Φ := fun a : ℝ × (Fin d → ℂ) => a.1 • a.2)
      (contDiff_fst.smul contDiff_snd))).congr_limit fun _ _ => by simp).congr (T₀ := 1)
        fun q hq ht => ?_
    exact indicator_of_mem (cornerPoint_mem hq (by simp at ht; linarith)).1 _

/-- **Density.** -/
theorem denseRange_triangleTargetEmb (hp : 2 < p) (hp' : p ≠ ⊤) :
    DenseRange (triangleTargetEmb (d := d) (p := p) hp') := by
  obtain ⟨M, hd, hM⟩ := exists_scaleMul (E := Fin d → ℂ) (μ := volume.restrict strip) (p := p)
    (measurable_puncturedDensity {0}) (one_le_puncturedDensity {0}) hp.le hp'
  have hs : Dense {f : Lp (Fin d → ℂ) p (volume.restrict strip) | ∃ g : ℝ × ℝ → Fin d → ℂ,
      f =ᵐ[volume.restrict strip] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
    Lp.dense_hasCompactSupport_contDiff hp'
  refine (hd.dense_image M.continuous hs).mono ?_
  rintro _ ⟨f, ⟨g, hfg, hgc, hg⟩, rfl⟩
  refine ⟨⟨_, indicator_weight_smul_mem_targets hgc hg⟩, Lp.ext ?_⟩
  refine (triangleTargetEmb_ae_eq hp' _).trans (EventuallyEq.symm ?_)
  refine (hM f).trans ?_
  filter_upwards [(withDensity_absolutelyContinuous _ _ :
      puncturedMeasure ({0} : Finset ℝ) ≪ volume.restrict strip).ae_le hfg, ae_mem_openStrip]
    with x h₁ hx
  have hx' := openStrip_subset_triangleStrip hx
  rw [h₁, indicator_of_mem hx', scaleRatio, smul_smul,
    div_mul_cancel₀ _ (triangleWeight_pos hx'.2).ne']
  rfl

/-- The evaluation of a section at a point. -/
def triangleEval (hp : 2 < p) (hp' : p ≠ ⊤) (x : ℝ × ℝ) :
    Punctured.PuncturedSections d isSpaced_zero p →L[ℝ] (Fin d → ℂ) :=
  LinearMap.mkContinuous ((LinearMap.proj x).comp Punctured.rep)
    (Punctured.exists_norm_rep_le hp hp').choose fun ξ =>
      (Punctured.exists_norm_rep_le hp hp').choose_spec.2 ξ x

/-- The value of the evaluation. -/
@[simp]
theorem triangleEval_apply (hp : 2 < p) (hp' : p ≠ ⊤) (x : ℝ × ℝ)
    (ξ : Punctured.PuncturedSections d isSpaced_zero p) :
    triangleEval hp hp' x ξ = Punctured.rep ξ x :=
  rfl

/-- A map that vanishes off the triangle and is killed by all forms is zero. -/
theorem eq_zero_of_triangleForms {u : ℝ × ℝ → Fin d → ℂ} (h0 : ∀ x ∉ triangleStrip, u x = 0)
    (h : ∀ x ∈ triangleStrip, ∀ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, ℓ (u x) = 0) : u = 0 := by
  funext x k
  by_cases hx : x ∈ triangleStrip
  · exact Complex.ext (h x hx (reCLM.comp (ContinuousLinearMap.proj k)))
      (h x hx (imCLM.comp (ContinuousLinearMap.proj k)))
  · simp [h0 x hx]

/-- **The Banach spaces of the triangle.** -/
def triangleRealisation (hp : 2 < p) (hp' : p ≠ ⊤) :
    Realisation (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d)
      (Punctured.PuncturedSections d isSpaced_zero p)
      (Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) where
  emb := triangleSectionEmb hp hp'
  tgt := triangleTargetEmb hp'
  emb_injective u v h := Subtype.ext (by
    rw [← rep_triangleSectionEmb hp hp' u, h, rep_triangleSectionEmb])
  tgt_injective := triangleTargetEmb_injective hp'
  denseRange_tgt := denseRange_triangleTargetEmb hp hp'
  exists_form := by
    rintro _ ⟨x, ℓ, -, rfl⟩
    exact ⟨ℓ.comp (triangleEval hp hp' x), fun u => by
      simp [rep_triangleSectionEmb]⟩
  forms_separate u h := Subtype.ext (eq_zero_of_triangleForms u.2.1.1
    fun x hx ℓ => h _ ⟨x, ℓ, hx, rfl⟩)

end FarFloer.Signs
