/-
The weak derivatives of a section of the punctured strip inside the strip.
-/
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest
import Canon.Lemmas.FloerAnalysis.TRI.StripTransfer
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Weak derivatives inside the strip

A section of the punctured strip is the sum of its extensions from the charts, each a cut off
Sobolev map of the strip moved by a biholomorphism of the open strip.  So, cut off inside the open
strip, it is a Sobolev map there, whose weak derivatives are the stored ones divided by the scale.

## Main results

* `FloerAnalysis.Punctured.exists_hasWeakPartial_rep`: the weak derivatives near an interior
  point.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {C : Finset ℝ}

/-- The plain measure of the strip is below that of the punctured strip. -/
theorem restrict_strip_le_puncturedMeasure (C : Finset ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict strip ≤ puncturedMeasure C := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [puncturedMeasure, withDensity_apply _ hs, ← setLIntegral_one]
  exact lintegral_mono fun x => by
    simpa using ENNReal.ofReal_le_ofReal (one_le_puncturedDensity C x)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {lam : ℝ × ℝ → ℝ}

/-- The values cut off by `lam`. -/
def cutValue (lam : ℝ × ℝ → ℝ) (f : ℝ × ℝ → V × V × V) (x : ℝ × ℝ) : V :=
  lam x • (f x).1

/-- The derivative along `v` of the values cut off by `lam`, from stored scaled jets. -/
def cutDeriv (C : Finset ℝ) (lam : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (f : ℝ × ℝ → V × V × V)
    (x : ℝ × ℝ) : V :=
  (lam x * unscale C x) • (v.1 • (f x).2.1 + v.2 • (f x).2.2) + fderiv ℝ lam x v • (f x).1

omit [CompleteSpace V] [Fact (1 ≤ p)] in
/-- Cut off inside the open strip, the values and derivatives are in `L^p` of the strip. -/
theorem memLp_cut (hlam : ContDiff ℝ ∞ lam) (hc : HasCompactSupport lam)
    (hs : tsupport lam ⊆ openStrip) (v : ℝ × ℝ) (e : Lp (V × V × V) p (puncturedMeasure C)) :
    MemLp (cutValue lam e) p (volume.restrict strip) ∧
      MemLp (cutDeriv C lam v e) p (volume.restrict strip) := by
  have he : MemLp (fun x => (e x : V × V × V)) p (volume.restrict strip) :=
    (Lp.memLp e).mono_measure (restrict_strip_le_puncturedMeasure C)
  have he₀ : MemLp (fun x => (e x).1) p (volume.restrict strip) :=
    (ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' he
  have he₁ : MemLp (fun x => (e x).2.1) p (volume.restrict strip) :=
    ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).comp_memLp' he
  have he₂ : MemLp (fun x => (e x).2.2) p (volume.restrict strip) :=
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).comp_memLp' he
  obtain ⟨Bl, hBl⟩ := hlam.continuous.bounded_above_of_compact_support hc
  obtain ⟨Bd, hBd⟩ := ((hlam.continuous_fderiv (by simp)).clm_apply
    continuous_const).bounded_above_of_compact_support (hc.fderiv_apply (𝕜 := ℝ) v)
  obtain ⟨Bu, hBu⟩ := hc.exists_bound_of_continuousOn (f := unscale C)
    ((Real.continuous_sqrt.comp_continuousOn continuousOn_puncturedDensity).mono fun x hx =>
      interior_strip_subset (interior_strip_eq_openStrip.symm ▸ hs hx))
  have hBu' : ∀ x, ‖lam x * unscale C x‖ ≤ Bl * |Bu| := fun x => by
    by_cases hx : x ∈ tsupport lam
    · rw [norm_mul]
      exact mul_le_mul (hBl x) ((hBu x hx).trans (le_abs_self _)) (norm_nonneg _)
        ((norm_nonneg _).trans (hBl x))
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hBl x)) (abs_nonneg _)
  refine ⟨he₀.of_le_mul (c := Bl)
    (hlam.continuous.aestronglyMeasurable.smul he₀.1) (.of_forall fun x => ?_), ?_⟩
  · rw [cutValue, norm_smul]
    exact mul_le_mul_of_nonneg_right (hBl x) (norm_nonneg _)
  have h₁ : MemLp (fun x => (lam x * unscale C x) • (v.1 • (e x).2.1 + v.2 • (e x).2.2)) p
      (volume.restrict strip) := by
    have hw := (he₁.const_smul v.1).add (he₂.const_smul v.2)
    refine hw.of_le_mul (c := Bl * |Bu|) ?_ (.of_forall fun x => ?_)
    · exact (hlam.continuous.aestronglyMeasurable.mul
        (measurable_scale C).2.aestronglyMeasurable).smul hw.1
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hBu' x) (norm_nonneg _)
  have h₂ : MemLp (fun x => fderiv ℝ lam x v • (e x).1) p (volume.restrict strip) := by
    refine he₀.of_le_mul (c := Bd)
      (((hlam.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.smul he₀.1) (.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hBd x) (norm_nonneg _)
  exact h₁.add h₂

/-- A cut off Sobolev map moved by a biholomorphism of the open strip, cut off again inside the
open strip, has the weak derivatives of its stored jets. -/
theorem hasWeakPartial_cut_moved (hlam : ContDiff ℝ ∞ lam) (hc : HasCompactSupport lam)
    (hs : tsupport lam ⊆ openStrip) (v : ℝ × ℝ) {n : Lp (V × V × V) p (volume.restrict strip)}
    (hn : n ∈ sobolevSpace V strip p) {T S : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T complexStrip) (hS : DifferentiableOn ℂ S complexStrip)
    (hTm : MapsTo T complexStrip complexStrip) (hSm : MapsTo S complexStrip complexStrip)
    (hST : LeftInvOn S T complexStrip) (hTS : LeftInvOn T S complexStrip) {θ : ℝ × ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {e : Lp (V × V × V) p (puncturedMeasure C)}
    (he : ∀ᵐ x ∂puncturedMeasure C, e x = jetPull (θ x) (scale C x • fderiv ℝ θ x)
      (scale C x * deriv T (Complex.equivRealProdCLM.symm x)) (n (holoMap T x))) :
    HasWeakPartial strip v (cutValue lam e) (cutDeriv C lam v e) := by
  obtain ⟨hu, huv⟩ := memLp_cut hlam hc hs v e
  have he' : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, _ :=
    (restrict_strip_absolutelyContinuous C).ae_le he
  have hm : ∀ L : (V × V × V) →L[ℝ] V, MemLp (fun x => L (n x)) p (volume.restrict strip) :=
    fun L => L.comp_memLp' (Lp.memLp n)
  refine hasWeakPartial_transfer (hm (ContinuousLinearMap.fst ℝ V (V × V)))
    (hm ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))))
    (hm ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))))
    hn.1 hn.2 hT hS hTm hSm hST hTS (H := fun x => lam x * θ x)
    (hlam.mul hθ).contDiffOn hu huv v (he'.mono fun x hx => ?_) (he'.mono fun x hx => ?_)
  · simp [cutValue, hx, mul_smul]
  · have hσ : unscale C x * scale C x = 1 := by rw [mul_comm]; exact (scale_spec C x).2.2
    dsimp only
    rw [fderiv_fun_mul (hlam.differentiable (by simp) x) (hθ.differentiable (by simp) x)]
    simp only [cutDeriv, hx, jetPull_apply, add_apply, smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
    have hl : (scale C x • fderiv ℝ θ x) v =
        v.1 * (scale C x * fderiv ℝ θ x (1, 0)) + v.2 * (scale C x * fderiv ℝ θ x (0, 1)) := by
      conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by
        ext <;> simp, map_add, map_smul, map_smul]
      simp
    have hθv : fderiv ℝ θ x v = unscale C x * (scale C x • fderiv ℝ θ x) v := by
      rw [smul_apply, smul_eq_mul, ← mul_assoc, hσ, one_mul]
    rw [hθv, hl]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    set a := deriv T (↑x.1 + ↑x.2 * Complex.I)
    match_scalars <;>
      first
      | ring1
      | linear_combination lam x * θ x * (v.1 * a.re - v.2 * a.im) * hσ
      | linear_combination lam x * θ x * (v.1 * a.im + v.2 * a.re) * hσ

variable {d : ℕ} {hC : IsSpaced C}

/-- Cut off inside the open strip, a section has the weak derivatives of its stored jets. -/
theorem hasWeakPartial_cut_section (hlam : ContDiff ℝ ∞ lam) (hc : HasCompactSupport lam)
    (hs : tsupport lam ⊆ openStrip) (v : ℝ × ℝ) (ξ : PuncturedSections d hC p) :
    HasWeakPartial strip v
      (cutValue lam (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)))
      (cutDeriv C lam v
        (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))) := by
  set η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C) :=
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
  set P : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C) → Prop :=
    fun e => HasWeakPartial strip v (cutValue lam e) (cutDeriv C lam v e)
  have hadd : ∀ a b, P a → P b → P (a + b) := fun a b ha hb => by
    have h : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, (a + b) x = (⇑a + ⇑b) x :=
      (restrict_strip_absolutelyContinuous C).ae_le (Lp.coeFn_add a b)
    refine (ha.add hb).congr (h.mono fun x hx => ?_) (h.mono fun x hx => ?_)
    · show cutValue lam a x + cutValue lam b x = cutValue lam (⇑(a + b)) x
      unfold cutValue
      rw [hx, Pi.add_apply, Prod.fst_add, smul_add]
    · show cutDeriv C lam v a x + cutDeriv C lam v b x = cutDeriv C lam v (⇑(a + b)) x
      unfold cutDeriv
      rw [hx, Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add]
      module
  have hzero : P 0 := by
    have h : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, _ :=
      (restrict_strip_absolutelyContinuous C).ae_le
      (Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
    refine (hasWeakPartial_zero strip v).congr (h.mono fun x hx => ?_) (h.mono fun x hx => ?_)
    · unfold cutValue
      rw [hx]
      simp
    · unfold cutDeriv
      rw [hx]
      simp
  obtain ⟨hm, hcs⟩ := mem_puncturedSpace.1 ξ.2
  show P η
  rw [← extend_restrict hC η]
  refine hadd _ _ ?_ (Finset.sum_induction _ P hadd hzero fun c _ => ?_)
  · refine hasWeakPartial_cut_moved hlam hc hs v hm.1 (T := id) (S := id) differentiableOn_id
      differentiableOn_id (mapsTo_id _) (mapsTo_id _) (fun _ _ => rfl) (fun _ _ => rfl)
      (contDiff_mainCut (P := hole) (contDiff_profile _ _) C) ?_
    filter_upwards [coeFn_mainExtend hC (mainRestrict hC η)] with x hx
    rw [hx, mainExtendField, deriv_id, holoMap_id, id]
  · refine hasWeakPartial_cut_moved hlam hc hs v (hcs c).1 (T := cornerMap c) (S := cornerInv c)
      (fun z hz => (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt)
      (fun w hw => (hasDerivAt_cornerInv hw).differentiableAt.differentiableWithinAt)
      mapsTo_cornerMap mapsTo_cornerInv cornerInv_cornerMap cornerMap_cornerInv
      (contDiff_punctureCut (P := outer) (contDiff_profile _ _) (c : ℝ)) ?_
    filter_upwards [coeFn_cornerExtend hC c (cornerRestrict hC c η), ae_mem_interior C] with x hx hs
    rw [hx, cornerExtendField, (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hs)).deriv]

/-- **Weak derivatives inside.**  Near every point of the open strip the representative of a
section has the stored derivatives, divided by the scale, as weak derivatives in `L^p`. -/
theorem exists_hasWeakPartial_rep (ξ : PuncturedSections d hC p) {z : ℝ × ℝ}
    (hz : z ∈ openStrip) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ openStrip ∧
      (HasWeakPartial U (1, 0) (rep ξ) (fun x => unscale C x •
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.1) ∧
        MemLp (fun x => unscale C x •
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.1) p
          (volume.restrict U)) ∧
      (HasWeakPartial U (0, 1) (rep ξ) (fun x => unscale C x •
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.2) ∧
        MemLp (fun x => unscale C x •
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.2) p
          (volume.restrict U)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_openStrip.mem_nhds hz)
  let b : ContDiffBump z := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hc : HasCompactSupport (b : ℝ × ℝ → ℝ) := b.hasCompactSupport
  have hs : tsupport (b : ℝ × ℝ → ℝ) ⊆ openStrip := b.tsupport_eq.trans_subset hball
  set U := Metric.ball z (δ / 2)
  have hUo : U ⊆ openStrip := (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (half_le_self hδ.le))).trans hball
  have hUs : U ⊆ strip := hUo.trans TR.openStrip_subset_strip
  have hone : ∀ x ∈ U, b x = 1 ∧ fderiv ℝ b x = 0 := fun x hx => by
    have h1 : ∀ y ∈ U, b y = 1 := fun y hy =>
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    refine ⟨h1 x hx, ?_⟩
    have he : (b : ℝ × ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) h1
    rw [he.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have hmU : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict U, x ∈ U :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hrep := ae_restrict_of_ae_restrict_of_subset hUs
    ((restrict_strip_absolutelyContinuous C).ae_le (rep_ae_eq ξ))
  have key : ∀ (v : ℝ × ℝ) (g : ℝ × ℝ → Fin d → ℂ),
      (∀ x, g x = unscale C x • (v.1 •
        ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.1 +
        v.2 • ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure C)) x).2.2)) →
      HasWeakPartial U v (rep ξ) g ∧ MemLp g p (volume.restrict U) := fun v g hg => by
    have hd : cutDeriv C b v
        (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
        =ᵐ[volume.restrict U] g := hmU.mono fun x hx => by
      simp [cutDeriv, (hone x hx).1, (hone x hx).2, hg]
    refine ⟨((hasWeakPartial_cut_section b.contDiff hc hs v ξ).mono hUs).congr ?_ hd,
      ((memLp_cut b.contDiff hc hs v _).2.mono_measure
        (Measure.restrict_mono hUs le_rfl)).ae_eq hd⟩
    filter_upwards [hmU, hrep] with x hx hr
    rw [cutValue, (hone x hx).1, one_smul, hr]
  exact ⟨U, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hδ), hUo,
    key (1, 0) _ fun x => by simp, key (0, 1) _ fun x => by simp⟩

end FloerAnalysis.Punctured
