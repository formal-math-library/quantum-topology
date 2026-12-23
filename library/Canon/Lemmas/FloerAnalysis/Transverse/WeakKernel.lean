/-
Weak solutions of linear Cauchy-Riemann equations on the strip are sections.
-/
import Canon.Lemmas.FloerAnalysis.TR.Augmented
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Canon.Lemmas.FloerAnalysis.Transverse.ComplexCoordinate

/-!
# Weak solutions on the strip

A square-integrable field on the strip which is orthogonal to the values of the adjoint of
`∂/∂s + J ∂/∂t + B` is a solution of class `W^{1,p}`, with real values on the edges. In complex
coordinates it solves an equation with `i` in the place of `J`, so it is in `L⁴`, then bounded, and
then it has partial derivatives in `L^p`.

## Main result

* `FloerAnalysis.Transverse.exists_linOperator_eq_zero`
-/

open FloerAnalysis.Gauge FloerAnalysis.LP FloerAnalysis.TR HeegaardFloer MeasureTheory Set
open Complex (I)
open scoped ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Transverse

variable {d : ℕ} {J B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {y y₁ y₂ : ℝ × ℝ → Fin d → ℂ}

/-- A weakly differentiable field orthogonal to the values of the adjoint solves the equation. -/
private theorem ae_eq_zero_of_hasWeakPartial {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hy : MemLp y q (volume.restrict strip)) (hy₁ : MemLp y₁ q (volume.restrict strip))
    (hy₂ : MemLp y₂ q (volume.restrict strip)) (h₁ : HasWeakPartial strip (1, 0) y y₁)
    (h₂ : HasWeakPartial strip (0, 1) y y₂)
    (h : ∀ w g, IsAdjointTest (fun η q => fderiv ℝ η q (1, 0) + J q (fderiv ℝ η q (0, 1)) +
      B q (η q)) w g → ∫ q in strip, g q (y q) = 0) :
    ∀ᵐ x ∂volume.restrict strip, y₁ x + J x (y₂ x) + B x (y x) = 0 := by
  have hq : 1 ≤ q := Fact.out
  have hJy₂ := memLp_apply_of_bounds hJ hy₂
  have hBy := memLp_apply_of_bounds hB hy
  have hJ' := memLp_apply_of_bounds (hasUniformDerivBounds_fderivWithin_apply hJ (0, 1)) hy
  obtain ⟨P, hP, hPJ⟩ : ∃ P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ P ∧
      ∀ x ∈ strip, P x = J x ∧ fderiv ℝ P x = fderivWithin ℝ J strip x :=
    exists_extension_strip (hJ.1 ())
  have h₃ := (hasWeakPartial_clm_apply (U := strip) (U' := strip) (K := univ)
    CR.measurableSet_strip Subset.rfl isClosed_univ (by simp) hP (by simp)
    (hy.locallyIntegrable hq) h₂).congr (f' := fun x => J x (y x))
      (g' := fun x => J x (y₂ x) + fderivWithin ℝ J strip x (0, 1) (y x))
      (CR.ae_mem_strip.mono fun x hx => by simp only [(hPJ x hx).1])
      (CR.ae_mem_strip.mono fun x hx => by simp only [(hPJ x hx).1, (hPJ x hx).2])
  rw [← restrict_openStrip]
  refine (ae_restrict_iff' isOpen_openStrip.measurableSet).2
    (isOpen_openStrip.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((locallyIntegrableOn_of_locallyIntegrable_restrict (((hy₁.add hJy₂).add
        hBy).locallyIntegrable hq)).mono_set openStrip_subset_strip) fun ψ hψ hψc hψs => ?_)
  have hψi : tsupport ψ ⊆ interior strip := by
    rw [strip, CR.interior_strip]
    exact hψs
  obtain ⟨a1, a2, a3⟩ := h₁ ψ hψ hψc hψi
  obtain ⟨b1, b2, b3⟩ := h₃ ψ hψ hψc hψi
  beta_reduce at b1 b2 b3
  have c : IntegrableOn (fun x => ψ x • (B x (y x) - fderivWithin ℝ J strip x (0, 1) (y x)))
    strip := integrableOn_smul_of_memLp hψ.continuous hψc (hBy.sub hJ')
  have i1 : IntegrableOn (fun x => fderiv ℝ ψ x (1, 0) • y x + fderiv ℝ ψ x (0, 1) • J x (y x))
    strip := a2.add b2
  have i2 : IntegrableOn (fun x => ψ x • (B x (y x) - fderivWithin ℝ J strip x (0, 1) (y x)) -
    (fderiv ℝ ψ x (1, 0) • y x + fderiv ℝ ψ x (0, 1) • J x (y x))) strip := c.sub i1
  have i3 : IntegrableOn (fun x => ψ x • y₁ x + ψ x • (J x (y₂ x) +
    fderivWithin ℝ J strip x (0, 1) (y x))) strip := a1.add b1
  have key : ∫ x in strip, ψ x • (y₁ x + J x (y₂ x) + B x (y x)) =
      ∫ x in strip, (ψ x • (B x (y x) - fderivWithin ℝ J strip x (0, 1) (y x)) -
        (fderiv ℝ ψ x (1, 0) • y x + fderiv ℝ ψ x (0, 1) • J x (y x))) := by
    rw [integral_sub c i1, integral_add a2 b2, sub_eq_add_neg, neg_add, ← a3, ← b3,
      ← integral_add a1 b1, ← integral_add c i3]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    module
  have h0 (l : (Fin d → ℂ) →L[ℝ] ℝ) : l (∫ x, ψ x • (y₁ x + J x (y₂ x) + B x (y x))) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := strip) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (interior_subset (hψi h)), zero_smul], key,
      ← l.integral_comp_comm i2]
    have h1 (s t : ℝ) (hs : s = 0 ∨ s = 1) : ψ (s, t) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => by
        have h2 : 0 < s ∧ s < 1 := (hψs h).1
        rcases hs with rfl | rfl
        exacts [h2.1.false, h2.2.false]
    refine Eq.trans ?_ (h _ _ (isAdjointTest_adjointValue (w := fun x => ψ x • l)
      ((hJ.1 ()).of_le (by simp)) (hB.1 ()).continuousOn (hψ.smul contDiff_const) hψc.smul_right
      fun t v hv => by simp [h1]))
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h2 (u : ℝ × ℝ) : fderiv ℝ (fun x => ψ x • l) x u = fderiv ℝ ψ x u • l :=
      congrArg (fun L : ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ => L u)
        ((hψ.differentiable (by simp) x).hasFDerivAt.smul_const l).fderiv
    simp only [adjointValue, h2, map_sub, map_add, map_smul, smul_eq_mul, add_apply, sub_apply,
      neg_apply, smul_apply, ContinuousLinearMap.comp_apply]
    ring
  exact funext fun k => Complex.ext (h0 (Complex.reCLM.comp (.proj k)))
    (h0 (Complex.imCLM.comp (.proj k)))

/-- Square-integrable and bounded fields are in `L^p`. -/
private theorem memLp_of_memLp_two {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤)
    (hy : MemLp y 2 (volume.restrict strip)) (hy' : MemLp y ⊤ (volume.restrict strip)) :
    MemLp y p (volume.restrict strip) := by
  have hp0 : p ≠ 0 := (two_pos.trans_le hp).ne'
  have hr : 0 ≤ p.toReal - 2 := sub_nonneg.2 (by simpa using ENNReal.toReal_mono hp' hp)
  refine ⟨hy.1, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp').2 ?_⟩
  have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero (by simp)).1
    hy.eLpNorm_lt_top
  have h3 : ∀ᵐ x ∂volume.restrict strip, ‖y x‖ₑ ≤ eLpNorm y ⊤ (volume.restrict strip) := by
    rw [eLpNorm_exponent_top]
    exact enorm_ae_le_eLpNormEssSup _ _
  calc ∫⁻ x in strip, ‖y x‖ₑ ^ p.toReal
      ≤ ∫⁻ x in strip, eLpNorm y ⊤ (volume.restrict strip) ^ (p.toReal - 2) *
          ‖y x‖ₑ ^ (2 : ℝ≥0∞).toReal := by
        refine lintegral_mono_ae (h3.mono fun x hx => ?_)
        rw [← sub_add_cancel p.toReal 2, ENNReal.rpow_add_of_nonneg _ _ hr two_pos.le,
          sub_add_cancel, ENNReal.toReal_ofNat]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow hx hr) _
    _ = _ := lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr hy'.eLpNorm_ne_top)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr hy'.eLpNorm_ne_top) h2

/-- A weak solution with values in `L⁴` is bounded. -/
private theorem memLp_top_of_isRealWeakSolution {f g : ℝ × ℝ → Fin d → ℂ}
    (h : IsRealWeakSolution f g) (hf : MemLp f 4 (volume.restrict strip))
    (hg : MemLp g 4 (volume.restrict strip)) : MemLp f ⊤ (volume.restrict strip) := by
  obtain ⟨a, b, ha, hb, h₁, h₂, -⟩ := h.exists_weakPartials (by norm_num) (by simp) hf hg
  obtain ⟨C, hC⟩ := exists_continuous_rep_strip (V := Fin d → ℂ) (p := 4) (by norm_num) (by simp)
  obtain ⟨u, hu, hfu, hb', -⟩ := hC f a b hf ha hb h₁ h₂
  have h3 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C)) (ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, ha.eLpNorm_ne_top⟩, hb.eLpNorm_ne_top⟩)
  exact (memLp_top_of_bound (CR.aestronglyMeasurable_strip hu) _ (CR.ae_mem_strip.mono fun x hx =>
    (toReal_enorm (u x)).symm.trans_le (ENNReal.toReal_mono h3 (hb' x hx)))).ae_eq hfu.symm

/-- **Weak solutions are sections**: a square-integrable field on the strip that is orthogonal to
the values of the adjoint of `∂/∂s + J ∂/∂t + B` is a solution of class `W^{1,p}`, real on the
edges. -/
theorem exists_linOperator_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hsq : ∀ x ∈ strip, ∀ v, J x (J x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (J x v)‖))
    (hy : MemLp y 2 (volume.restrict strip))
    (h : ∀ w g, IsAdjointTest (fun η q => fderiv ℝ η q (1, 0) + J q (fderiv ℝ η q (0, 1)) +
      B q (η q)) w g → ∫ q in strip, g q (y q) = 0) :
    ∃ η : StripSections d p, linOperator J B η = 0 ∧ y =ᵐ[volume.restrict strip] CR.rep η := by
  obtain ⟨ρ, E, C, hρ, hρ0, hρ1, hE, hEC, hEJ⟩ := exists_edgeInverse hJ hsq hinj
  have hQ₀ := isComplexCoordinate_edgeCoordinate hJ hsq
  have hQ₁ := isComplexCoordinate_cutoff hJ hsq hρ hρ0 hρ1 (realPart d)
  have hQ₂ := isComplexCoordinate_cutoff hJ hsq hρ hρ0 hρ1 (imagPart d)
  obtain ⟨g₀, hw₀, hm₀⟩ := hQ₀.isRealWeakSolution hJ hB hy h
  obtain ⟨g₁, hw₁, hm₁⟩ := hQ₁.isRealWeakSolution hJ hB hy h
  obtain ⟨g₂, hw₂, hm₂⟩ := hQ₂.isRealWeakSolution hJ hB hy h
  set f₀ : ℝ × ℝ → Fin d → ℂ := fun x => edgeCoordinate (J x) (y x)
  set f₁ : ℝ × ℝ → Fin d → ℂ := fun x => (ρ x.1 • (realPart d - I • (realPart d).comp (J x))) (y x)
  set f₂ : ℝ × ℝ → Fin d → ℂ := fun x => (ρ x.1 • (imagPart d - I • (imagPart d).comp (J x))) (y x)
  have hf (x : ℝ × ℝ) (hx : x ∈ strip) :
      E x (f₀ x) + (realPart d (f₁ x) + mulI d (realPart d (f₂ x))) = y x := by
    simp only [f₀, hEJ x hx]
    ext k
    refine Complex.ext ?_ ?_ <;> simp [f₁, f₂] <;> ring
  have hmem {q : ℝ≥0∞} (h0 : MemLp f₀ q (volume.restrict strip))
      (h1 : MemLp f₁ q (volume.restrict strip)) (h2 : MemLp f₂ q (volume.restrict strip)) :
      MemLp y q (volume.restrict strip) :=
    ((memLp_apply hE.continuousOn (fun x hx => (hEC x hx).1) h0).add
      (((realPart d).comp_memLp' h1).add (((mulI d).comp (realPart d)).comp_memLp' h2))).ae_eq
      (CR.ae_mem_strip.mono hf)
  -- the field is in `L⁴`, bounded, and in `L^p`
  have hy4 : MemLp y 4 (volume.restrict strip) := by
    obtain ⟨-, -, -, -, -, -, h0⟩ :=
      hw₀.exists_weakPartials le_rfl (by simp) (hm₀ 2 hy).1 (hm₀ 2 hy).2
    obtain ⟨-, -, -, -, -, -, h1⟩ :=
      hw₁.exists_weakPartials le_rfl (by simp) (hm₁ 2 hy).1 (hm₁ 2 hy).2
    obtain ⟨-, -, -, -, -, -, h2⟩ :=
      hw₂.exists_weakPartials le_rfl (by simp) (hm₂ 2 hy).1 (hm₂ 2 hy).2
    exact hmem (h0 rfl) (h1 rfl) (h2 rfl)
  have hyp : MemLp y p (volume.restrict strip) := memLp_of_memLp_two hp.le hp' hy
    (hmem (memLp_top_of_isRealWeakSolution hw₀ (hm₀ 4 hy4).1 (hm₀ 4 hy4).2)
      (memLp_top_of_isRealWeakSolution hw₁ (hm₁ 4 hy4).1 (hm₁ 4 hy4).2)
      (memLp_top_of_isRealWeakSolution hw₂ (hm₂ 4 hy4).1 (hm₂ 4 hy4).2))
  -- its partial derivatives
  obtain ⟨a₁, a₂, ha₁, ha₂, ha₁', ha₂', -⟩ :=
    hw₀.exists_weakPartials hp.le hp' (hm₀ p hyp).1 (hm₀ p hyp).2
  obtain ⟨b₁, b₂, hb₁, hb₂, hb₁', hb₂', -⟩ :=
    hw₁.exists_weakPartials hp.le hp' (hm₁ p hyp).1 (hm₁ p hyp).2
  obtain ⟨c₁, c₂, hc₁, hc₂, hc₁', hc₂', -⟩ :=
    hw₂.exists_weakPartials hp.le hp' (hm₂ p hyp).1 (hm₂ p hyp).2
  obtain ⟨P, hP, hPE⟩ : ∃ P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ P ∧
      ∀ x ∈ strip, P x = E x ∧ fderiv ℝ P x = fderivWithin ℝ E strip x := exists_extension_strip hE
  have key {v : ℝ × ℝ} {a b c : ℝ × ℝ → Fin d → ℂ} (ha : MemLp a p (volume.restrict strip))
      (hb : MemLp b p (volume.restrict strip)) (hc : MemLp c p (volume.restrict strip))
      (ha' : HasWeakPartial strip v f₀ a) (hb' : HasWeakPartial strip v f₁ b)
      (hc' : HasWeakPartial strip v f₂ c) :
      ∃ y', MemLp y' p (volume.restrict strip) ∧ HasWeakPartial strip v y y' := by
    have h1 := hasWeakPartial_clm_apply (U := strip) (U' := strip) (K := univ)
      CR.measurableSet_strip Subset.rfl isClosed_univ (by simp) hP (by simp)
      ((hm₀ p hyp).1.locallyIntegrable Fact.out) ha'
    have h2 : ContinuousOn (fun x => fderivWithin ℝ E strip x v) strip :=
      ((hE.of_le (by simp)).continuousOn_fderivWithin uniqueDiffOn_strip le_rfl).clm_apply
        continuousOn_const
    have h3 := (memLp_apply hE.continuousOn (fun x hx => (hEC x hx).1) ha).add (memLp_apply h2
      (fun x hx => ContinuousLinearMap.le_of_opNorm_le _ (hEC x hx).2 v) (hm₀ p hyp).1)
    refine ⟨_, (h3.ae_eq (CR.ae_mem_strip.mono fun x hx => ?_)).add
      (((realPart d).comp_memLp' hb).add (((mulI d).comp (realPart d)).comp_memLp' hc)),
      (h1.add ((hb'.clm_comp (realPart d)).add (hc'.clm_comp ((mulI d).comp (realPart d))))).congr
        (CR.ae_mem_strip.mono fun x hx => ?_) .rfl⟩
    · simp [(hPE x hx).1, (hPE x hx).2]
    · simpa [(hPE x hx).1] using hf x hx
  obtain ⟨y₁, hy₁, hy₁'⟩ := key ha₁ hb₁ hc₁ ha₁' hb₁' hc₁'
  obtain ⟨y₂, hy₂, hy₂'⟩ := key ha₂ hb₂ hc₂ ha₂' hb₂' hc₂'
  -- the section
  obtain ⟨_, hC⟩ := exists_continuous_rep_strip (V := Fin d → ℂ) hp hp'
  obtain ⟨u, hu, hyu, -⟩ := hC y y₁ y₂ hyp hy₁ hy₂ hy₁' hy₂'
  have hur (t : ℝ) : u (0, t) ∈ CR.realSubspace d ∧ u (1, t) ∈ CR.realSubspace d := by
    have h1 := hw₀.im_eq_zero hp hp' (hm₀ p hyp).1 (hm₀ p hyp).2
      (u := fun x => edgeCoordinate (J x) (u x)) ((hQ₀.bounds.1 ()).continuousOn.clm_apply hu)
      (hyu.mono fun x hx => by simp only [f₀, hx]) t
    exact ⟨fun k => by simpa [edgeCoordinate_apply] using (h1 k).1,
      fun k => by simpa [edgeCoordinate_apply] using (h1 k).2⟩
  have hm : MemLp (fun x => (y x, y₁ x, y₂ x)) p (volume.restrict strip) :=
    memLp_prod_iff.2 ⟨hyp, memLp_prod_iff.2 ⟨hy₁, hy₂⟩⟩
  have hmc := hm.coeFn_toLp
  have h1 : (fun x => (hm.toLp _ x).1) =ᵐ[volume.restrict strip] y :=
    hmc.mono fun x hx => congrArg Prod.fst hx
  have h2 : (fun x => (hm.toLp _ x).2.1) =ᵐ[volume.restrict strip] y₁ :=
    hmc.mono fun x hx => congrArg (fun z => z.2.1) hx
  have h3 : (fun x => (hm.toLp _ x).2.2) =ᵐ[volume.restrict strip] y₂ :=
    hmc.mono fun x hx => congrArg (fun z => z.2.2) hx
  let η : StripSections d p := ⟨hm.toLp _, ⟨hy₁'.congr h1.symm h2.symm, hy₂'.congr h1.symm h3.symm⟩,
    u, hu, h1.trans hyu, hur⟩
  refine ⟨η, Lp.eq_zero_iff_ae_eq_zero.2 ?_, h1.symm.trans (CR.rep_ae_eq η)⟩
  obtain ⟨M, hM⟩ := hJ.2 0 le_top
  obtain ⟨N, hN⟩ := hB.2 0 le_top
  refine (linOperator_ae_eq (hJ.1 ()).continuousOn (hB.1 ()).continuousOn ⟨max M N, fun x hx =>
    ⟨?_, ?_⟩⟩ η).trans ?_
  · exact ((norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (f := J)).symm.trans_le (hM () x hx)).trans
      (le_max_left _ _)
  · exact ((norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (f := B)).symm.trans_le (hN () x hx)).trans
      (le_max_right _ _)
  · filter_upwards [ae_eq_zero_of_hasWeakPartial hJ hB hyp hy₁ hy₂ hy₁' hy₂' h, hmc] with x hx hx'
    exact (congrArg (fun z : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) =>
      z.2.1 + J x z.2.2 + B x z.1) hx').trans hx

end FloerAnalysis.Transverse
