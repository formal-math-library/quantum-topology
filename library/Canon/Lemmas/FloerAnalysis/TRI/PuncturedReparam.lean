/-
Linear changes of the parameters of coefficients on the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff

/-!
# Linear changes of parameters

Coefficients on the punctured strip read through a continuous linear map of parameters are again
coefficients, over the preimage of the parameters.

## Main results

* `FloerAnalysis.Punctured.IsPuncturedCoeff.comp_clm`: the coefficients after the change.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Punctured

variable {C : Finset ℝ} {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {U : Set P} {ρ : ℝ}

/-- Fibre bounds pass through a linear change of the parameters. -/
theorem HasFibreBounds.comp_clm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → P × E → G}
    (h : HasFibreBounds C U ρ f) (hU : IsOpen U)
    (hf : ∀ x ∈ puncturedStrip C, ContDiffOn ℝ ∞ (f x) (U ×ˢ ball 0 ρ)) (L : Q →L[ℝ] P) :
    HasFibreBounds C (L ⁻¹' U) ρ fun x z => f x (L z.1, z.2) := by
  intro K hKU hK r hr n
  set M : Q × E →L[ℝ] P × E := L.prodMap (ContinuousLinearMap.id ℝ E)
  obtain ⟨B, hB⟩ := h (L '' K) (image_subset_iff.2 hKU) (hK.image L.continuous) r hr n
  refine ⟨max B 0 * ‖M‖ ^ n, fun x hx z hz => ?_⟩
  have hS : IsOpen (U ×ˢ ball (0 : E) ρ) := hU.prod isOpen_ball
  have hzS : M z ∈ U ×ˢ ball (0 : E) ρ := ⟨hKU hz.1, closedBall_subset_ball hr hz.2⟩
  have hpre : IsOpen (M ⁻¹' (U ×ˢ ball (0 : E) ρ)) := hS.preimage M.continuous
  show ‖iteratedFDeriv ℝ n (f x ∘ M) z‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen n hpre hzS,
    M.iteratedFDerivWithin_comp_right (hf x hx) hS.uniqueDiffOn hpre.uniqueDiffOn hzS
      (by exact_mod_cast le_top),
    iteratedFDerivWithin_of_isOpen n hS hzS]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin]
  exact mul_le_mul_of_nonneg_right
    ((hB x hx (M z) ⟨mem_image_of_mem L hz.1, hz.2⟩).trans (le_max_left _ _)) (by positivity)

variable {d : ℕ} {R : ℝ} {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}

/-- **Coefficients read through a linear map of parameters.** -/
theorem IsPuncturedCoeff.comp_clm (h : IsPuncturedCoeff C U ρ R a b) (L : Q →L[ℝ] P) :
    IsPuncturedCoeff C (L ⁻¹' U) ρ R (fun x z => a x (L z.1, z.2))
      fun x z => b x (L z.1, z.2) := by
  have hm : MapsTo (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => (q.1, L q.2.1, q.2.2))
      (puncturedStrip C ×ˢ (L ⁻¹' U) ×ˢ ball 0 ρ) (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) :=
    fun q hq => ⟨hq.1, hq.2.1, hq.2.2⟩
  have hL : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => (q.1, L q.2.1, q.2.2) :=
    contDiff_fst.prodMk ((L.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hι : ∀ x ∈ puncturedStrip C, MapsTo (fun q : P × (Fin d → ℂ) => (x, q))
      (U ×ˢ ball 0 ρ) (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) := fun x hx q hq => ⟨hx, hq⟩
  have ha : ∀ x ∈ puncturedStrip C, ContDiffOn ℝ ∞ (a x) (U ×ˢ ball 0 ρ) := fun x hx =>
    h.contDiffOn_lead.comp (contDiff_const.prodMk contDiff_id).contDiffOn (hι x hx)
  have hb : ∀ x ∈ puncturedStrip C, ContDiffOn ℝ ∞ (b x) (U ×ˢ ball 0 ρ) := fun x hx =>
    h.contDiffOn_zero.comp (contDiff_const.prodMk contDiff_id).contDiffOn (hι x hx)
  exact
    { isOpen := h.isOpen.preimage L.continuous
      radius_pos := h.radius_pos
      contDiffOn_lead := h.contDiffOn_lead.comp hL.contDiffOn hm
      contDiffOn_zero := h.contDiffOn_zero.comp hL.contDiffOn hm
      bounded_lead := h.bounded_lead.comp_clm h.isOpen ha L
      bounded_main := h.bounded_main.comp_clm h.isOpen
        (fun x hx => (hb x hx).const_smul _) L
      bounded_corner := fun c hc => (h.bounded_corner c hc).comp_clm h.isOpen
        (fun x hx => ((((hb x hx).const_smul
          (cornerDeriv c (Complex.equivRealProdCLM.symm x))⁻¹.re).sub
          (((ha x hx).clm_apply (hb x hx)).const_smul
            (cornerDeriv c (Complex.equivRealProdCLM.symm x))⁻¹.im)).const_smul
          (punctureCut hole c x)).congr fun z _ => rfl) L
      end_zero := fun x hx ht q hq => h.end_zero x hx ht (L q) hq
      corner_zero := fun c hc x hx hxs q hq => h.corner_zero c hc x hx hxs (L q) hq
      sq_lead := fun x hx z hz => h.sq_lead x hx (L z.1, z.2) hz
      totallyReal := fun x hx he z hz => h.totallyReal x hx he (L z.1, z.2) hz }

end FloerAnalysis.Punctured
