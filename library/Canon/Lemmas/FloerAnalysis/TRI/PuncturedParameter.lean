/-
Coefficients on a punctured strip with the parameters pulled back along a linear map.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPieces

/-!
# Linear changes of parameters

Coefficients on a punctured strip with parameters in `U` give coefficients with parameters in
`L ⁻¹ U` for a continuous linear map `L` of parameters: the derivatives in the parameter and the
value grow by powers of the norm of `L` only.  The equation at a fixed height of a family over
rectangles is such a pull back of that with the height free.

## Main results

* `FloerAnalysis.Punctured.IsPuncturedCoeff.comp_parameter`: the pull back.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {C : Finset ℝ} {U : Set P} {ρ : ℝ}

/-- Bounds on the derivatives of smooth maps pass to the parameters pulled back. -/
theorem HasFibreBounds.comp_parameter {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × ℝ → P × (Fin d → ℂ) → G} (h : HasFibreBounds C U ρ f) (hU : IsOpen U)
    (hf : ∀ x ∈ puncturedStrip C, ContDiffOn ℝ ∞ (f x) (U ×ˢ ball 0 ρ)) (L : Q →L[ℝ] P) :
    HasFibreBounds C (L ⁻¹' U) ρ fun x z => f x (L z.1, z.2) := by
  intro K hK hKc r hr n
  obtain ⟨B, hB⟩ := h (L '' K) (image_subset_iff.2 hK) (hKc.image L.continuous) r hr n
  set L' : Q × (Fin d → ℂ) →L[ℝ] P × (Fin d → ℂ) :=
    L.prodMap (ContinuousLinearMap.id ℝ _) with hL'
  refine ⟨max B 0 * ‖L'‖ ^ n, fun x hx z hz => ?_⟩
  have hO : IsOpen (U ×ˢ ball (0 : Fin d → ℂ) ρ) := hU.prod isOpen_ball
  have hO' : IsOpen (L' ⁻¹' (U ×ˢ ball (0 : Fin d → ℂ) ρ)) := hO.preimage L'.continuous
  have hz' : L' z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ :=
    ⟨hK hz.1, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.2).trans_lt hr)⟩
  have he : iteratedFDeriv ℝ n (fun z => f x (L z.1, z.2)) z =
      (iteratedFDeriv ℝ n (f x) (L' z)).compContinuousLinearMap fun _ => L' := by
    rw [← iteratedFDerivWithin_of_isOpen n hO' hz', ← iteratedFDerivWithin_of_isOpen n hO hz']
    have hn : ContDiffOn ℝ (n : WithTop ℕ∞) (f x) (U ×ˢ ball (0 : Fin d → ℂ) ρ) :=
      (hf x hx).of_le (by exact_mod_cast le_top)
    have key := L'.iteratedFDerivWithin_comp_right hn hO.uniqueDiffOn hO'.uniqueDiffOn hz'
      (le_refl (n : WithTop ℕ∞))
    exact key
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmem : L' z ∈ (L '' K) ×ˢ closedBall (0 : Fin d → ℂ) r := by
    rw [show L' z = (L z.1, z.2) from rfl]
    exact ⟨mem_image_of_mem L hz.1, hz.2⟩
  have hle : ‖iteratedFDeriv ℝ n (f x) (L' z)‖ ≤ max B 0 :=
    (hB x hx (L' z) hmem).trans (le_max_left B 0)
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg L') n)

variable {R : ℝ} {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}

/-- **Coefficients with the parameters pulled back.** -/
theorem IsPuncturedCoeff.comp_parameter (h : IsPuncturedCoeff C U ρ R a b) (L : Q →L[ℝ] P) :
    IsPuncturedCoeff C (L ⁻¹' U) ρ R (fun x z => a x (L z.1, z.2))
      fun x z => b x (L z.1, z.2) := by
  have hmap : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => (q.1, L q.2.1, q.2.2) :=
    contDiff_fst.prodMk ((L.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have ha : ∀ x ∈ puncturedStrip C, ContDiffOn ℝ ∞ (a x) (U ×ˢ ball 0 ρ) := fun x hx =>
    h.contDiffOn_lead.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hx, hz⟩
  have hb : ∀ x ∈ puncturedStrip C, ContDiffOn ℝ ∞ (b x) (U ×ˢ ball 0 ρ) := fun x hx =>
    h.contDiffOn_zero.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hx, hz⟩
  exact
    { isOpen := h.isOpen.preimage L.continuous
      radius_pos := h.radius_pos
      contDiffOn_lead := h.contDiffOn_lead.comp hmap.contDiffOn fun q hq => ⟨hq.1, hq.2.1, hq.2.2⟩
      contDiffOn_zero := h.contDiffOn_zero.comp hmap.contDiffOn fun q hq => ⟨hq.1, hq.2.1, hq.2.2⟩
      bounded_lead := h.bounded_lead.comp_parameter h.isOpen ha L
      bounded_main := h.bounded_main.comp_parameter h.isOpen
        (fun x hx => (hb x hx).const_smul (mainCut hole C x)) L
      bounded_corner := fun c hc => (h.bounded_corner c hc).comp_parameter h.isOpen
        (fun x hx => by
          refine ContDiffOn.const_smul (punctureCut hole c x) ?_
          set κ := (cornerDeriv c (Complex.equivRealProdCLM.symm x))⁻¹
          show ContDiffOn ℝ ∞ (fun z => κ.re • b x z - κ.im • a x z (b x z)) _
          exact ((hb x hx).const_smul κ.re).sub
            (((ha x hx).clm_apply (hb x hx)).const_smul κ.im)) L
      end_zero := fun x hx ht q hq => h.end_zero x hx ht (L q) hq
      corner_zero := fun c hc x hx hs q hq => h.corner_zero c hc x hx hs (L q) hq
      sq_lead := fun x hx z hz => h.sq_lead x hx (L z.1, z.2) hz
      totallyReal := fun x hx hxe z hz => h.totallyReal x hx hxe (L z.1, z.2) hz }

end FloerAnalysis.Punctured
