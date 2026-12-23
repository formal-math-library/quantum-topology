/-
A holomorphic strip between two Lagrangian subspaces with both ends at their intersection.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Strips in a chart with both ends at the origin

Let `u` solve `∂u/∂s + A ∂u/∂t = 0` on the strip, with values in a normed space with a constant
alternating form `Ω` that tames `A` and vanishes on the two subspaces in which the two edges lie.
Since `Ω (u_s, u_t)` is half the divergence of `(Ω (u, u_t), -Ω (u, u_s))`, the energy of a box
is a sum of terms at its two horizontal sides, so a strip with bounded derivative which tends to
zero at both ends is zero.

## Main results

* `FloerAnalysis.two_mul_integral_tame_eq`: the action identity on a box.
* `FloerAnalysis.eq_zero_of_tamed_strip`: such a strip is zero.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivatives within the closed strip are unique. -/
theorem uniqueDiffOn_Icc_prod_univ : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- The open strip is a neighbourhood of its points within the closed one. -/
theorem Icc_prod_univ_mem_nhds {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)

/-- Where a map of the strip takes values in a set on which `Ω v` vanishes along the edge
`s = σ`, so does its derivative along the edge. -/
theorem apply_fderivWithin_edge_eq_zero {u : ℝ × ℝ → E} (ℓ : E →L[ℝ] ℝ) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ))
    (h : ∀ t, ℓ (u (σ, t)) = 0) (t : ℝ) :
    ℓ (fderivWithin ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) (σ, t) (0, 1)) = 0 := by
  have hd := ((hu.differentiableOn (by norm_num)) (σ, t) ⟨hσ, mem_univ t⟩).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun t' : ℝ => ((σ, t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) univ t :=
    (hasDerivWithinAt_const t univ σ).prodMk (hasDerivWithinAt_id t univ)
  have hcomp := hd.comp_hasDerivWithinAt t hc fun t' _ => show ((σ, t') : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) from ⟨hσ, mem_univ t'⟩
  have hl := (ℓ.hasFDerivAt.comp_hasDerivWithinAt t hcomp).hasDerivAt univ_mem
  have h0 : (⇑ℓ ∘ u ∘ fun t' : ℝ => ((σ, t') : ℝ × ℝ)) = fun _ => (0 : ℝ) := funext h
  rw [h0] at hl
  exact hl.unique (hasDerivAt_const t (0 : ℝ))

/-- The action identity: twice the integral of `Ω (u_s, u_t)` over a box of the strip is the
difference of `∫ Ω (u, u_s)` at its two horizontal sides, when the edges lie in subspaces on
which `Ω` vanishes. -/
theorem two_mul_integral_tame_eq {u : ℝ × ℝ → E} (Ω : E →L[ℝ] E →L[ℝ] ℝ)
    (hΩ : ∀ v, Ω v v = 0) {L₀ L₁ : Submodule ℝ E}
    (hL₀ : ∀ v ∈ L₀, ∀ w ∈ L₀, Ω v w = 0) (hL₁ : ∀ v ∈ L₁, ∀ w ∈ L₁, Ω v w = 0)
    (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ))
    (h₀ : ∀ t, u (0, t) ∈ L₀) (h₁ : ∀ t, u (1, t) ∈ L₁) {a b : ℝ} (hab : a ≤ b) :
    2 * (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc a b,
        Ω (fderivWithin ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) z (1, 0))
          (fderivWithin ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) z (0, 1))) =
      (∫ s in (0 : ℝ)..1,
          Ω (u (s, a)) (fderivWithin ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) (s, a) (1, 0))) -
        ∫ s in (0 : ℝ)..1,
          Ω (u (s, b)) (fderivWithin ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) (s, b) (1, 0)) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set Du := fderivWithin ℝ u S with hDu
  have hDc : ContinuousOn Du S := hu.continuousOn_fderivWithin uniqueDiffOn_Icc_prod_univ
    (by norm_num)
  have hD : ∀ v, ContinuousOn (fun z => Du z v) S := fun v => hDc.clm_apply continuousOn_const
  have huc : ContinuousOn u S := hu.continuousOn
  set f : ℝ × ℝ → ℝ := fun z => Ω (u z) (Du z (0, 1)) with hf
  set g : ℝ × ℝ → ℝ := fun z => -Ω (u z) (Du z (1, 0)) with hg
  set h : ℝ × ℝ → ℝ := fun z => 2 * Ω (Du z (1, 0)) (Du z (0, 1)) with hh
  have hΩ' : ContinuousOn (fun z => Ω (u z)) S := Ω.continuous.comp_continuousOn huc
  have hfc : ContinuousOn f S := hΩ'.clm_apply (hD _)
  have hgc : ContinuousOn g S := (hΩ'.clm_apply (hD _)).neg
  have hhc : ContinuousOn h S :=
    continuousOn_const.mul ((Ω.continuous.comp_continuousOn (hD _)).clm_apply (hD _))
  -- the divergence in the interior
  have key : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z ∧
        fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1) = h z := by
    intro z hz
    have hev : ∀ᶠ w in 𝓝 z, Du w = fderiv ℝ u w := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hz] with w hw
      exact fderivWithin_of_mem_nhds (Icc_prod_univ_mem_nhds hw)
    have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt (Icc_prod_univ_mem_nhds hz)
    have hu1 : HasFDerivAt u (fderiv ℝ u z) z :=
      (hu2.differentiableAt (by norm_num)).hasFDerivAt
    have hDu1 : HasFDerivAt Du (fderiv ℝ (fderiv ℝ u) z) z :=
      (((hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt).congr_of_eventuallyEq hev
    have hDv : ∀ v, HasFDerivAt (fun w => Du w v)
        ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ u) z)) z := fun v =>
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z hDu1
    have hΩu : HasFDerivAt (fun w => Ω (u w)) (Ω.comp (fderiv ℝ u z)) z :=
      Ω.hasFDerivAt.comp z hu1
    have hf' : HasFDerivAt f _ z := hΩu.clm_apply (hDv (0, 1))
    have hg' : HasFDerivAt g _ z := (hΩu.clm_apply (hDv (1, 0))).neg
    refine ⟨hf'.differentiableAt, hg'.differentiableAt, ?_⟩
    rw [hf'.fderiv, hg'.fderiv]
    have hsym := hu2.isSymmSndFDerivAt (by simp) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
    have hskew : Ω (fderiv ℝ u z (0, 1)) (fderiv ℝ u z (1, 0)) =
        -Ω (fderiv ℝ u z (1, 0)) (fderiv ℝ u z (0, 1)) := by
      have := hΩ (fderiv ℝ u z (1, 0) + fderiv ℝ u z (0, 1))
      simp only [map_add, _root_.add_apply, hΩ] at this
      linarith
    have hz' : Du z = fderiv ℝ u z := hev.self_of_nhds
    simp only [hh, hz', ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, _root_.add_apply,
      _root_.neg_apply, hskew, hsym]
    ring
  -- the box
  have hsub : Icc ((0 : ℝ), a) ((1 : ℝ), b) ⊆ S := fun z hz => ⟨⟨hz.1.1, hz.2.1⟩, mem_univ _⟩
  have hbox : Icc ((0 : ℝ), a) ((1 : ℝ), b) = Icc (0 : ℝ) 1 ×ˢ Icc a b :=
    (Icc_prod_Icc 0 1 a b).symm
  have hae : (Ioo (0 : ℝ) 1 ×ˢ Ioo a b : Set (ℝ × ℝ)) =ᵐ[volume]
      Icc ((0 : ℝ), a) ((1 : ℝ), b) := by
    rw [hbox, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hopen : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo a b) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hmem : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b, z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨hz.1, mem_univ _⟩
  have hhint : IntegrableOn h (Icc ((0 : ℝ), a) ((1 : ℝ), b)) :=
    (hhc.mono hsub).integrableOn_compact isCompact_Icc
  have hint : IntegrableOn (fun z => fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1))
      (Icc ((0 : ℝ), a) ((1 : ℝ), b)) :=
    ((hhint.congr_set_ae hae).congr_fun (fun z hz => ((key z (hmem z hz)).2.2).symm)
      hopen).congr_set_ae hae.symm
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le f g
    (fderiv ℝ f) (fderiv ℝ g) (0, a) (1, b) ⟨zero_le_one, hab⟩ ∅ countable_empty
    (hfc.mono hsub) (hgc.mono hsub)
    (fun z hz => (key z ⟨hz.1.1, mem_univ _⟩).1.hasFDerivAt)
    (fun z hz => (key z ⟨hz.1.1, mem_univ _⟩).2.1.hasFDerivAt) hint
  have hl : (∫ z in Icc ((0 : ℝ), a) ((1 : ℝ), b),
      fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1)) = ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc a b, h z := by
    rw [← hbox, ← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
    exact setIntegral_congr_fun hopen fun z hz => (key z (hmem z hz)).2.2
  have he0 : ∀ t, f (0, t) = 0 := fun t => apply_fderivWithin_edge_eq_zero (Ω (u (0, t)))
    ⟨le_rfl, zero_le_one⟩ hu (fun t' => hL₀ _ (h₀ t) _ (h₀ t')) t
  have he1 : ∀ t, f (1, t) = 0 := fun t => apply_fderivWithin_edge_eq_zero (Ω (u (1, t)))
    ⟨zero_le_one, le_rfl⟩ hu (fun t' => hL₁ _ (h₁ t) _ (h₁ t')) t
  rw [hl] at hdiv
  simp only [he0, he1, intervalIntegral.integral_zero, add_zero, sub_zero, hg, hh,
    intervalIntegral.integral_neg, integral_const_mul] at hdiv
  rw [hdiv]
  ring

/-- A solution of `u_s + A u_t = 0` on the strip with bounded derivative, edges in two subspaces
on which the taming alternating form vanishes, and both ends at zero is zero. -/
theorem eq_zero_of_tamed_strip {u : ℝ × ℝ → E} {A : ℝ × ℝ → E →L[ℝ] E}
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) (hΩ : ∀ v, Ω v v = 0) {L₀ L₁ : Submodule ℝ E}
    (hL₀ : ∀ v ∈ L₀, ∀ w ∈ L₀, Ω v w = 0) (hL₁ : ∀ v ∈ L₁, ∀ w ∈ L₁, Ω v w = 0)
    {c : ℝ} (hc : 0 < c) (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsq : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, A z (A z v) = -v)
    (heq : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) = 0)
    (htame : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, c * ‖v‖ ^ 2 ≤ Ω v (A z v))
    (h₀ : ∀ t, u (0, t) ∈ L₀) (h₁ : ∀ t, u (1, t) ∈ L₁)
    (hbd : ∃ M, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖fderivWithin ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M)
    (hend : ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |z.2| → ‖u z‖ ≤ ε) :
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), u z = 0 := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set Du := fderivWithin ℝ u S with hDu
  obtain ⟨M, hM⟩ := hbd
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩)
  have hDc : ContinuousOn Du S := hu.continuousOn_fderivWithin uniqueDiffOn_Icc_prod_univ
    (by norm_num)
  have hD : ∀ v, ContinuousOn (fun z => Du z v) S := fun v => hDc.clm_apply continuousOn_const
  set d : ℝ × ℝ → ℝ := fun z => Ω (Du z (1, 0)) (Du z (0, 1)) with hd
  have hdc : ContinuousOn d S := (Ω.continuous.comp_continuousOn (hD _)).clm_apply (hD _)
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hDu' : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Du z = fderiv ℝ u z := fun z hz =>
    fderivWithin_of_mem_nhds (Icc_prod_univ_mem_nhds hz)
  have hrel : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      fderiv ℝ u z (0, 1) = A z (fderiv ℝ u z (1, 0)) := fun z hz => by
    have h' := congrArg (A z) (heq z hz)
    rw [map_add, map_zero, hsq z hz, ← sub_eq_add_neg, sub_eq_zero] at h'
    exact h'.symm
  have hdlow : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      c * ‖fderiv ℝ u z (1, 0)‖ ^ 2 ≤ d z := fun z hz => by
    simp only [hd, hDu' z hz, hrel z hz]
    exact htame z hz _
  have hcl : closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = S := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  have hd0 : ∀ z ∈ S, 0 ≤ d z := fun z hz => by
    refine ContinuousWithinAt.closure_le (hcl.symm ▸ hz) continuousWithinAt_const
      ((hdc z hz).mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
      fun w hw => le_trans (by positivity) (hdlow w hw)
  have hside : ∀ ε > 0, ∀ t, (∀ s ∈ Icc (0 : ℝ) 1, ‖u (s, t)‖ ≤ ε) →
      |∫ s in (0 : ℝ)..1, Ω (u (s, t)) (Du (s, t) (1, 0))| ≤ ‖Ω‖ * ε * M := fun ε _ t ht => by
    have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s => Ω (u (s, t)) (Du (s, t) (1, 0))) (C := ‖Ω‖ * ε * M) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
        refine (Ω.le_opNorm₂ _ _).trans ?_
        have h1 : ‖Du (s, t) (1, 0)‖ ≤ M :=
          ((Du (s, t)).le_opNorm _).trans (by
            have : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
            rw [this, mul_one]
            exact hM (s, t) ⟨hs', mem_univ t⟩)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ht s hs') Ω.opNorm_nonneg) h1
          (norm_nonneg _) (mul_nonneg Ω.opNorm_nonneg ((norm_nonneg _).trans (ht s hs')))
    simpa using h'
  have hint : ∀ T, IntegrableOn d (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T) := fun T =>
    (hdc.mono (prod_mono Subset.rfl (subset_univ _))).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hzero : ∀ T, (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (-T) T, d z) ≤ 0 := fun T => by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hpos : 0 < ‖Ω‖ * M + 1 := by positivity
    obtain ⟨R, hR⟩ := hend (δ / (‖Ω‖ * M + 1)) (div_pos hδ hpos)
    set T' := max (max R |T|) 0 with hT'
    have hT'0 : 0 ≤ T' := le_max_right _ _
    have hTT' : |T| ≤ T' := (le_max_right _ _).trans (le_max_left _ _)
    have hRT' : R ≤ |T'| := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_abs_self _)
    have hbox : Icc (0 : ℝ) 1 ×ˢ Icc (-T) T ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-T') T' :=
      prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_abs_self T])
        ((le_abs_self T).trans hTT'))
    have hle : (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (-T) T, d z) ≤
        ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (-T') T', d z :=
      setIntegral_mono_set (hint T')
        ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun z hz =>
          hd0 z ⟨hz.1, mem_univ _⟩) hbox.eventuallyLE
    have hid := two_mul_integral_tame_eq Ω hΩ hL₀ hL₁ hu h₀ h₁
      (show -T' ≤ T' by linarith)
    have hεε : 0 < δ / (‖Ω‖ * M + 1) := div_pos hδ hpos
    have h1 := hside _ hεε (-T') fun s hs => hR _ ⟨hs, mem_univ _⟩ (by rwa [abs_neg])
    have h2 := hside _ hεε T' fun s hs => hR _ ⟨hs, mem_univ _⟩ hRT'
    have hb : ‖Ω‖ * (δ / (‖Ω‖ * M + 1)) * M ≤ δ := by
      rw [mul_comm (‖Ω‖), mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [norm_nonneg Ω]
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    simp only [← hDu, ← hS] at hid
    change 2 * (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (-T') T', d z) = _ at hid
    linarith
  have hgrad : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ u z = 0 := by
    intro z hz
    by_contra hne
    have hs : fderiv ℝ u z (1, 0) ≠ 0 := fun h0 => hne (by
      ext <;> simp [h0, hrel z hz])
    have hdz : 0 < d z :=
      lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.2 hs) 2)) (hdlow z hz)
    set T := |z.2| + 1
    set B : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-T) T ∩ {w | d z / 2 < d w} with hB
    have hBo : IsOpen B :=
      (hdc.mono fun w hw => ⟨Ioo_subset_Icc_self hw.1, mem_univ _⟩).isOpen_inter_preimage
        (isOpen_Ioo.prod isOpen_Ioo) isOpen_Ioi
    have hzB : z ∈ B := ⟨⟨hz.1, by
      constructor <;> linarith [le_abs_self z.2, neg_abs_le z.2]⟩, show d z / 2 < d z by linarith⟩
    have hBsub : B ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-T) T := fun w hw =>
      ⟨Ioo_subset_Icc_self hw.1.1, Ioo_subset_Icc_self hw.1.2⟩
    have hBfin : volume B < ⊤ :=
      (measure_mono hBsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hBpos : 0 < volume.real B :=
      ENNReal.toReal_pos (hBo.measure_pos volume ⟨z, hzB⟩).ne' hBfin.ne
    have hlow : d z / 2 * volume.real B ≤ ∫ w in B, d w := by
      exact setIntegral_ge_of_const_le_real (f := d) (c := d z / 2) hBo.measurableSet hBfin.ne
        (fun w hw => hw.2.le) ((hint T).mono_set hBsub)
    have hup : (∫ w in B, d w) ≤ ∫ w in Icc (0 : ℝ) 1 ×ˢ Icc (-T) T, d w :=
      setIntegral_mono_set (hint T)
        ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun w hw =>
          hd0 w ⟨hw.1, mem_univ _⟩) hBsub.eventuallyLE
    nlinarith [hzero T, mul_pos (half_pos hdz) hBpos]
  -- the derivative vanishes, so the map is constant
  intro z hz
  have hconst : ∀ w ∈ S, u w = u (1 / 2, 0) := by
    intro w hw
    have hopenc : ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), u w = u (1 / 2, 0) := fun w hw =>
      hopen.is_const_of_fderiv_eq_zero ((convex_Ioo 0 1).prod convex_univ).isPreconnected
        ((hu.differentiableOn (by norm_num)).mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
        hgrad hw ⟨by constructor <;> norm_num, mem_univ _⟩
    exact EqOn.of_subset_closure hopenc hu.continuousOn continuousOn_const
      (prod_mono Ioo_subset_Icc_self Subset.rfl) hcl.symm.subset hw
  rw [hconst z hz]
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨R, hR⟩ := hend ε hε
  rw [zero_add, ← hconst (1 / 2, R) ⟨by constructor <;> norm_num, mem_univ _⟩]
  exact hR _ ⟨by constructor <;> norm_num, mem_univ _⟩ (le_abs_self R)

end FloerAnalysis
