/-
Functions with bounded derivatives near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TubeBounds

/-!
# Bounded derivatives in narrow tubes

In narrow tubes we allow second derivatives of the size of the inverse of the radius.  Such bounds
are kept by smooth functions.

## Main results

* `EmbeddedContact.Flat.exists_hasTubeBounds_comp_of_isCompact`: smooth functions of functions with
  such bounds.
* `EmbeddedContact.Flat.exists_hasTubeBounds`: periodic functions have such bounds.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {C δ : ℝ} {R : Finset ℝ} {f : ℝ × ℂ → V}

/-- The derivatives of a composite. -/
theorem fderiv_fderiv_comp {G : V → W} {p : ℝ × ℂ} (hG : ContDiffAt ℝ ∞ G (f p))
    (hf : ContDiffAt ℝ ∞ f p) :
    fderiv ℝ (fun q => G (f q)) p = (fderiv ℝ G (f p)).comp (fderiv ℝ f p) ∧
      ∀ w w', fderiv ℝ (fderiv ℝ fun q => G (f q)) p w w' =
        fderiv ℝ G (f p) (fderiv ℝ (fderiv ℝ f) p w w') +
          fderiv ℝ (fderiv ℝ G) (f p) (fderiv ℝ f p w) (fderiv ℝ f p w') := by
  have h1 : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun q => G (f q)) q =
      (fderiv ℝ G (f q)).comp (fderiv ℝ f q) := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      hf.continuousAt.eventually ((hG.of_le (m := 1) (by simp)).eventually (by simp))] with q hq hGq
    exact fderiv_comp q (hGq.differentiableAt (by simp)) (hq.differentiableAt (by simp))
  refine ⟨h1.self_of_nhds, fun w w' => ?_⟩
  have h2 := ((((hG.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt.comp p
    (hf.differentiableAt (by simp)).hasFDerivAt).clm_comp
      ((hf.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt)
  rw [(h2.congr_of_eventuallyEq h1).fderiv]
  rfl

/-- The second derivative after a linear map. -/
theorem fderiv_fderiv_clm_apply (A : V →L[ℝ] W) {p : ℝ × ℂ} (hf : ContDiffAt ℝ ∞ f p)
    (w w' : ℝ × ℂ) : fderiv ℝ (fderiv ℝ fun q => A (f q)) p w w' =
      A (fderiv ℝ (fderiv ℝ f) p w w') := by
  rw [(fderiv_fderiv_comp A.contDiff.contDiffAt hf).2, A.fderiv,
    show fderiv ℝ A = fun _ => A from funext fun _ => A.fderiv]
  simp

theorem HasTubeBounds.mono_of_subset (hf : HasTubeBounds C δ R f) {C' δ' : ℝ} {R' : Finset ℝ}
    (hC : C ≤ C') (hδ : δ' ≤ δ) (hR : R ⊆ R') (hR' : ∀ s ∈ R', 0 < s) : HasTubeBounds C' δ' R' f :=
  fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hf p (hp.trans_le hδ)
    have h4 := (norm_nonneg _).trans h2
    have h5 {R : Finset ℝ} (hR : ∀ s ∈ R, 0 < s) : 0 ≤ ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹ :=
      Finset.sum_nonneg fun s hs => (inv_pos.2 (hR s (Finset.mem_filter.1 hs).1)).le
    refine ⟨h1, h2.trans hC, h3.trans (mul_le_mul hC ?_ ?_ (h4.trans hC))⟩
    · gcongr 1 + ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hR)
        fun s hs _ => (inv_pos.2 (hR' s (Finset.mem_filter.1 hs).1)).le
    · linarith [h5 fun s hs => hR' s (hR hs)]

theorem hasTubeBounds_const (hC : 0 ≤ C) (hR : ∀ s ∈ R, 0 < s) (c : V) :
    HasTubeBounds C δ R fun _ => c := fun p _ => by
  have h1 : 0 ≤ ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹ :=
    Finset.sum_nonneg fun s hs => (inv_pos.2 (hR s (Finset.mem_filter.1 hs).1)).le
  refine ⟨contDiffAt_const, by simpa using hC,
    ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun w w' => ?_⟩
  have h2 : fderiv ℝ (fderiv ℝ fun _ : ℝ × ℂ => c) p w w' = 0 := by simp
  rw [h2, norm_zero]
  positivity

theorem HasTubeBounds.prodMk {g : ℝ × ℂ → W} (hf : HasTubeBounds C δ R f)
    (hg : HasTubeBounds C δ R g) : HasTubeBounds C δ R fun p => (f p, g p) := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := hf p hp
  obtain ⟨k1, k2, k3⟩ := hg p hp
  refine ⟨h1.prodMk k1, ?_, ContinuousLinearMap.opNorm_le_bound₂ _
    ((norm_nonneg (fderiv ℝ (fderiv ℝ f) p)).trans h3) fun w w' => norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · rw [DifferentiableAt.fderiv_prodMk (h1.differentiableAt (by simp))
      (k1.differentiableAt (by simp)), ContinuousLinearMap.opNorm_prod]
    exact norm_prod_le_iff.2 ⟨h2, k2⟩
  · have h4 := fderiv_fderiv_clm_apply (ContinuousLinearMap.fst ℝ V W) (h1.prodMk k1) w w'
    refine (congrArg norm h4).symm.trans_le ?_
    exact (ContinuousLinearMap.le_opNorm₂ _ w w').trans (by gcongr; exact h3)
  · have h4 := fderiv_fderiv_clm_apply (ContinuousLinearMap.snd ℝ V W) (h1.prodMk k1) w w'
    refine (congrArg norm h4).symm.trans_le ?_
    exact (ContinuousLinearMap.le_opNorm₂ _ w w').trans (by gcongr; exact k3)

theorem hasTubeBounds_pi {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ × ℂ → V}
    (hf : ∀ i, HasTubeBounds C δ R (f i)) : HasTubeBounds C δ R fun p i => f i p := fun p hp => by
  have h1 : ContDiffAt ℝ ∞ (fun p i => f i p) p := contDiffAt_pi.2 fun i => (hf i p hp).1
  have i₀ := Classical.arbitrary ι
  have h2 := (norm_nonneg (fderiv ℝ (f i₀) p)).trans (hf i₀ p hp).2.1
  have h3 := (norm_nonneg (fderiv ℝ (fderiv ℝ (f i₀)) p)).trans (hf i₀ p hp).2.2
  refine ⟨h1, ContinuousLinearMap.opNorm_le_bound _ h2 fun w =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_,
    ContinuousLinearMap.opNorm_le_bound₂ _ h3 fun w w' =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  · rw [fderiv_pi fun i => (hf i p hp).1.differentiableAt (by simp)]
    exact (fderiv ℝ (f i) p).le_of_opNorm_le (hf i p hp).2.1 w
  · have h4 := fderiv_fderiv_clm_apply (ContinuousLinearMap.proj (φ := fun _ : ι => V) i) h1 w w'
    refine (congrArg norm h4).symm.trans_le ?_
    exact (ContinuousLinearMap.le_opNorm₂ _ w w').trans
      (by gcongr; exact (hf i p hp).2.2)

/-- **Smooth functions** of functions with bounded derivatives have bounded derivatives. -/
theorem exists_hasTubeBounds_comp_of_isCompact {G : V → W} {S : Set V} (hS : IsCompact S)
    (hG : ∀ᶠ q in 𝓝ˢ S, ContDiffAt ℝ ∞ G q) (C : ℝ) :
    ∃ N ∈ 𝓝ˢ S, ∃ C', ∀ (δ : ℝ) (R : Finset ℝ) (f : ℝ × ℂ → V), (∀ s ∈ R, 0 < s) →
      (∀ p : ℝ × ℂ, ‖p.2‖ < δ → f p ∈ N) → HasTubeBounds C δ R f →
        HasTubeBounds C' δ R fun p => G (f p) := by
  obtain ⟨U, hU, hSU, h0⟩ := eventually_nhdsSet_iff_exists.1 hG
  let D (q : V) := (fderiv ℝ G q, fderiv ℝ (fderiv ℝ G) q)
  have h1 : ContinuousOn D U := fun q hq =>
    (((h0 q hq).fderiv_right (m := ∞) le_rfl).continuousAt.prodMk
      (((h0 q hq).fderiv_right (m := ∞) le_rfl).fderiv_right
        (m := ∞) le_rfl).continuousAt).continuousWithinAt
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (f := D) (h1.mono hSU)
  refine ⟨U ∩ (fun q => ‖D q‖) ⁻¹' Iio (B + 1),
    (h1.norm.isOpen_inter_preimage hU isOpen_Iio).mem_nhdsSet.2 fun q hq =>
      ⟨hSU hq, (hB q hq).trans_lt (lt_add_one B)⟩, (B + 1) * (C + C ^ 2),
    fun δ R f hR hf hC p hp => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hC p hp
  obtain ⟨h5, h6⟩ := hf p hp
  obtain ⟨h7, h8⟩ := norm_prod_le_iff.1 (le_of_lt h6)
  obtain ⟨h9, h10⟩ := fderiv_fderiv_comp (h0 _ h5) h2
  have hC0 := (norm_nonneg _).trans h3
  have hB0 := (norm_nonneg _).trans h7
  have hσ : 1 ≤ 1 + ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun s hs => (inv_pos.2 (hR s (Finset.mem_filter.1 hs).1)).le)
  set σ := 1 + ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹
  refine ⟨(h0 _ h5).comp p h2, ?_, ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
    fun w w' => ?_⟩
  · rw [h9]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul h7 (h3.trans (le_add_of_nonneg_right (sq_nonneg C))) (norm_nonneg _) hB0
  · rw [h10]
    have h11 : ‖fderiv ℝ G (f p) (fderiv ℝ (fderiv ℝ f) p w w')‖ ≤
        (B + 1) * (C * σ * ‖w‖ * ‖w'‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h7
        ((ContinuousLinearMap.le_opNorm₂ _ w w').trans (by gcongr)) (norm_nonneg _) hB0)
    have h12 : ‖fderiv ℝ (fderiv ℝ G) (f p) (fderiv ℝ f p w) (fderiv ℝ f p w')‖ ≤
        (B + 1) * (C * ‖w‖) * (C * ‖w'‖) :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul (mul_le_mul h8
        ((fderiv ℝ f p).le_of_opNorm_le h3 w) (norm_nonneg _) hB0)
          ((fderiv ℝ f p).le_of_opNorm_le h3 w') (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add h11 h12).trans ?_)
    have h13 : (B + 1) * (C * ‖w‖) * (C * ‖w'‖) ≤ (B + 1) * (C * ‖w‖) * (C * ‖w'‖) * σ :=
      le_mul_of_one_le_right (by positivity) hσ
    linarith

/-- Periodic functions are bounded in narrower tubes, and so are their derivatives. -/
theorem exists_hasTubeBounds {T ρ : ℝ} (hT : 0 < T)
    (hf : ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → ContDiffAt ℝ ∞ f p)
    (hp : ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → f (p + (T, 0)) = f p) (hδ : δ < ρ) :
    ∃ C, HasTubeBounds C δ ∅ f ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < δ → ‖f p‖ ≤ C := by
  have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  let D (q : ℝ × ℂ) := (f q, fderiv ℝ f q, fderiv ℝ (fderiv ℝ f) q)
  have h1 : ContinuousOn D {q | ‖q.2‖ < ρ} := fun q hq => by
    have h2 := (hf q hq).fderiv_right (m := ∞) le_rfl
    exact ((hf q hq).continuousAt.prodMk (h2.continuousAt.prodMk
      (h2.fderiv_right (m := ∞) le_rfl).continuousAt)).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : ℂ) δ)).exists_bound_of_continuousOn (f := D)
      (h1.mono fun q hq => (mem_closedBall_zero_iff.1 hq.2).trans_lt hδ)
  have h2 (z : ℂ) (hz : ‖z‖ < ρ) : Function.Periodic (fun t => D (t, z)) T := fun t => by
    have h3 {X : Type _} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : ℝ × ℂ → X}
        (hg : ∀ᶠ q in 𝓝 (t, z), g (q + (T, 0)) = g q) :
        ∀ᶠ q in 𝓝 (t, z), fderiv ℝ g (q + (T, 0)) = fderiv ℝ g q := by
      filter_upwards [hg.eventually_nhds] with q hq
      rw [← fderiv_comp_add_right]
      exact EventuallyEq.fderiv_eq hq
    have h4 := eventually_of_mem (hopen.mem_nhds (x := (t, z)) hz) hp
    have h5 : (t + T, z) = (t, z) + (T, 0) := by simp
    simp only [D, h5]
    exact Prod.ext h4.self_of_nhds (Prod.ext (h3 h4).self_of_nhds (h3 (h3 h4)).self_of_nhds)
  have h3 (p : ℝ × ℂ) (hp' : ‖p.2‖ < δ) : ‖D p‖ ≤ C := by
    obtain ⟨t, ht, h4⟩ := (h2 p.2 (hp'.trans hδ)).exists_mem_Ico₀ hT p.1
    exact (congrArg norm h4).trans_le
      (hC (t, p.2) ⟨Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hp'.le⟩)
  refine ⟨C, fun p hp' => ?_, fun p hp' => (norm_fst_le _).trans (h3 p hp')⟩
  have h4 := norm_prod_le_iff.1 ((norm_snd_le _).trans (h3 p hp'))
  exact ⟨hf p (hp'.trans hδ), h4.1, by simpa using h4.2⟩

end EmbeddedContact.Flat
