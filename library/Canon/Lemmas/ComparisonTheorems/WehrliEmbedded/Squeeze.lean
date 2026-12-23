/-
Surfaces of a local theory that are squeezed into a ball.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ConeSlice
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Squeezing a surface into a ball

Let a surface of a local theory be a cone outside a ball.  A surface that agrees with it outside any
compact set may be moved along the rays, until it agrees with it outside the ball.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_squeeze_rays`: the motion along the rays.
* `ComparisonTheorems.WehrliEmbedded.LocalTheory.exists_squeezed`: the surface.
-/

open Set Function Manifold
open scoped ContDiff

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions.AnnularCobordism

/-- **Squeezing a ball along the rays.** -/
theorem exists_squeeze_rays (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily univ Θ ∧
      (∀ q, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Θ 1 q = c • q) ∧ ∀ q, normSq q ≤ r → normSq (Θ 1 q) ≤ ε := by
  obtain ⟨χ, hχ, hχc, -, hχ01, W, -, hW, hχ1⟩ :=
    DiracSystem.exists_cutoff (isCompact_normSq_le r) isOpen_univ (subset_univ _)
  let G : ℝ → ℂ × ℝ → ℂ × ℝ := fun s q => (-(s * χ q)) • q
  obtain ⟨δ, hδ, hsmall⟩ := exists_forall_isSupportedFamily_add (O := univ) (G := G)
    (((contDiff_fst.mul (hχ.comp contDiff_snd)).neg).smul contDiff_snd) (fun q => by simp [G]) hχc
    (subset_univ _) fun s q hq => by simp [G, image_eq_zero_of_notMem_tsupport hq]
  set s : ℝ := min (δ / 2) (1 / 2)
  have hs0 : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs1 : s ≤ 1 / 2 := min_le_right _ _
  have hΘ := hsmall (fun t => s * Real.smoothTransition t)
    (contDiff_const.mul Real.smoothTransition.contDiff) (by simp) fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs0.le (Real.smoothTransition.nonneg t))]
      exact ((mul_le_of_le_one_right hs0.le (Real.smoothTransition.le_one t)).trans
        (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hΘ1 : ∀ q, q + G (s * Real.smoothTransition 1) q = (1 - s * χ q) • q := fun q => by
    simp only [G, Real.smoothTransition.one, mul_one]
    module
  have key : ∀ n : ℕ, ∃ Φ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily univ Φ ∧
      (∀ q, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Φ 1 q = c • q) ∧
        ∀ q, normSq q ≤ r → normSq (Φ 1 q) = ((1 - s) ^ 2) ^ n * normSq q := fun n => by
    induction n with
    | zero => exact ⟨fun _ q => q, .refl univ, fun q => ⟨1, one_pos, le_rfl, (one_smul ℝ q).symm⟩,
        fun q _ => by simp⟩
    | succ n ih =>
      obtain ⟨Φ, hΦ, hc, hΦr⟩ := ih
      refine ⟨_, hΘ.comp hΦ, fun q => ?_, fun q hq => ?_⟩
      · obtain ⟨c, hc0, hc1, h⟩ := hc q
        have h1 := hχ01 (Φ 1 q)
        refine ⟨(1 - s * χ (Φ 1 q)) * c, mul_pos (by nlinarith [h1.2]) hc0,
          mul_le_one₀ (by nlinarith [h1.1]) hc0.le hc1, ?_⟩
        rw [hΘ1, mul_smul, ← h]
      · have h1 : normSq (Φ 1 q) ≤ r := by
          rw [hΦr q hq]
          exact (mul_le_of_le_one_left (normSq_nonneg q) (pow_le_one₀ (sq_nonneg _)
            (by nlinarith))).trans hq
        rw [hΘ1, hχ1 _ (hW h1), mul_one, normSq_smul, hΦr q hq, pow_succ]
        ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (show 0 < |r| + 1 by positivity))
    (show (1 - s) ^ 2 < 1 by nlinarith)
  obtain ⟨Φ, hΦ, hc, hΦr⟩ := key n
  refine ⟨Φ, hΦ, hc, fun q hq => ?_⟩
  rw [hΦr q hq]
  calc ((1 - s) ^ 2) ^ n * normSq q ≤ ε / (|r| + 1) * (|r| + 1) :=
        mul_le_mul hn.le (hq.trans ((le_abs_self r).trans (by linarith))) (normSq_nonneg q)
          (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- **Squeezing a surface into a ball.**  Let the surface `W₀` be a cone outside a ball, in the
coordinates `f` of `Ω`.  A surface that agrees with `W₀` outside a compact set has the class of one
that agrees with `W₀` outside the ball. -/
theorem LocalTheory.exists_squeezed {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V]
    (L : LocalTheory Ω S V) {f : ℂ × ℝ → ℂ × ℝ} (hf : IsWindow Ω f) (hΩ : Ω ⊆ range f) {w : ℂ}
    {R : ℝ} (hR : 0 < R) {W₀ : S} (h : IsConeOff w R (f ⁻¹' L.carrier W₀))
    (hdots : L.dots W₀ ⊆ f '' {q | normSq q ≤ R ^ 2}) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {W : S} (hW : ∀ p ∉ K, (p ∈ L.carrier W ↔ p ∈ L.carrier W₀) ∧
      (p ∈ L.dots W ↔ p ∈ L.dots W₀)) :
    ∃ W', L.cls W' = L.cls W ∧ ∀ p ∉ f '' {q | normSq q ≤ R ^ 2},
      (p ∈ L.carrier W' ↔ p ∈ L.carrier W₀) ∧ (p ∈ L.dots W' ↔ p ∈ L.dots W₀) := by
  obtain ⟨r, -, hr⟩ := exists_normSq_lt
    ((hf.isOpenEmbedding.isInducing.isCompact_preimage_iff (hKΩ.trans hΩ)).2 hK)
  obtain ⟨Θ, hΘ, hc, hΘr⟩ := exists_squeeze_rays r (ε := R ^ 2) (by positivity)
  obtain ⟨T, hT, hTf⟩ := hΘ.exists_conj isOpen_univ hf.contDiff.contDiffOn hf.injective.injOn
    fun q _ => hf.bijective_fderiv q
  rw [image_univ] at hT
  obtain ⟨W', hW', hd', hcls⟩ := L.exists_move W (hT.mono hf.range_subset)
  have hTi := (hT.bijective 1).1
  refine ⟨W', hcls, fun p hp => ?_⟩
  rw [hW', hd']
  by_cases hpf : p ∈ range f
  · obtain ⟨q, rfl⟩ := hpf
    rw [hf.injective.mem_set_image, mem_ofPred_eq, not_le] at hp
    obtain ⟨q', rfl⟩ := (hΘ.bijective 1).2 q
    rw [← hTf 1 q' (mem_univ _), hTi.mem_set_image, hTi.mem_set_image, hTf 1 q' (mem_univ _)]
    have h1 := hW (f q') fun h' => hp.not_ge (hΘr q' (hr q' h').le)
    obtain ⟨c, hc0, hc1, hcq⟩ := hc q'
    have h2 : c⁻¹ • Θ 1 q' = q' := by rw [hcq, inv_smul_smul₀ hc0.ne']
    have h3 := h.smul_mem_iff (Θ 1 q') c⁻¹ hp.le ((one_le_inv₀ hc0).2 hc1)
    rw [h2] at h3
    have h4 : ∀ {q}, R ^ 2 < normSq q → f q ∉ L.dots W₀ := fun {q} hq h' => by
      have h5 := hdots h'
      rw [hf.injective.mem_set_image] at h5
      exact hq.not_ge h5
    have h5 : normSq (Θ 1 q') ≤ normSq q' := by
      rw [hcq, normSq_smul]
      exact mul_le_of_le_one_left (normSq_nonneg q') (pow_le_one₀ hc0.le hc1)
    exact ⟨h1.1.trans h3, h1.2.trans (iff_of_false (h4 (hp.trans_le h5)) (h4 hp))⟩
  · have h1 : T 1 p = p := hT.eq_of_notMem 1 hpf
    have h2 := hW p fun h' => hpf (hΩ (hKΩ h'))
    have h3 : ∀ A : Set (ℂ × ℝ), p ∈ T 1 '' A ↔ p ∈ A := fun A => by
      conv_lhs => rw [← h1]
      exact hTi.mem_set_image
    rwa [h3, h3]

end ComparisonTheorems.WehrliEmbedded
