/-
Equations near a function on a punctured surface as equations for all functions.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FieldBounds
import Canon.Lemmas.EmbeddedContact.Nearby.NearDerivative
import Canon.Lemmas.EmbeddedContact.Nearby.TermCalculus

/-!
# Equations near a function

On a punctured surface with a vector field `Y` without zeros let `f` be a small function that tends
to zero at the punctures.  The terms of the equations `df(Y) + i df(i Y) = R (z, f, df)` near `f`
are extended to all vectors so that far away they are nearly the linearised term.

## Main results

* `EmbeddedContact.exists_term_extension`: these extensions.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ}

/-- **Terms near a function extend to all vectors**, so that the differences of their values are
near those of the linearised equation. -/
theorem exists_term_extension [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hY : IsSurfaceField v σ l Y) : ∃ C ≥ 1,
    ∀ {K ε r r₁ η κ : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ}
      {q₀ : v.Domain → ℂ × ℂ × ℂ} {S : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
      {N : v.Domain → Set v.Domain} {Q : Set v.Domain},
    IsTameTerm v Y K ε r₁ R → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ q₀ v.interior →
    (∀ z ∈ v.interior, ‖q₀ z‖ ≤ r) → (∀ p ∈ v.punctures, Tendsto q₀ (𝓝[≠] p) (𝓝 0)) → 0 < κ →
    0 ≤ r → r + 5 * κ < r₁ → 0 ≤ ε → 0 ≤ η → IsSurfacePotential v σ l T S →
    (∀ p ∈ v.punctures, N p ∈ 𝓝[≠] p ∧ ∀ z ∈ N p,
      endTurn v p (σ p) (l p) z • T z = S p (endCoordinate v p (σ p) z).im) →
    (∀ z ∈ v.interior, ∀ q, IsNearTerm v σ l (fun z => fderiv ℝ (R z) (q₀ z)) S N ∅ ∅ 0 0 η z
      (fderiv ℝ (R z) (q₀ z) q) q) → IsCompact Q → Q ⊆ v.interior →
    ∃ (K' : ℝ) (E : (v.Domain → ℂ × ℂ × ℂ → ℂ) → v.Domain → ℂ × ℂ × ℂ → ℂ),
      ∀ R', IsTameTerm v Y K ε r₁ R' → IsFullTerm v Y K' (C * ε) (E R') ∧ ∀ z ∈ v.interior,
        (∀ q, ‖q - q₀ z‖ ≤ κ → E R' z q = R' z q) ∧ ∀ {Z : Set v.Domain} {K₁ μ : ℝ}, 0 ≤ K₁ →
          0 ≤ μ → (∀ q, ‖q - q₀ z‖ < 5 * κ → ∀ q', IsNearTerm v σ l
            (fun z => fderiv ℝ (R z) (q₀ z)) S N Q Z K₁ μ η z (fderiv ℝ (R' z) q q') q') →
          ∀ q q', IsNearTerm v σ l (fun z => fderiv ℝ (R z) (q₀ z)) S N Q Z (C * K₁) (C * μ) (C * η)
            z (E R' z q - E R' z q') (q - q') := by
  obtain ⟨C₀, hC₀, H₀⟩ := exists_forall_isFullTerm Y
  obtain ⟨C, hC, H⟩ := exists_jet_clamp
  have hC0 := zero_le_one.trans hC
  refine ⟨C * C₀ + (1 + 2 * C), by nlinarith, fun {K ε r r₁ η κ R q₀ S T N Q} hR hq hqr hq0 hκ hr
    hr₁ hε hη hT hN hBN hQ hQv => ?_⟩
  obtain ⟨χ₀, h01, -, hfull⟩ := H₀ (by linarith : 0 ≤ r + 5 * κ) hr₁
  obtain ⟨χ, hχ, hχ1, hχ2, hχ3⟩ := H (by linarith : 0 ≤ 2 * κ) (by linarith : 2 * κ < 4 * κ)
  have hχ0 : χ 0 = 0 := hχ1 0 (by rw [norm_zero]; linarith)
  set B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ := fun z => fderiv ℝ (R z) (q₀ z)
  have hqr₁ (z : v.Domain) (hz : z ∈ v.interior) : ‖q₀ z‖ < r₁ := by linarith [hqr z hz]
  have hB : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ →L[ℝ] ℂ) ∞ B v.interior :=
    hR.contMDiffOn_fderiv.comp (contMDiffOn_id.prodMk hq) fun z hz =>
      ⟨hz, mem_ball_zero_iff.2 (hqr₁ z hz)⟩
  -- the functions that replace `q₀` and `B` near the punctures
  obtain ⟨β, hβ, hβI, hβQ, hβ1, hβN⟩ := exists_cutoff_of_isCompact (N := fun _ => {z | ‖q₀ z‖ < κ})
    (fun p hp => NormedAddGroup.tendsto_nhds_zero.1 (hq0 p hp) κ hκ) hQ hQv
  obtain ⟨hL, A, hA, hLA⟩ := exists_interpolation hY hT (fun p hp => by
    filter_upwards [(hN p hp).1] using (hN p hp).2) hB hβ hβ1
  set L : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ := fun z =>
    (1 - β z) • B z - β z • (T z).comp (.fst ℝ ℂ (ℂ × ℂ))
  set c : v.Domain → ℂ × ℂ × ℂ := fun z => (1 - β z) • q₀ z
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ c v.interior :=
    (contMDiffOn_const.sub hβ.contMDiffOn).smul hq
  obtain ⟨A', hA', hcA⟩ := exists_forall_norm_mfderiv_le hY hc fun p hp => ⟨0, contDiff_const,
    fun _ => rfl, (hβ1 p hp).mono fun z hz => by simp [c, hz]⟩
  have hcq (z : v.Domain) (hz : z ∈ v.interior) : ‖c z - q₀ z‖ ≤ κ := by
    have h1 : c z - q₀ z = -(β z • q₀ z) := by
      simp only [c, sub_smul, one_smul]
      abel
    rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (hβI z).1]
    obtain h2 | ⟨-, -, h2⟩ := hβN z hz
    · rw [h2, zero_mul]
      exact hκ.le
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hβI z).2).trans (le_of_lt h2)
  have hLf : IsFullTerm v Y A ε fun z q => L z q := isFullTerm_of_linear hL hLA fun z hz P => by
    have h1 : L z (0, P) = (1 - β z) • B z (0, P) := by simp [L]
    rw [h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hβI z).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hβI z).1])).trans
      (hR.norm_fderiv_snd_le z _ P hz (hqr₁ z hz))
  refine ⟨_, fun R' z q => R' z (χ₀ (χ (q - c z) + c z)) + L z (q - c z - χ (q - c z)),
    fun R' hR' => ⟨((hfull hR').extend hLf hc hcA hχ hχ0 hC hχ3).mono_slope ?_, fun z hz =>
      ⟨fun q hqκ => ?_, fun {Z K₁ μ} hK₁ hμ h q q' => ?_⟩⟩⟩
  · have := mul_nonneg hC0 hε
    linarith
  · have h1 : χ (q - c z) = q - c z := hχ1 _ (by
      have := norm_sub_le_norm_sub_add_norm_sub q (q₀ z) (c z)
      rw [norm_sub_rev (q₀ z)] at this
      linarith [hcq z hz])
    have h2 : ‖q‖ ≤ r + 5 * κ := by
      linarith [norm_le_norm_add_norm_sub' q (q₀ z), hqr z hz]
    simp only [h1, sub_add_cancel, sub_self, map_zero, add_zero, h01 q h2]
  · have h1 (w : ℂ × ℂ × ℂ) : IsNearTerm v σ l B S N Q Z K₁ μ η z (L z w) w := by
      refine ⟨fun hzQ => ?_, fun p hp hzp => ?_⟩
      · have h2 : L z w = B z w := by simp [L, hβQ z hzQ]
        rw [h2, sub_self, norm_zero]
        exact add_nonneg (mul_nonneg hμ (norm_nonneg _))
          (mul_nonneg (indicator_nonneg (fun _ _ => hK₁) z) (norm_nonneg _))
      · have h2 := (hBN z hz w).2 p hp hzp
        have h3 : endTurn v p (σ p) (l p) z * T z w.1 = S p (endCoordinate v p (σ p) z).im w.1 :=
          DFunLike.congr_fun ((hN p hp).2 z hzp) w.1
        have h4 : endTurn v p (σ p) (l p) z * L z w + S p (endCoordinate v p (σ p) z).im w.1 =
            (1 - β z) • (endTurn v p (σ p) (l p) z * B z w +
              S p (endCoordinate v p (σ p) z).im w.1) := by
          have h5 : L z w = (1 - β z) • B z w - β z • T z w.1 := rfl
          rw [h5, ← h3]
          simp only [real_smul]
          push_cast
          ring
        rw [h4, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hβI z).2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hβI z).1])).trans h2
    have hG : Differentiable ℝ fun q => R' z (χ₀ q) :=
      ((hfull hR').contDiff hz).differentiable (by simp)
    have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
    refine IsNearTerm.of_fderiv convex_univ (G := fun q =>
      R' z (χ₀ (χ (q - c z) + c z)) + L z (q - c z - χ (q - c z))) (fun q _ => ?_) (fun q _ w => ?_)
      (mem_univ q) (mem_univ q')
    · exact ((hG.comp (f := fun q => χ (q - c z) + c z) (by fun_prop)) q).add (by fun_prop)
    · rw [fderiv_extension_apply hG (L z) hχd]
      set u := χ (q - c z) + c z
      have hu : ‖u - q₀ z‖ < 5 * κ := by
        have h2 : u - q₀ z = χ (q - c z) + (c z - q₀ z) := add_sub_assoc _ _ _
        rw [h2]
        linarith [norm_add_le (χ (q - c z)) (c z - q₀ z), hχ2 (q - c z), hcq z hz]
      have hur : ‖u‖ < r + 5 * κ := by linarith [norm_le_norm_add_norm_sub' u (q₀ z), hqr z hz]
      have h3 : (fun q => R' z (χ₀ q)) =ᶠ[𝓝 u] R' z := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hur)] with x hx
        rw [h01 x (mem_ball_zero_iff.1 hx).le]
      rw [h3.fderiv_eq]
      have h4 := hχ3 (q - c z) w
      have h5 := (h u hu (fderiv ℝ χ (q - c z) w)).add (h1 (w - fderiv ℝ χ (q - c z) w)) hK₁ hμ hη
        (C := C * C₀ + (1 + 2 * C)) ?_ ?_
      · rwa [add_sub_cancel] at h5
      · rw [add_sub_cancel]
        have h6 := mul_nonneg (mul_nonneg hC0 hC₀.le) (norm_nonneg w)
        linarith [norm_sub_le w (fderiv ℝ χ (q - c z) w), h4.1]
      · rw [add_sub_cancel, Prod.fst_sub]
        have h6 := mul_nonneg (mul_nonneg hC0 hC₀.le) (norm_nonneg w.1)
        linarith [norm_sub_le w.1 (fderiv ℝ χ (q - c z) w).1, h4.2]

end EmbeddedContact
