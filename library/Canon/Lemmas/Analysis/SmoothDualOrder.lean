/-
Linear forms that respect smooth families have finite order.
-/
import Canon.Lemmas.Analysis.JetBoundedForm
import Canon.Lemmas.Analysis.SmoothFamilyFunctional
import Canon.Lemmas.Analysis.SpecialCurve
import Canon.Lemmas.Analysis.UniformJetBound

/-!
# The order of forms that respect smooth families

A linear form on smooth functions that takes smooth families to smooth functions is bounded by
finitely many derivatives.  So pointwise limits of such forms that do not feel one cut-off of
compact support again respect smooth families.

## Main results

* `SmoothFamily.IsSmoothDual.exists_bound`: the order.
* `SmoothFamily.isSmoothDual_of_tendsto`: limits.
-/

open Filter Set
open scoped Topology ContDiff

noncomputable section

namespace SmoothFamily

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {Λ : (X → ℝ) → ℝ} {θ : X → ℝ}

/-- **A form that takes smooth families to smooth functions has finite order.** -/
theorem IsSmoothDual.exists_bound (hΛ : IsSmoothDual Λ) :
    ∃ (N : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g, ContDiff ℝ ∞ g → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ c) → |Λ g| ≤ K * c := by
  by_contra hn
  push Not at hn
  choose g hg c hc0 hb hlt using fun j =>
    hn j (SpecialCurve.size j)⁻¹ (inv_nonneg.2 (SpecialCurve.size_pos j).le)
  have hpos : ∀ j, 0 < |Λ (g j)| := fun j => lt_of_le_of_lt
    (mul_nonneg (inv_nonneg.2 (SpecialCurve.size_pos j).le) (hc0 j)) (hlt j)
  have hu : ∀ j, ContDiff ℝ ∞ ((Λ (g j))⁻¹ • g j) := fun j => contDiff_const.smul (hg j)
  obtain ⟨σ, hσ, hσ0, hσu⟩ := SpecialCurve.exists_contDiff_family hu fun j i hi x => by
    rw [iteratedFDeriv_const_smul_apply (i := i)
      (((hg j).of_le (m := (i : ℕ)) (WithTop.coe_le_coe.2 le_top)).contDiffAt), norm_smul, norm_inv,
      Real.norm_eq_abs, inv_mul_le_iff₀ (hpos j)]
    have := hlt j
    rw [inv_mul_lt_iff₀ (SpecialCurve.size_pos j)] at this
    exact ((hb j i hi x).trans this.le).trans_eq (mul_comm _ _)
  have hlim : Tendsto (fun j : ℕ => Λ (σ (2⁻¹ ^ j))) atTop (𝓝 (Λ (σ 0))) :=
    ((hΛ.contDiff_param (g := fun q : ℝ × X => σ q.1 q.2) hσ).continuous.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have e : (fun j : ℕ => Λ (σ (2⁻¹ ^ j))) = fun _ => (1 : ℝ) := funext fun j => by
    rw [hσu, hΛ.map_smul _ _ (hg j), inv_mul_cancel₀ (abs_pos.1 (hpos j))]
  rw [e, hσ0, tendsto_const_nhds_iff] at hlim
  exact one_ne_zero (hlim.trans hΛ.map_zero)

/-- **A pointwise limit** of forms that respect smooth families and do not feel one cut-off of
compact support respects smooth families. -/
theorem isSmoothDual_of_tendsto {G : ℕ → (X → ℝ) → ℝ} {L : (X → ℝ) → ℝ}
    (hG : ∀ j, IsSmoothDual (G j)) (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hloc : ∀ j g, ContDiff ℝ ∞ g → G j (fun y => θ y • g y) = G j g)
    (hlim : ∀ g, ContDiff ℝ ∞ g → Tendsto (fun j => G j g) atTop (𝓝 (L g))) :
    IsSmoothDual L := by
  have hadd : ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → L (f + g) = L f + L g := fun f g hf hg =>
    tendsto_nhds_unique ((hlim _ (hf.add hg)).congr fun j => (hG j).map_add f g hf hg)
      ((hlim f hf).add (hlim g hg))
  have hsmul : ∀ (a : ℝ) f, ContDiff ℝ ∞ f → L (a • f) = a * L f := fun a f hf =>
    tendsto_nhds_unique ((hlim (a • f) (ContDiff.const_smul a hf)).congr fun j => (hG j).map_smul a f hf)
      ((hlim f hf).const_mul a)
  obtain ⟨N, K, hK, hb⟩ := JetBoundedForm.exists_uniform_bound (H := G) hθ hc
    (fun j => (hG j).map_add) (fun j => (hG j).map_smul) hloc
    (fun j => by
      exact (hG j).exists_bound)
    fun g hg => by
      obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
        (Metric.isBounded_range_of_tendsto _ (hlim g hg))
      exact ⟨B, fun j => hB _ ⟨j, rfl⟩⟩
  exact ⟨hadd, hsmul, fun m g hg => JetBoundedForm.contDiff_apply_family (H := L) hc hK hadd hsmul
    (fun f hf c hc hfb =>
      le_of_tendsto' (hlim f hf).abs fun j => hb j f hf c hc hfb) hg⟩

end SmoothFamily
