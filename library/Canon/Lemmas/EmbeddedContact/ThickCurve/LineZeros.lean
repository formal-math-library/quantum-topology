/-
Thin curves near a line.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.MeanType
import Canon.Lemmas.EmbeddedContact.ThickCurve.WeakZeros

/-!
# Thin curves that tend to a line

Let thick curves of bounded mass tend to a line `w = w₀`, with a multiplicity. If their two-forms
vanish in one direction of this line, then they tend weakly to the line.

## Main results

* `EmbeddedContact.tendsto_setIntegral_abs_apply`: the parts along the line tend to zero.
* `EmbeddedContact.TendstoZeros.tendsto_setIntegral_line`: weak convergence.
-/

open Complex Filter MeasureTheory Metric Topology

noncomputable section

namespace EmbeddedContact

variable {K s ρ : ℝ} {p : ℂ × ℂ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hs : s < ρ) (hε : ∀ᶠ n in atTop, 0 < ε n)
  (hε0 : Tendsto ε atTop (𝓝 0)) (hτ : ∀ᶠ n in atTop,
    IsThickCurve (fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) K (ε n) (ball p ρ) (Z n) (τ n) ∧
      ∫ q in ball p ρ, ‖τ n q‖ ≤ K)
  (ht : ∀ᶠ n in atTop, ∀ q ∈ ball p s, ∀ w, τ n q ![(I, 0), w] = 0)
include hs hε hε0 hτ ht

/-- If the two-forms vanish in one direction of the first factor, then the parts in the other one
tend to zero. -/
theorem tendsto_setIntegral_abs_apply (w : ℂ) :
    Tendsto (fun n => ∫ q in ball p s, |τ n q ![(1, 0), (0, w)]|) atTop (𝓝 0) := by
  refine (tendsto_setIntegral_abs_sub hs hε hε0 hτ (I, 0) (0, -I * w)).congr' ?_
  filter_upwards [ht] with n hn
  refine setIntegral_congr_fun measurableSet_ball fun q hq => ?_
  have h1 : I • ((I, 0) : ℂ × ℂ) = -(1, 0) := by simp
  have h2 : I • ((0, -I * w) : ℂ × ℂ) = (0, w) := by simp [← mul_assoc]
  rw [hn q hq, sub_zero]
  obtain ⟨B, hB⟩ := exists_pairing (E := ℂ × ℂ)
  simp only [smul_apply, ContinuousLinearMap.id_apply, h1, h2, ← hB, map_neg, neg_apply, abs_neg]

/-- **Weak convergence to a line.** -/
theorem TendstoZeros.tendsto_setIntegral_line {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hVs : V ⊆ ball p s)
    {f : ℂ × ℂ → ℂ} (h : TendstoZeros V Z τ f) {m : ℕ} {w₀ : ℂ}
    (hf : ∀ x ∈ V, analyticOrderAt (fun w => f (x.1, w)) x.2 = if x.2 = w₀ then (m : ℕ∞) else 0)
    {g g₁ g₂ : ℂ × ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hgV : tsupport g ⊆ V)
    {A : ℝ} (hg₁ : ContinuousOn g₁ V) (h₁ : ∀ x ∈ V, ‖g₁ x‖ ≤ A) (hg₂ : ContinuousOn g₂ V)
    (h₂ : ∀ x ∈ V, ‖g₂ x‖ ≤ A) :
    Tendsto (fun n => ∫ x in V, (g x * τ n x ![(0, 1), (0, I)] + g₁ x * τ n x ![(1, 0), (0, I)] -
      g₂ x * τ n x ![(1, 0), (0, 1)])) atTop (𝓝 (m * ∫ ζ, g (ζ, w₀))) := by
  have hA : V.Nonempty → 0 ≤ A := fun ⟨x, hx⟩ => (norm_nonneg _).trans (h₁ x hx)
  have hVρ : V ⊆ ball p ρ := hVs.trans (ball_subset_ball hs.le)
  have hi : ∀ᶠ n in atTop, ∀ a b : ℂ × ℂ, IntegrableOn (fun x => τ n x ![a, b]) (ball p ρ) := by
    filter_upwards [hτ] with n ⟨hn, _⟩ a b
    exact (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b]).integrable_comp
      (IntegrableOn.of_bound measure_ball_lt_top
        (hn.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_ball) _
          (ae_restrict_of_forall_mem measurableSet_ball hn.norm_le))
  have hgi {k : ℂ × ℂ → ℝ} (hk : ContinuousOn k V) {B : ℝ} (hB : ∀ x ∈ V, ‖k x‖ ≤ B) {n : ℕ}
      {a b : ℂ × ℂ} (h : IntegrableOn (fun x => τ n x ![a, b]) (ball p ρ)) :
      IntegrableOn (fun x => k x * τ n x ![a, b]) V := by
    exact (h.mono_set hVρ).bdd_mul (hk.aestronglyMeasurable hV.measurableSet)
      (ae_restrict_of_forall_mem hV.measurableSet hB)
  -- the parts along the line
  have h0 {k : ℂ × ℂ → ℝ} (hk : ContinuousOn k V) (hkA : ∀ x ∈ V, ‖k x‖ ≤ A) (w : ℂ) :
      Tendsto (fun n => ∫ x in V, k x * τ n x ![(1, 0), (0, w)]) atTop (𝓝 0) := by
    have h3 := (tendsto_setIntegral_abs_apply hs hε hε0 hτ ht w).const_mul |A|
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hi] with n hn
    rw [← integral_const_mul]
    have h4 : IntegrableOn (fun x => |A| * |τ n x ![(1, 0), (0, w)]|) (ball p s) :=
      ((hn (1, 0) (0, w)).mono_set (ball_subset_ball hs.le)).abs.const_mul |A|
    refine (norm_integral_le_of_norm_le (h4.mono_set hVs)
      (ae_restrict_of_forall_mem hV.measurableSet fun x hx => ?_)).trans
        (setIntegral_mono_set h4 (.of_forall fun _ => by positivity) hVs.eventuallyLE)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hkA x hx).trans (le_abs_self A)) (norm_nonneg _)
  -- the part across the line
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hc
  have h4 := (h.tendsto_integral_of_isThickCurve hV hVρ isOpen_ball isBounded_ball hτ hg hc hgV
    fun x hx h0 => ?_).2
  · have h5 (ζ : ℂ) : ∑ᶠ w, (analyticOrderAt (fun w => f (ζ, w)) w).toNat * g (ζ, w) =
        m * g (ζ, w₀) := by
      have h6 (w : ℂ) : (analyticOrderAt (fun w => f (ζ, w)) w).toNat * g (ζ, w) =
          if w = w₀ then m * g (ζ, w₀) else 0 := by
        by_cases hx : (ζ, w) ∈ V
        · rw [hf _ hx]
          split_ifs with h7
          · rw [show w = w₀ from h7, ENat.toNat_natCast]
          · simp
        · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hgV h), mul_zero]
          split_ifs with h7
          · rw [← h7, image_eq_zero_of_notMem_tsupport fun h => hx (hgV h), mul_zero]
          · rfl
      rw [finsum_congr h6, finsum_eq_single _ w₀ fun w hw => if_neg hw, if_pos rfl]
    simp only [h5, integral_const_mul] at h4
    have h6 := (h4.add (h0 hg₁ h₁ I)).sub (h0 hg₂ h₂ 1)
    rw [add_zero, sub_zero] at h6
    refine h6.congr' ?_
    filter_upwards [hi] with n hn
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hgV h), zero_mul]]
    have h7 := hgi hg.continuousOn (fun x _ => hB x) (hn (0, 1) (0, I))
    have h8 := hgi hg₁ h₁ (hn (1, 0) (0, I))
    rw [← integral_add h7 h8]
    exact (integral_sub (h7.add h8) (hgi hg₂ h₂ (hn (1, 0) (0, 1)))).symm
  · have h5 := hf x (hgV hx)
    rw [analyticOrderAt_eq_top.2 (h0.mono fun w hw => not_not.1 hw)] at h5
    split_ifs at h5 <;> simp at h5

end EmbeddedContact
