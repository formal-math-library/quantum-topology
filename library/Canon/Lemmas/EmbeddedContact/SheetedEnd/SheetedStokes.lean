/-
Stokes' theorem for holomorphic curves near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SingularStokes
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Sums

/-!
# Stokes' theorem for functions with several values

One-forms given by the values of a holomorphic curve near a closed orbit are smooth except at
isolated points.  If they are bounded by the derivatives of the values, Stokes' theorem holds.

## Main results

* `EmbeddedContact.Ends.IsSheetedOn.countable_singular`: the singular points are countable.
* `EmbeddedContact.Ends.IsSheetedOn.integral_le_sub`: Stokes' theorem.
-/

open Filter Topology Function Set MeasureTheory
open scoped ContDiff

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {S : Set ℝ} {s₀ : ℝ} {n : ℕ}
  {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- There are at most countably many singular points. -/
theorem IsSheetedOn.countable_singular (h : IsSheetedOn K S y y') :
    {x : ℝ × ℝ | x.1 ∈ S ∧ ¬Injective (y x)}.Countable := by
  refine (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_iff_nhdsNE.2 fun x hx => ?_)
  rw [inf_principal_eq_bot]
  filter_upwards [h.eventually_injective x hx.1] with x' hx' h'
  exact h'.2 hx'

/-- The size of such forms near the singular points. -/
theorem IsSheetedOn.exists_norm_le_rpow (h : IsSheetedOn K S y y') (hS : IsOpen S)
    {β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hβ : ∀ x : ℝ × ℝ, x.1 ∈ S → Injective (y x) → ContDiffAt ℝ 1 β x)
    (hb : ∀ x : ℝ × ℝ, x.1 ∈ S → ∃ C, ∀ᶠ x' in 𝓝[≠] x, ‖β x'‖ ≤ C * (1 + ∑ i, ‖y' x' i‖))
    (x : ℝ × ℝ) (hx : x.1 ∈ S) : ∃ C, ∀ᶠ x' in 𝓝[≠] x,
      ContDiffAt ℝ 1 β x' ∧ ‖β x'‖ ≤ C * ‖x' - x‖ ^ (((max n 1 : ℕ) : ℝ)⁻¹ - 1) := by
  obtain ⟨C, hC⟩ := hb x hx
  obtain ⟨B, hB⟩ := h.exists_norm_le x hx
  have h2 : ∀ᶠ x' in 𝓝[≠] x, ‖x' - x‖ ≤ 1 := nhdsWithin_le_nhds <| by
    filter_upwards [Metric.closedBall_mem_nhds x one_pos] with x' hx'
    rwa [← dist_eq_norm]
  refine ⟨|C| * (1 + n * |B|), ?_⟩
  filter_upwards [h.eventually_injective x hx, nhdsWithin_le_nhds
    ((hS.preimage continuous_fst).mem_nhds hx), hC, hB, h2,
      self_mem_nhdsWithin] with x' h1 h2 hC hB h3 h4
  refine ⟨hβ x' h2 h1, hC.trans ?_⟩
  set N := ‖x' - x‖ ^ (((max n 1 : ℕ) : ℝ)⁻¹ - 1)
  have h5 : 1 ≤ N := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (norm_pos_iff.2 (sub_ne_zero.2 h4)) h3 (sub_nonpos.2 (Nat.cast_inv_le_one _))
  have h6 (i : Fin n) : ‖y' x' i‖ ≤ |B| * N := by
    refine (hB i).trans ?_
    rw [← max_eq_left (Nat.one_le_of_lt i.2)]
    gcongr
    exact le_abs_self B
  calc _ ≤ |C| * (N + n * (|B| * N)) := by
        gcongr
        · exact le_abs_self C
        · simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h6 i
    _ = _ := by ring

/-- **Stokes' theorem** for forms that are smooth where the values are different. -/
theorem IsSheetedOn.integral_le_sub (h : IsSheetedOn K S y y') (hS : IsOpen S)
    {β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {g : ℝ × ℝ → ℝ} {s₁ s₂ : ℝ} (h0 : Icc s₁ s₂ ⊆ S) (hs : s₁ ≤ s₂)
    (hp : ∀ s t, β (s, t + 1) = β (s, t) ∧ g (s, t + 1) = g (s, t))
    (hβ : ∀ x : ℝ × ℝ, x.1 ∈ S → Injective (y x) → ContDiffAt ℝ 1 β x)
    (hb : ∀ x : ℝ × ℝ, x.1 ∈ S → ∃ C, ∀ᶠ x' in 𝓝[≠] x, ‖β x'‖ ≤ C * (1 + ∑ i, ‖y' x' i‖))
    (hg : IntegrableOn g (Icc s₁ s₂ ×ˢ Icc 0 1))
    (hd : ∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → Injective (y x) →
      g x ≤ fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0)) :
    ∫ x in Icc s₁ s₂ ×ˢ Icc 0 1, g x ≤
      (∫ t in (0 : ℝ)..1, β (s₂, t) (0, 1)) - ∫ t in (0 : ℝ)..1, β (s₁, t) (0, 1) := by
  classical
  let G (x : ℝ × ℝ) : ℝ := if Injective (y x) then g x else
    fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0)
  have hG : g =ᵐ[volume.restrict (Icc s₁ s₂ ×ˢ Icc 0 1)] G := by
    refine (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2 ?_
    filter_upwards [h.countable_singular.ae_notMem volume] with x hx hxI
    have : Injective (y x) := by_contra fun hi => hx ⟨h0 hxI.1, hi⟩
    exact (if_pos this).symm
  rw [integral_congr_ae hG]
  refine integral_le_sub_of_singular (b := ((max n 1 : ℕ) : ℝ)⁻¹) (by positivity)
    (Nat.cast_inv_le_one _) hs (fun s t => ⟨(hp s t).1, ?_⟩) (fun x hx => ?_)
    (hg.congr_fun_ae hG) fun x hx _ => ?_
  · have h1 : fderiv ℝ β (s, t + 1) = fderiv ℝ β (s, t) := by
      have h2 : (fun x : ℝ × ℝ => β (x + (0, 1))) = β := funext fun x => by
        rw [← (hp x.1 x.2).1]
        exact congr_arg β (by ext <;> simp)
      have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := β) (x := (s, t)) (0, 1)
      rw [h2] at h3
      rw [h3]
      exact congr_arg _ (by ext <;> simp)
    simp only [G, h.map_add_one s t, (hp s t).2, h1]
  · exact h.exists_norm_le_rpow hS hβ hb x (h0 hx)
  · by_cases hi : Injective (y x)
    · simpa only [G, if_pos hi] using hd x hx hi
    · simp only [G, if_neg hi, le_refl]

/-- Stokes' theorem over a half-cylinder. -/
theorem IsSheeted.integral_le_sub (h : IsSheeted K s₀ y y') {β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    {g : ℝ × ℝ → ℝ} {s₁ s₂ : ℝ} (h0 : s₀ < s₁) (hs : s₁ ≤ s₂)
    (hp : ∀ s t, β (s, t + 1) = β (s, t) ∧ g (s, t + 1) = g (s, t))
    (hβ : ∀ x : ℝ × ℝ, s₀ < x.1 → Injective (y x) → ContDiffAt ℝ 1 β x)
    (hb : ∀ x : ℝ × ℝ, s₀ < x.1 → ∃ C, ∀ᶠ x' in 𝓝[≠] x, ‖β x'‖ ≤ C * (1 + ∑ i, ‖y' x' i‖))
    (hg : IntegrableOn g (Icc s₁ s₂ ×ˢ Icc 0 1))
    (hd : ∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → Injective (y x) →
      g x ≤ fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0)) :
    ∫ x in Icc s₁ s₂ ×ˢ Icc 0 1, g x ≤
      (∫ t in (0 : ℝ)..1, β (s₂, t) (0, 1)) - ∫ t in (0 : ℝ)..1, β (s₁, t) (0, 1) :=
  h.toIsSheetedOn.integral_le_sub isOpen_Ioi (fun _ hs => h0.trans_le hs.1) hs hp hβ hb hg hd

end EmbeddedContact.Ends
