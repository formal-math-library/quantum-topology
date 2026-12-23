/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Relation

/-!
# A new vertex with the number of a neighbour

An edge of a linear complex is starred at an inner point, and the new vertex gets the number of one
end of the edge.  Then the barycentric coordinates before and after are joined by a deformation.

## Main result

* `DefectTQFT.Linear.isDeformation_merge`: the deformation.
-/

open Set Filter Topology Manifold

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- A function plus a multiple of the smaller one of two others grows at `x` if it does so with each
of the two that is smallest there. -/
theorem growsAt_add_mul_min {Φ f g : E → ℝ} {x u : E} {m r r' d : ℝ} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x)
    (hΦ : ∀ᶠ q : E × ℝ in 𝓝 (x, 0), Φ (q.1 + q.2 • u) = Φ q.1 + q.2 * m)
    (h₁ : ∀ᶠ q : E × ℝ in 𝓝 (x, 0), f (q.1 + q.2 • u) = f q.1 + q.2 * r)
    (h₂ : ∀ᶠ q : E × ℝ in 𝓝 (x, 0), g (q.1 + q.2 • u) = g q.1 + q.2 * r')
    (hr : f x ≤ g x → 0 < m + d * r) (hr' : g x ≤ f x → 0 < m + d * r') :
    GrowsAt 𝓘(ℝ, E) (fun z => Φ z + d * min (f z) (g z)) x u := by
  have hfst : Tendsto (fun q : E × ℝ => q.1) (𝓝 (x, 0)) (𝓝 x) := continuous_fst.tendsto (x, (0 : ℝ))
  have hpos : ∀ᶠ q : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, 0 < q.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  suffices h : ∃ κ > (0 : ℝ), ∀ᶠ q : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, κ * q.2 ≤
      Φ (q.1 + q.2 • u) + d * min (f (q.1 + q.2 • u)) (g (q.1 + q.2 • u)) -
        (Φ q.1 + d * min (f q.1) (g q.1)) from h
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · refine ⟨_, hr h.le, ?_⟩
    have h₃ := hf.eventually_lt hg h
    filter_upwards [prod_le_nhds x hΦ, prod_le_nhds x h₁, prod_le_nhds x (hfst.eventually h₃),
      prod_le_nhds x ((tendsto_add_smul x u).eventually h₃)] with q h₄ h₅ h₆ h₇
    rw [min_eq_left h₆.le, min_eq_left h₇.le, h₄, h₅]
    linarith
  · refine ⟨min (m + d * r) (m + d * r'), lt_min (hr h.le) (hr' h.ge), ?_⟩
    filter_upwards [prod_le_nhds x hΦ, prod_le_nhds x h₁, prod_le_nhds x h₂, hpos]
      with q h₃ h₄ h₅ h₆
    have h₇ := mul_le_mul_of_nonneg_right (min_le_left (m + d * r) (m + d * r')) h₆.le
    have h₈ := mul_le_mul_of_nonneg_right (min_le_right (m + d * r) (m + d * r')) h₆.le
    rw [h₃, h₄, h₅]
    rcases le_total 0 d with hd | hd
    · rcases min_cases (f q.1 + q.2 * r) (g q.1 + q.2 * r') with ⟨h₉, -⟩ | ⟨h₉, -⟩
      · rw [h₉]
        linarith [mul_le_mul_of_nonneg_left (min_le_left (f q.1) (g q.1)) hd]
      · rw [h₉]
        linarith [mul_le_mul_of_nonneg_left (min_le_right (f q.1) (g q.1)) hd]
    · rcases min_cases (f q.1) (g q.1) with ⟨h₉, -⟩ | ⟨h₉, -⟩
      · rw [h₉]
        linarith [mul_le_mul_of_nonpos_left
          (min_le_left (f q.1 + q.2 * r) (g q.1 + q.2 * r')) hd]
      · rw [h₉]
        linarith [mul_le_mul_of_nonpos_left
          (min_le_right (f q.1 + q.2 * r) (g q.1 + q.2 * r')) hd]
  · refine ⟨_, hr' h.le, ?_⟩
    have h₃ := hg.eventually_lt hf h
    filter_upwards [prod_le_nhds x hΦ, prod_le_nhds x h₂, prod_le_nhds x (hfst.eventually h₃),
      prod_le_nhds x ((tendsto_add_smul x u).eventually h₃)] with q h₄ h₅ h₆ h₇
    rw [min_eq_right h₆.le, min_eq_right h₇.le, h₄, h₅]
    linarith

/-- **A new vertex with the number of a neighbour.**  The functions `F` are coordinates for the
vertices `p`.  They are deformed when the edge from `p k` to `p i` is starred at an inner point and
the new vertex gets the number `k`. -/
theorem isDeformation_merge {p : Fin N → E} {F : E → Fin N → ℝ} {U K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) (hF : ∀ z ∈ K, 0 < F z ∧ HasVerticesAt p F z ∧ IsLipschitzAt 𝓘(ℝ, E) F z)
    {k i : Fin N} (hki : k ≠ i) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hmin : ∀ z ∉ K, min (F z k / α) (F z i / β) = 0) :
    IsDeformation 𝓘(ℝ, E) U F fun z =>
      F z + (β * min (F z k / α) (F z i / β)) • (Pi.single k 1 - Pi.single i 1) := by
  refine ⟨K, hKU, hK, fun z hz => by simp [hmin z hz], fun x hx => ?_⟩
  obtain ⟨hx₀, hv, hL⟩ := hF x hx
  obtain ⟨hF₀, j, hj⟩ := Pi.lt_def.1 hx₀
  have hcont : ContinuousAt F x := by
    obtain ⟨C, V, hV, hC⟩ := isLipschitzAt_iff.1 hL
    exact hC.continuousOn.continuousAt hV
  refine ⟨hL, ?_, fun s hs c hc hc₀ hmax => ?_⟩
  · obtain ⟨C, V, hV, hC⟩ := isLipschitzAt_iff.1 hL
    have h₁ (l : Fin N) (γ : ℝ) :=
      (γ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l).lipschitz
    have h₂ := LipschitzWith.id.add ((ContinuousLinearMap.toSpanSingleton ℝ
      (β • (Pi.single k 1 - Pi.single i 1 : Fin N → ℝ))).lipschitz.comp ((h₁ k α).min (h₁ i β)))
    refine isLipschitzAt_iff.2 ⟨_, V, hV, fun z hz z' hz' =>
      (h₂.comp_lipschitzOnWith hC hz hz').trans_eq' ?_⟩
    simp [smul_smul, mul_comm, div_eq_inv_mul]
  obtain ⟨v, hv₀⟩ : ∃ v : Fin N → ℝ, v = Pi.single k 1 - Pi.single i 1 := ⟨_, rfl⟩
  have hvk : v k = 1 := by simp [hv₀, hki]
  have hvi : v i = -1 := by simp [hv₀, hki.symm]
  have hvl : ∀ l, l ≠ k → l ≠ i → v l = 0 := fun l hk hi => by simp [hv₀, hk, hi]
  have hG : ∀ z l, ((1 - s) • F + s • fun z =>
      F z + (β * min (F z k / α) (F z i / β)) • (Pi.single k 1 - Pi.single i 1) : E → Fin N → ℝ)
        z l = F z l + s * β * min (F z k / α) (F z i / β) * v l := fun z l => by
    simp only [hv₀, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  simp only [hG] at hmax ⊢
  obtain ⟨h, hh⟩ : ∃ h, h = min (F x k / α) (F x i / β) := ⟨_, rfl⟩
  simp only [← hh] at hmax
  have hh₀ : 0 ≤ h := hh ▸ le_min (div_nonneg (hF₀ k) hα.le) (div_nonneg (hF₀ i) hβ.le)
  -- the multiple of `p k - p i` in the direction of growth
  obtain ⟨d, hd⟩ : ∃ d, d = c k - c i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = if h = 0 then 0 else d * ((β / α) ^ 2 + (1 - s)⁻¹) := ⟨_, rfl⟩
  have hsum : ∀ y : Fin N → ℝ, ∑ l, y l * v l = y k - y i := fun y => by
    simp [hv₀, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  have he₀ : ∑ l, (c + w • v) l = 0 := by
    have := hsum fun _ => 1
    simp only [one_mul, sub_self] at this
    simp [Finset.sum_add_distrib, hc₀, ← Finset.mul_sum, this]
  have he : ∀ l, (c + w • v) l ≠ 0 → 0 < F x l := fun l hl => by
    rcases hh₀.eq_or_lt' with h₀ | h₀
    · have h₁ : c l ≠ 0 := by simpa [hw, h₀] using hl
      simpa [h₀] using hj.trans_le (by simpa [h₀] using hmax l h₁ j)
    · have h₁ := h₀
      rw [hh, lt_min_iff, div_pos_iff_of_pos_right hα, div_pos_iff_of_pos_right hβ] at h₁
      rcases eq_or_ne l k with rfl | hk
      · exact h₁.1
      rcases eq_or_ne l i with rfl | hi
      · exact h₁.2
      have h₂ := hmax l (by simpa [hvl l hk hi] using hl) k
      rw [hvk, hvl l hk hi, mul_one, mul_zero, add_zero] at h₂
      linarith [mul_nonneg (mul_nonneg hs.1 hβ.le) h₀.le]
  have hsq : ∑ l, c l * (c + w • v) l = ∑ l, c l ^ 2 + w * d := by
    rw [hd, ← hsum c, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hc₁ : ∀ l, c l ^ 2 ≤ ∑ l, c l ^ 2 := fun l =>
    Finset.single_le_sum (f := fun l => c l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l)
  have hc₂ : 0 < ∑ l, c l ^ 2 := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hc
    exact (sq_pos_of_ne_zero hl).trans_le (hc₁ l)
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ l, (c + w • v) l • p l := ⟨_, rfl⟩
  have h₁ := hv _ he₀ he
  rw [← hu] at h₁
  have h₂ := growsAt_add_mul_min (Φ := fun z => ∑ l, c l * F z l) (f := fun z => F z k / α)
    (g := fun z => F z i / β) (x := x) (u := u) (m := ∑ l, c l * (c + w • v) l)
    (r := (c + w • v) k / α) (r' := (c + w • v) i / β) (d := s * β * d)
    (((continuous_apply k).continuousAt.comp hcont).div_const α)
    (((continuous_apply i).continuousAt.comp hcont).div_const β)
    (h₁.mono fun q hq => ?_) (h₁.mono fun q hq => ?_) (h₁.mono fun q hq => ?_) (fun hle => ?_)
    fun hle => ?_
  · refine ⟨u, ?_⟩
    convert h₂ using 2 with z
    rw [hd, ← hsum c, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  · rw [hq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [min_eq_left hle] at hh
    rw [hsq]
    rcases hh₀.eq_or_lt' with h₀ | h₀
    · have h₃ : (c + w • v) k = 0 := by_contra fun h₃ =>
        (he k h₃).ne' ((div_eq_zero_iff.1 (hh ▸ h₀)).resolve_right hα.ne')
      rwa [h₃, hw, if_pos h₀, zero_mul, add_zero, zero_div, mul_zero, add_zero]
    · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvk, mul_one, hw, if_neg h₀.ne']
      have h₃ : 0 ≤ (1 - s)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hs.2)
      have h₄ : 0 ≤ β / α := by positivity
      have h₅ : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
      have h₆ := hs.1
      have h₇ := hc₁ k
      generalize ∑ l, c l ^ 2 = C at *
      generalize (1 - s)⁻¹ = t at *
      rw [show s * β * d * ((c k + d * ((β / α) ^ 2 + t)) / α) =
        s * (β / α) * d * (c k + d * ((β / α) ^ 2 + t)) by ring]
      generalize β / α = γ at *
      have h₈ : 0 ≤ (s * γ * d + c k / 2) ^ 2 := sq_nonneg _
      have h₉ : (s * γ * d) ^ 2 ≤ d ^ 2 * γ ^ 2 := by
        rw [mul_pow, mul_pow]
        nlinarith [mul_nonneg (sq_nonneg γ) (sq_nonneg d)]
      have h₁₀ : 0 ≤ d ^ 2 * t := by positivity
      have h₁₁ : 0 ≤ s * γ * d ^ 2 * (γ ^ 2 + t) := by positivity
      linarith
  · rw [min_eq_right hle] at hh
    rw [hsq]
    rcases hh₀.eq_or_lt' with h₀ | h₀
    · have h₃ : (c + w • v) i = 0 := by_contra fun h₃ =>
        (he i h₃).ne' ((div_eq_zero_iff.1 (hh ▸ h₀)).resolve_right hβ.ne')
      rwa [h₃, hw, if_pos h₀, zero_mul, add_zero, zero_div, mul_zero, add_zero]
    · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvi, hw, if_neg h₀.ne']
      have h₂ : ∀ y, s * β * d * (y / β) = s * d * y := fun y => by field_simp
      rw [h₂]
      rcases hs.2.lt_or_eq with h₃ | rfl
      · have h₄ : (1 - s) * (1 - s)⁻¹ = 1 := mul_inv_cancel₀ (sub_pos.2 h₃).ne'
        have h₅ : 0 ≤ (s * d + c i / 2) ^ 2 := sq_nonneg _
        have h₆ : (s * d) ^ 2 ≤ d ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg d) (pow_le_one₀ hs.1 hs.2)
        have h₇ : 0 ≤ (1 - s) * ((β / α) ^ 2 * d ^ 2) :=
          mul_nonneg (sub_pos.2 h₃).le (by positivity)
        have h₈ := hc₁ i
        linear_combination h₅ + h₆ + h₇ + h₈ / 4 + 3 / 4 * hc₂ - d ^ 2 * h₄
      · have h₃ : c i = 0 := by
          by_contra h₃
          have h₄ := hmax i h₃ k
          have h₅ : F x i = β * h := by rw [hh, mul_div_cancel₀ _ hβ.ne']
          have h₆ : 0 ≤ F x k := hF₀ k
          rw [hvk, hvi] at h₄
          linarith [mul_pos hβ h₀]
        rw [h₃]
        linarith

end DefectTQFT.Linear
