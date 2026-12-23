/-
Transport of orientations near a bijective operator with one more unknown and one more equation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RealisedSigns
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# One more unknown and one more equation

A bijective operator is extended by an unknown `x` and by an equation in which the coefficient of
`x` goes from zero to a large number.  Operators of other sections that are near these transport
the orientation `1` to a sign that is given by any one solution at the start.

## Main result

* `FloerAnalysis.Orientation.exists_forall_transportSign_noBorder`: the transported sign.
-/

open Set SingularInstanton SkeinCount
open ContinuousLinearMap (IsFredholm)

namespace FloerAnalysis.Orientation

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The solutions `(z, x)` of the equations `L z + x χ = c ψ` and `m z = t κ x`, up to a small
error. -/
private theorem exists_forall_sign (L : W ≃L[ℝ] E) {χ ψ : E} {m : W →L[ℝ] ℝ}
    (hm : m (L.symm ψ) ≠ 0) {κ : ℝ} (hκ : |m (L.symm χ)| < κ) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (z : W) (x c y : ℝ),
      ‖L z + x • χ - c • ψ‖ ≤ ε * (‖z‖ + |x| + |c|) → |m z - t * κ * x| ≤ ε * (‖z‖ + |x| + |c|) →
      |y - x| ≤ ε * (‖z‖ + |x| + |c|) → (y = 0 → z = 0 ∧ x = 0 ∧ c = 0) ∧
        (t = 1 → y ≠ 0 → 0 < c * y * m (L.symm ψ)) := by
  set a := m (L.symm ψ)
  set b := m (L.symm χ)
  set A := ‖(L.symm : E →L[ℝ] W)‖
  set B := ‖m ∘L (L.symm : E →L[ℝ] W)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have ha : 0 < |a| := abs_pos.2 hm
  have hb := abs_lt.1 hκ
  have hκ0 : 0 < κ := (abs_nonneg b).trans_lt hκ
  set C := 1 + A * ‖χ‖ + (1 + A * ‖ψ‖) * (2 * κ / |a|)
  set C' := A + (1 + A * ‖ψ‖) * ((1 + B) / |a|) + C
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_mul_lt one_half_pos C'
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_mul_lt (show 0 < κ + b by linarith)
    ((1 + (κ + b) + B) * (2 * C))
  have hC : 0 ≤ C := by positivity
  have hC' : 0 ≤ C' := by positivity
  obtain ⟨ε, hε, h3, h4⟩ : ∃ ε > 0, C' * ε ≤ 1 / 2 ∧
      (1 + (κ + b) + B) * (2 * C) * ε < κ + b := by
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hC').trans h1.le,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) ?_).trans_lt h2⟩
    exact mul_nonneg (by linarith) (by linarith)
  refine ⟨ε, hε, fun t ht z x c y h5 h6 h7 => ?_⟩
  set N := ‖z‖ + |x| + |c| with hN
  set r := L z + x • χ - c • ψ with hr
  have h8 : c * a = (m z - t * κ * x) + (t * κ + b) * x - m (L.symm r) := by
    simp only [r, map_sub, map_add, map_smul, L.symm_apply_apply, smul_eq_mul, a, b]
    ring
  have h9 : |m (L.symm r)| ≤ B * (ε * N) :=
    ((m ∘L (L.symm : E →L[ℝ] W)).le_opNorm r).trans (mul_le_mul_of_nonneg_left h5 hB)
  have h10 : ‖z‖ ≤ A * (ε * N + |c| * ‖ψ‖ + |x| * ‖χ‖) := by
    have h11 : z = (L.symm : E →L[ℝ] W) (r + c • ψ - x • χ) :=
      L.injective ((by rw [hr]; abel : L z = _).trans (L.apply_symm_apply _).symm)
    have h12 : ‖r + c • ψ - x • χ‖ ≤ ε * N + |c| * ‖ψ‖ + |x| * ‖χ‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h5 ?_)) ?_)
      all_goals rw [norm_smul, Real.norm_eq_abs]
    calc ‖z‖ = ‖(L.symm : E →L[ℝ] W) (r + c • ψ - x • χ)‖ := by rw [← h11]
      _ ≤ _ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left h12 hA)
  have h11 : |c| ≤ (1 + B) / |a| * (ε * N) + 2 * κ / |a| * |x| := by
    have h12 : |(t * κ + b) * x| ≤ 2 * κ * |x| := by
      have h13 := mul_nonneg ht.1 hκ0.le
      have h14 := mul_le_mul_of_nonneg_right ht.2 hκ0.le
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg x)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ ha, ← abs_mul, h8]
    refine (abs_sub _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add h6 h12)) h9).trans_eq ?_)
    ring
  have h12 : N ≤ 2 * C * |y| := by
    have h13 : |x| ≤ |y| + ε * N := by
      linarith [abs_sub_abs_le_abs_sub x y, abs_sub_comm x y]
    have h14 := mul_le_mul_of_nonneg_left h11 (show 0 ≤ 1 + A * ‖ψ‖ by positivity)
    have h15 := mul_le_mul_of_nonneg_left h13 hC
    have h16 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ N by positivity)
    simp only [C, C'] at h15 h16 ⊢
    linarith
  refine ⟨fun hy => ?_, fun ht hy => ?_⟩
  · rw [hy, abs_zero, mul_zero] at h12
    have := norm_nonneg z
    have := abs_nonneg x
    have := abs_nonneg c
    exact ⟨norm_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
  · have h13 : |c * a - (κ + b) * y| < (κ + b) * |y| := by
      have h14 : c * a - (κ + b) * y =
          (m z - t * κ * x) - (κ + b) * (y - x) - m (L.symm r) := by
        rw [h8, ht]
        ring
      have h15 : |(κ + b) * (y - x)| ≤ (κ + b) * (ε * N) := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_left h7 (by linarith)
      calc |c * a - (κ + b) * y| ≤ ε * N + (κ + b) * (ε * N) + B * (ε * N) := h14 ▸
            (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h6 h15)) h9)
        _ = (1 + (κ + b) + B) * ε * N := by ring
        _ ≤ (1 + (κ + b) + B) * ε * (2 * C * |y|) :=
            mul_le_mul_of_nonneg_left h12 (mul_nonneg (by linarith) hε.le)
        _ = (1 + (κ + b) + B) * (2 * C) * ε * |y| := by ring
        _ < (κ + b) * |y| := mul_lt_mul_of_pos_right h4 (abs_pos.2 hy)
    rw [mul_right_comm]
    rcases lt_or_gt_of_ne hy with hy | hy
    · rw [abs_of_neg hy] at h13
      exact mul_pos_of_neg_of_neg (by linarith [(abs_lt.1 h13).2]) hy
    · rw [abs_of_pos hy] at h13
      exact mul_pos (by linarith [(abs_lt.1 h13).1]) hy

/-- Let the operator `L` be bijective, `m` a form, and let solutions `w` of `D t w = c ψ'` be close
to solutions `(z, x)` of `L z + x χ = c ψ`, `m z = t κ x`, where `x` is the value of the form `ℓ` on
`w`.  If `κ` is large, **the path `D` carries the orientation** `1` to the sign of
`c ℓ(w) m(L⁻¹ ψ)`, for any solution with `t = 0` and `c ≠ 0`. -/
theorem exists_forall_transportSign_noBorder (L : W ≃L[ℝ] E) {χ ψ : E} {m : W →L[ℝ] ℝ}
    (hm : m (L.symm ψ) ≠ 0) {κ : ℝ} (hκ : |m (L.symm χ)| < κ) :
    ∃ ε > 0, ∀ {U' T' W' E' : Type*} [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']
        [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W'] [NormedAddCommGroup E']
        [NormedSpace ℝ E'] [CompleteSpace E'] {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'}
        {Q0' : Set (U' → ℝ)} (R' : Realisation U0' T0' Q0' W' E') {D' : ℝ → U' → T'}
        {L' : ℝ → W' →L[ℝ] E'}, (∀ t ∈ Icc (0 : ℝ) 1, R'.Realises (D' t) (L' t)) →
        (∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L' t) ∧ (L' t).toLinearMap.index = 0) →
        ContinuousOn L' (Icc 0 1) → ∀ ψ' ∈ T0', ∀ ℓ ∈ Q0',
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ U0', ∀ c : ℝ, D' t w = c • ψ' → ∃ (z : W) (x : ℝ),
          ‖L z + x • χ - c • ψ‖ ≤ ε * (‖z‖ + |x| + |c|) ∧
          |m z - t * κ * x| ≤ ε * (‖z‖ + |x| + |c|) ∧ |ℓ w - x| ≤ ε * (‖z‖ + |x| + |c|) ∧
          (z = 0 → x = 0 → c = 0 → w = 0)) →
        ∀ w ∈ U0', ∀ c : ℝ, D' 0 w = c • ψ' → c * ℓ w ≠ 0 →
        TransportSign D' U0' T0' Q0' noBorder noBorder
          (SignType.sign (c * ℓ w * m (L.symm ψ)) : ℤ) := by
  obtain ⟨ε, hε, h⟩ := exists_forall_sign L hm hκ
  refine ⟨ε, hε, ?_⟩
  intro U' T' W' E' _ _ _ _ _ _ _ _ _ _ U0' T0' Q0' R' D' L' hR hL hc ψ' hψ' ℓ hℓ hn w hw c hwc hcw
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ U0', ∀ c : ℝ, D' t w = c • ψ' → ℓ w = 0 →
      w = 0 ∧ c = 0 := by
    intro t ht w hw c hwc hlw
    obtain ⟨z, x, h1, h2, h3, h4⟩ := hn t ht w hw c hwc
    obtain ⟨h5, h6, h7⟩ := (h t ht z x c _ h1 h2 h3).1 hlw
    exact ⟨h4 h5 h6 h7, h7⟩
  have h2 : ∀ w ∈ U0', ∀ c : ℝ, D' 1 w = c • ψ' → ℓ w ≠ 0 → 0 < c * ℓ w * m (L.symm ψ) := by
    intro w hw c hwc hlw
    obtain ⟨z, x, h1, h2, h3, h4⟩ := hn 1 ⟨zero_le_one, le_rfl⟩ w hw c hwc
    exact (h 1 ⟨zero_le_one, le_rfl⟩ z x c _ h1 h2 h3).2 rfl hlw
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, (singleBorder ψ' ℓ).IsFraming (D' t) U0' T0' Q0' := by
    refine fun t ht => R'.isFraming_of_injective (hR t ht) (hL t ht).1 (fun _ => hψ') (fun _ => hℓ)
      ?_ ?_
    · rw [(hL t ht).2]
      rfl
    · intro u hu (p : Fin 1 → ℝ) hp
      obtain ⟨h3, h4⟩ := (extend_single_iff (f := 0) (y := 0)).1 hp
      obtain ⟨h5, h6⟩ := h1 t ht u hu (-p 0)
        (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h3) h4
      refine ⟨h5, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact neg_eq_zero.1 h6
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, (∀ v ∈ U0', D' t v = 0 → ℓ v = 0) →
      (noBorder : Border U' T').IsFraming (D' t) U0' T0' Q0' := by
    refine fun t ht h3 => R'.isFraming_of_injective (hR t ht) (hL t ht).1 (fun j => j.elim0)
      (fun j => j.elim0) ?_ fun u hu p hp => ⟨?_, funext fun j => j.elim0⟩
    · rw [(hL t ht).2]
      rfl
    · have h4 : D' t u = 0 := by
        have h5 : D' t u + ∑ j : Fin 0, _ = 0 := congrArg Prod.fst hp
        simpa using h5
      exact (h1 t ht u hu 0 (by rw [h4, zero_smul]) (h3 u hu h4)).1
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcw
  have hlw0 : ℓ w ≠ 0 := right_ne_zero_of_mul hcw
  obtain ⟨lw, hlw⟩ := R'.exists_form ℓ hℓ
  let A : U0' →ₗ[ℝ] T' := (hR 0 i0).isLinearMap.mk' _
  have f0 : (noBorder : Border U' T').IsFraming (D' 0) U0' T0' Q0' := by
    refine hn 0 i0 fun v hv hDv => ?_
    have h3 : A (ℓ w • ⟨v, hv⟩ - ℓ v • ⟨w, hw⟩) = -(ℓ v * c) • ψ' := by
      have h4 : A ⟨v, hv⟩ = 0 := hDv
      have h5 : A ⟨w, hw⟩ = c • ψ' := hwc
      rw [map_sub, map_smul, map_smul, h4, h5]
      module
    have h4 : ℓ (ℓ w • ⟨v, hv⟩ - ℓ v • ⟨w, hw⟩ : U0') = 0 := by
      rw [hlw, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, ← hlw, ← hlw]
      exact sub_eq_zero.2 (mul_comm _ _)
    simpa [hc0] using (h1 0 i0 _ (Subtype.prop _) _ h3 h4).2
  have f1 : (noBorder : Border U' T').IsFraming (D' 1) U0' T0' Q0' := by
    refine hn 1 i1 fun v hv hDv => by_contra fun h3 => ?_
    have := h2 v hv 0 (by rw [hDv, zero_smul]) h3
    simp at this
  obtain ⟨w', ⟨hw', hwc'⟩, -⟩ := isFraming_noBorder_iff.1 f1 ψ' hψ'
  have h3 : ℓ w' ≠ 0 := fun h3 => one_ne_zero (h1 1 i1 w' hw' 1 (by rw [hwc', one_smul]) h3).2
  have h4 := h2 w' hw' 1 (by rw [hwc', one_smul]) h3
  have s0 : relSign (D' 0) (U0' : Set U') T0' Q0' noBorder (singleBorder ψ' ℓ) =
      -(SignType.sign (c⁻¹ * ℓ w) : ℤ) := by
    have h5 : D' 0 (c⁻¹ • w) = ψ' := by
      have h6 : A (c⁻¹ • ⟨w, hw⟩) = c⁻¹ • c • ψ' := (A.map_smul _ _).trans (congrArg _ hwc)
      rwa [inv_smul_smul₀ hc0] at h6
    have h6 : ℓ (c⁻¹ • w) = c⁻¹ * ℓ w := by
      have h7 := hlw (c⁻¹ • ⟨w, hw⟩)
      rwa [map_smul, map_smul, ← hlw] at h7
    rw [relSign_comm (hR 0 i0).isLinearMap, relSign_singleBorder (hR 0 i0).isLinearMap (hs 0 i0) f0
      (U0'.smul_mem _ hw) h5, h6]
  have h5 := transportSign_singleBorder (fun t ht => (hR t ht).isLinearMap) hs (fun f hf y => ?_)
    noBorder noBorder
  · rw [s0, relSign_singleBorder (hR 1 i1).isLinearMap (hs 1 i1) f1 hw' hwc', neg_mul_neg] at h5
    have h6 : c * ℓ w * m (L.symm ψ) =
        c⁻¹ * ℓ w * ℓ w' * (c ^ 2 * (1 * ℓ w' * m (L.symm ψ)) / ℓ w' ^ 2) := by
      field_simp
    have h7 : 0 < c ^ 2 * (1 * ℓ w' * m (L.symm ψ)) / ℓ w' ^ 2 :=
      div_pos (mul_pos (by positivity) h4) (by positivity)
    rw [h6, sign_mul, sign_pos h7, mul_one, sign_mul, SignType.coe_mul]
    exact h5
  · obtain ⟨h6, h7⟩ := R'.continuousOn_solve hR (fun t ht => (hL t ht).1) hc hs f hf fun _ => y
    refine ⟨_, _, fun t ht => ?_, continuousOn_pi.1 h6 (0 : Fin 1), h7⟩
    have h8 := Border.solve_spec ((hs t ht).2.2.2.2 f hf fun _ => y).exists
    exact ⟨h8.1, extend_single_iff.1 h8.2⟩

end FloerAnalysis.Orientation
