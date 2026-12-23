/-
Tests of flattenings with reordered vertices.
-/
import Canon.Lemmas.FurtherNotions.ReorderedFlattening
import Canon.RingTheory.KTheory.FlattenedBloch.Sanity

/-!
# Tests of flattenings with reordered vertices

* `existsUnique_isReordering`: every order of the vertices gives one flattening.
* `isReordering_comp`: orders compose.
* `isReordering_swap_mul_swap`: two exchanges of opposite pairs of vertices change nothing.
* `isReordering_even`, `isReordering_odd`: the formulas for shapes in the upper half-plane.
* `edgeParity_eq`: the edges keep their parities.
-/

noncomputable section

open Complex FlattenedBloch FurtherNotions
open scoped Real

namespace ReorderedFlatteningSanity

variable {F G H : Flattening} {σ σ' : Equiv.Perm (Fin 4)}

/-- **Every order of the vertices gives one flattening.** -/
theorem existsUnique_isReordering (σ : Equiv.Perm (Fin 4)) (F : Flattening) :
    ∃! G, IsReordering σ F G :=
  FurtherNotions.existsUnique_isReordering σ F

/-- **Orders compose.** -/
theorem isReordering_comp : IsReordering 1 F F ∧
    (IsReordering σ F G → IsReordering σ' G H → IsReordering (σ' * σ) F H) :=
  ⟨isReordering_one, isReordering_trans⟩

/-- Exchanges of two vertices and of the two others change nothing. -/
theorem isReordering_swap_mul_swap {a b c d : Fin 4} (h : [a, b, c, d].Nodup) :
    IsReordering (Equiv.swap a b * Equiv.swap c d) F F := by
  have key : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → (∀ i j, i ≠ j →
      edgePair ((Equiv.swap a b * Equiv.swap c d) i) ((Equiv.swap a b * Equiv.swap c d) j) =
        edgePair i j) ∧ Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1 := by
    decide +kernel
  intro i j hij
  rw [Flattening.edgeParam, (key a b c d h).1 i j hij, (key a b c d h).2]
  simp [Flattening.edgeParam]

/-- A flattening from two log-parameters. -/
theorem eq_of_logParam {z : ℂ} {p q : ℤ} (hz : z ≠ 0 ∧ z ≠ 1)
    (h₀ : G.logParam 0 = log z + p * π * I) (h₁ : G.logParam 1 = -log (1 - z) + q * π * I) :
    G.z.1 = z ∧ G.p = p ∧ G.q = q := by
  have h : G = ⟨⟨z, hz⟩, p, q⟩ := FlattenedBlochSanity.logParam_injective <| funext fun i => by
    have h₂ := FlattenedBlochSanity.logParam_sum G
    fin_cases i
    · exact h₀
    · exact h₁
    · simp only [Flattening.logParam, Fin.reduceFinMk, Matrix.cons_val] at h₂ h₀ h₁ ⊢
      linear_combination -h₀ - h₁
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- One log-parameter of a reordered flattening. -/
theorem logParam_eq (h : IsReordering σ F G) {i j : Fin 3} {ε : ℤˣ} {b : Fin 4} (hb : 0 ≠ b)
    (hi : edgePair (σ 0) (σ b) = i) (hj : edgePair 0 b = j) (hε : Equiv.Perm.sign σ = ε) :
    G.logParam i = (ε : ℤ) * F.logParam j := by
  subst hi hj hε
  exact (h 0 b hb).trans (zsmul_eq_mul _ _)

/-- Logarithms of the shape parameters in the upper half-plane. -/
theorem log_shape (hz : 0 < F.z.1.im) : log (1 / F.z.1) = -log F.z.1 ∧
    log (1 / (1 - F.z.1)) = -log (1 - F.z.1) ∧
    F.logParam 2 = log (1 - 1 / F.z.1) + (-1 - F.p - F.q) * π * I ∧
    F.logParam 2 = -log (F.z.1 / (F.z.1 - 1)) + (-1 - F.p - F.q) * π * I := by
  have hl := (FlattenedBlochSanity.logParam_two F).1 hz
  have h₀ := F.z.2.1
  have him : (1 - F.z.1⁻¹).im ≠ 0 := by
    rw [sub_im, one_im, inv_im, zero_sub, neg_div, neg_neg]
    exact (div_pos hz (normSq_pos.2 h₀)).ne'
  have inv : ∀ {w : ℂ}, w.im ≠ 0 → log w⁻¹ = -log w := fun {w} hw =>
    log_inv w fun e => hw (arg_eq_pi_iff.1 e).2
  refine ⟨by rw [one_div, inv hz.ne'], by rw [one_div, inv (by simpa using hz.ne')],
    by rw [one_div, hl], ?_⟩
  rw [show F.z.1 / (F.z.1 - 1) = (1 - F.z.1⁻¹)⁻¹ by field_simp, inv him, neg_neg, hl]

/-- **The orders of the same orientation**, for a shape in the upper half-plane. -/
theorem isReordering_even (hz : 0 < F.z.1.im) :
    (IsReordering (Equiv.swap 1 2 * Equiv.swap 2 3) F G →
      G.z.1 = 1 / (1 - F.z.1) ∧ G.p = F.q ∧ G.q = -1 - F.p - F.q) ∧
    (IsReordering (Equiv.swap 2 3 * Equiv.swap 1 2) F G →
      G.z.1 = 1 - 1 / F.z.1 ∧ G.p = -1 - F.p - F.q ∧ G.q = F.p) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_shape hz
  have h₀ := F.z.2.1
  have h₁ := sub_ne_zero.2 F.z.2.2
  have h₁' := sub_ne_zero.2 F.z.2.2.symm
  refine ⟨fun h => eq_of_logParam ⟨one_div_ne_zero h₁', fun e => h₀ ?_⟩ ?_ ?_,
    fun h => eq_of_logParam ⟨fun e => h₁ ?_, fun e => h₀ ?_⟩ ?_ ?_⟩
  · field_simp at e
    linear_combination e
  · rw [logParam_eq h (b := 3) (j := 1) (ε := 1) (by decide) (by decide) rfl (by decide), h2]
    simp [Flattening.logParam]
  · rw [logParam_eq h (b := 2) (j := 2) (ε := 1) (by decide) (by decide) rfl (by decide), h4]
    rw [show 1 - 1 / (1 - F.z.1) = F.z.1 / (F.z.1 - 1) by field_simp; ring]
    push_cast
    ring
  · field_simp at e
    linear_combination e
  · simpa using e
  · rw [logParam_eq h (b := 2) (j := 2) (ε := 1) (by decide) (by decide) rfl (by decide), h3]
    push_cast
    ring
  · rw [logParam_eq h (b := 1) (j := 0) (ε := 1) (by decide) (by decide) rfl (by decide),
      sub_sub_cancel, h1]
    simp [Flattening.logParam]

/-- **The orders of the other orientation**, for a shape in the upper half-plane. -/
theorem isReordering_odd (hz : 0 < F.z.1.im) :
    (IsReordering (Equiv.swap 2 3) F G →
      G.z.1 = 1 / F.z.1 ∧ G.p = -F.p ∧ G.q = 1 + F.p + F.q) ∧
    (IsReordering (Equiv.swap 1 3) F G →
      G.z.1 = 1 - F.z.1 ∧ G.p = -F.q ∧ G.q = -F.p) ∧
    (IsReordering (Equiv.swap 1 2) F G →
      G.z.1 = F.z.1 / (F.z.1 - 1) ∧ G.p = 1 + F.p + F.q ∧ G.q = -F.q) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_shape hz
  have h₀ := F.z.2.1
  have h₁ := sub_ne_zero.2 F.z.2.2
  have h₁' := sub_ne_zero.2 F.z.2.2.symm
  refine ⟨fun h => eq_of_logParam ⟨one_div_ne_zero h₀, fun e => h₁ ?_⟩ ?_ ?_,
    fun h => eq_of_logParam ⟨h₁', fun e => h₀ ?_⟩ ?_ ?_,
    fun h => eq_of_logParam ⟨div_ne_zero h₀ h₁, fun e => ?_⟩ ?_ ?_⟩
  · field_simp at e
    linear_combination -e
  · rw [logParam_eq h (b := 1) (j := 0) (ε := -1) (by decide) (by decide) rfl (by decide), h1]
    simp [Flattening.logParam]
    ring
  · rw [logParam_eq h (b := 2) (j := 2) (ε := -1) (by decide) (by decide) rfl (by decide), h3]
    push_cast
    ring
  · linear_combination -e
  · rw [logParam_eq h (b := 3) (j := 1) (ε := -1) (by decide) (by decide) rfl (by decide)]
    simp [Flattening.logParam]
    ring
  · rw [logParam_eq h (b := 1) (j := 0) (ε := -1) (by decide) (by decide) rfl (by decide),
      sub_sub_cancel]
    simp [Flattening.logParam]
    ring
  · field_simp at e
    exact one_ne_zero (α := ℂ) (by linear_combination e)
  · rw [logParam_eq h (b := 2) (j := 2) (ε := -1) (by decide) (by decide) rfl (by decide), h4]
    push_cast
    ring
  · rw [logParam_eq h (b := 3) (j := 1) (ε := -1) (by decide) (by decide) rfl (by decide),
      show 1 - F.z.1 / (F.z.1 - 1) = 1 / (1 - F.z.1) by field_simp; ring, h2]
    simp [Flattening.logParam]
    ring

/-- The parities after an exchange of two pairs of edges. -/
theorem parity_swap {τ : Equiv.Perm (Fin 3)}
    (hτ : τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 2)
    (h : ∀ i, G.logParam (τ i) = -F.logParam i) (i : Fin 3) : G.parity (τ i) = F.parity i := by
  have hpow : ∀ x y : ZMod 2, (-1 : ℂ) ^ x.val * (-1) ^ y.val = 1 → x = y := by
    intro x y
    rcases FlattenedBlochSanity.two_cases x with rfl | rfl <;>
      rcases FlattenedBlochSanity.two_cases y with rfl | rfl <;> norm_num [ZMod.val_one]
  have hz := F.z.2.1
  have hz₁ := sub_ne_zero.2 F.z.2.2
  have hz' := sub_ne_zero.2 F.z.2.2.symm
  obtain ⟨e₀, e₁⟩ := FurtherTheory.FlattenedBlochGroup.exp_two_mul_logParam F
  have hs := FlattenedBlochSanity.logParam_sum F
  have e₂ : exp (2 * F.logParam 2) = ((1 - F.z.1) / F.z.1) ^ 2 := by
    rw [show 2 * F.logParam 2 = -(2 * F.logParam 1) - 2 * F.logParam 0 by linear_combination 2 * hs,
      exp_sub, e₀, e₁, div_pow]
  have e₀' : exp (-(2 * F.logParam 0)) = (F.z.1 ^ 2)⁻¹ := by rw [exp_neg, e₀]
  suffices key : ∀ i, ![G.z.1, (1 - G.z.1)⁻¹, 1 - G.z.1⁻¹] (τ i) *
      ![F.z.1, (1 - F.z.1)⁻¹, 1 - F.z.1⁻¹] i = 1 by
    have h1 : exp (G.logParam (τ i)) * exp (F.logParam i) = 1 := by
      rw [h, ← exp_add, neg_add_cancel, exp_zero]
    rw [FlattenedBlochSanity.exp_logParam, FlattenedBlochSanity.exp_logParam] at h1
    exact hpow _ _ (by linear_combination h1 - (-1) ^ (G.parity (τ i)).val *
      (-1) ^ (F.parity i).val * key i)
  have hG := FurtherTheory.FlattenedBlochGroup.shape_eq G
  have hd : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ P : Fin 3 → Prop, P i → P j → P k →
      ∀ l, P l := by
    intro i j k hij hik hjk P hi hj hk l
    obtain rfl | rfl | rfl : l = i ∨ l = j ∨ l = k := by omega
    exacts [hi, hj, hk]
  rcases hτ with rfl | rfl | rfl
  · have h0 : G.logParam 0 = _ := h 1
    have h1 : G.logParam 1 = _ := h 0
    have hG' : G.z.1 = 1 - F.z.1 := by
      rw [hG, h0, h1, mul_neg, mul_neg, neg_neg, e₀, e₁]
      ring
    refine hd 0 1 2 (by decide) (by decide) (by decide) _ ?_ ?_ ?_
    · show (1 - G.z.1)⁻¹ * F.z.1 = 1
      rw [hG', sub_sub_cancel, inv_mul_cancel₀ hz]
    · show G.z.1 * (1 - F.z.1)⁻¹ = 1
      rw [hG', mul_inv_cancel₀ hz']
    · show (1 - G.z.1⁻¹) * (1 - F.z.1⁻¹) = 1
      rw [hG']
      field_simp
      ring
  · have h0 : G.logParam 0 = _ := h 0
    have h1 : G.logParam 1 = _ := h 2
    have hG' : G.z.1 = F.z.1⁻¹ := by
      rw [hG, h0, h1, mul_neg, mul_neg, neg_neg, e₀', e₂]
      field_simp
      ring
    refine hd 0 1 2 (by decide) (by decide) (by decide) _ ?_ ?_ ?_
    · show G.z.1 * F.z.1 = 1
      rw [hG', inv_mul_cancel₀ hz]
    · show (1 - G.z.1⁻¹) * (1 - F.z.1)⁻¹ = 1
      rw [hG', inv_inv, mul_inv_cancel₀ hz']
    · show (1 - G.z.1)⁻¹ * (1 - F.z.1⁻¹) = 1
      rw [hG', inv_mul_cancel₀ fun e => hz₁ ?_]
      field_simp at e
      simpa using e
  · have h0 : G.logParam 0 = _ := h 2
    have h1 : G.logParam 1 = _ := h 1
    have hG' : G.z.1 = F.z.1 / (F.z.1 - 1) := by
      rw [hG, h0, h1, mul_neg, exp_neg, e₂, mul_neg, neg_neg, ← inv_inv (exp (2 * F.logParam 1)),
        ← exp_neg, e₁]
      field_simp
      ring
    refine hd 0 1 2 (by decide) (by decide) (by decide) _ ?_ ?_ ?_
    · show (1 - G.z.1⁻¹) * F.z.1 = 1
      rw [hG']
      field_simp
      ring
    · show (1 - G.z.1)⁻¹ * (1 - F.z.1)⁻¹ = 1
      rw [hG', show 1 - F.z.1 / (F.z.1 - 1) = (1 - F.z.1)⁻¹ by field_simp; ring, inv_inv,
        mul_inv_cancel₀ hz']
    · show G.z.1 * (1 - F.z.1⁻¹) = 1
      rw [hG']
      field_simp

/-- **The edges keep their parities.** -/
theorem edgeParity_eq (h : IsReordering σ F G) {a b : Fin 4} (hab : a ≠ b) :
    G.edgeParity (σ a) (σ b) = F.edgeParity a b := by
  induction σ using Equiv.Perm.swap_induction_on generalizing G with
  | one => rw [(existsUnique_isReordering 1 F).unique h isReordering_one]; rfl
  | swap_mul σ c d hcd ih =>
    obtain ⟨G', hG'⟩ := (existsUnique_isReordering σ F).exists
    obtain ⟨H, hH⟩ := (existsUnique_isReordering (Equiv.swap c d) G').exists
    obtain rfl := (existsUnique_isReordering _ F).unique h (isReordering_trans hG' hH)
    obtain ⟨τ, hτ⟩ := exists_edgePair (Equiv.swap c d)
    rw [← ih hG', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Flattening.edgeParity,
      hτ _ _ (σ.injective.ne hab)]
    refine parity_swap (exists_swap _ _ hcd τ hτ) (fun i => ?_) _
    rw [(isReordering_iff hτ).1 hH, Equiv.Perm.sign_swap hcd]
    simp

end ReorderedFlatteningSanity

end
