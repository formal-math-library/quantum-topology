/-
The index of one handle against a form of its first order term.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.IndexForm
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The index of one handle with a free first order term

The second order term of one handle, increased by any function of the first order term,
takes a negative value.  Indeed some variation `(a, b) ≠ 0` of first order term
zero has second order term at most zero: if neither letter has a fixed vector, the second order
term on these variations is `2 ⟪J (A z), C z⟫` with `A = (1 - B)⁻¹ - 1/2` and
`C = (E - 1)⁻¹ + 1/2` skew and commuting with `J`, a form of trace zero.  Along this variation
the term is a parabola of non-zero slope at a move of the first letter.

This is what connectedness of the fibres over one fixed letter needs: the fixed letter supplies
the function of the first order term of the last handle.

## Main results

* `Goldman.CompactErgodicity.exists_handleForm_add_neg`: the negative value.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Goldman.CompactErgodicity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J : V →ₗ[ℝ] V}

/-- An orthogonal map without fixed vector is `1 + S⁻¹`, where `S + 1/2` is skew. -/
theorem exists_inverse_sub_one (F : V ≃ₗᵢ[ℝ] V) (hF : ∀ u, F u = u → u = 0)
    (hFJ : ∀ x, J (F x) = F (J x)) :
    ∃ S C : V →ₗ[ℝ] V, (∀ z, F (S z) = S z + z) ∧ (∀ z, C z = S z + (1 / 2 : ℝ) • z) ∧
      (∀ x y, ⟪C x, y⟫ = -⟪x, C y⟫) ∧ ∀ z, J (S z) = S (J z) := by
  have hi : Function.Injective (F.toLinearEquiv.toLinearMap - LinearMap.id : V →ₗ[ℝ] V) :=
    LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => hF u (sub_eq_zero.1 hu))
  let e := LinearEquiv.ofInjectiveEndo _ hi
  have hS : ∀ z, F (e.symm z) = e.symm z + z := fun z => by
    rw [← sub_eq_iff_eq_add']
    exact e.apply_symm_apply z
  refine ⟨e.symm.toLinearMap, e.symm.toLinearMap + (1 / 2 : ℝ) • LinearMap.id, hS,
    fun z => rfl, fun x y => ?_, fun z => ?_⟩
  · have h := F.inner_map_map (e.symm x) (e.symm y)
    rw [hS, hS, inner_add_left, inner_add_right, inner_add_right] at h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, LinearEquiv.coe_coe]
    linarith
  · refine e.injective ((e.apply_symm_apply (J z)).symm ▸ ?_)
    show F (J (e.symm z)) - J (e.symm z) = J z
    rw [← hFJ, ← map_sub, hS, add_sub_cancel_left]

/-- Without fixed vectors some variation of first order term zero has second order term at most
zero. -/
theorem exists_handleForm_nonpos [Nontrivial V] {B E : V ≃ₗᵢ[ℝ] V}
    (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) (hB : ∀ x, J (B x) = B (J x))
    (hE : ∀ x, J (E x) = E (J x)) (hBf : ∀ u, B u = u → u = 0) (hEf : ∀ u, E u = u → u = 0) :
    ∃ a b, b ≠ 0 ∧ handleVariation B E a b = 0 ∧ handleForm J B E a b ≤ 0 := by
  obtain ⟨R, A, hR, hA, hAskew, hRJ⟩ := exists_inverse_sub_one B hBf hB
  obtain ⟨S, C, hS, hC, hCskew, -⟩ := exists_inverse_sub_one E hEf hE
  -- `(-R z, S z)` is the variation of first order term zero of parameter `z`
  have hsum : ∀ z, handleVariation B E (-R z) (S z) = 0 := fun z => by
    rw [handleVariation, map_neg, hR, hS]
    abel
  have hform : ∀ z, handleForm J B E (-R z) (S z) = -2 * ⟪J (A z), C z⟫ := fun z => by
    simp only [handleForm, map_neg, hR, hS, hA, hC, map_add, map_smul, inner_neg_left,
      inner_neg_right, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_skew_self hJ, inner_skew_swap hJ (S z) (R z),
      inner_skew_swap hJ (S z) z]
    ring
  have hAJ : A ∘ₗ J = J ∘ₗ A := LinearMap.ext fun z => by
    simp only [LinearMap.comp_apply, hA, map_add, map_smul, hRJ]
  let b := stdOrthonormalBasis ℝ V
  have hskew : LinearMap.trace ℝ V (C ∘ₗ J ∘ₗ A) = -LinearMap.trace ℝ V (A ∘ₗ J ∘ₗ C) := by
    rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.comp_apply]
    rw [eq_neg_iff_add_eq_zero, add_comm]
    have h1 := hCskew (b j) (J (A (b j)))
    have h2 := hJ (C (b j)) (A (b j))
    have h3 := hAskew (J (C (b j))) (b j)
    rw [real_inner_comm (A (J (C (b j)))) (b j)]
    linarith
  have hcyc : LinearMap.trace ℝ V (A ∘ₗ J ∘ₗ C) = LinearMap.trace ℝ V (C ∘ₗ J ∘ₗ A) := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', hAJ]
  have hzero : ∑ j, ⟪J (A (b j)), C (b j)⟫ = 0 := by
    have h : LinearMap.trace ℝ V (C ∘ₗ J ∘ₗ A) = 0 := by linarith [hskew, hcyc]
    rw [LinearMap.trace_eq_sum_inner _ b] at h
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.comp_apply]
    linarith [hCskew (b j) (J (A (b j))), real_inner_comm (C (b j)) (J (A (b j)))]
  by_contra hcon
  push Not at hcon
  have hpos : ∀ j, 0 < -2 * ⟪J (A (b j)), C (b j)⟫ := fun j => by
    rw [← hform]
    refine hcon _ _ (fun h => ?_) (hsum _)
    have h' := hS (b j)
    rw [h, map_zero, zero_add] at h'
    exact b.orthonormal.ne_zero j h'.symm
  have hne : (Finset.univ : Finset (Fin (Module.finrank ℝ V))).Nonempty :=
    ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
  have h := Finset.sum_pos (fun j _ => hpos j) hne
  rw [← Finset.mul_sum, hzero] at h
  linarith

/-- **The index of one handle.**  The second order term of a handle plus a function of the first
order term is negative at some variation. -/
theorem exists_handleForm_add_neg [Nontrivial V] {B E : V ≃ₗᵢ[ℝ] V} (H : V → ℝ)
    (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) (hJi : Function.Injective J)
    (hB : ∀ x, J (B x) = B (J x)) (hE : ∀ x, J (E x) = E (J x)) :
    ∃ u v, handleForm J B E u v + H (handleVariation B E u v) < 0 := by
  have hpos : ∀ {x : V}, x ≠ 0 → ⟪J x, J x⟫ ≠ 0 := fun hx h =>
    hx (hJi ((inner_self_eq_zero.1 h).trans J.map_zero.symm))
  by_cases hBf : ∃ u, B u = u ∧ u ≠ 0
  · obtain ⟨u, hu, hu0⟩ := hBf
    obtain ⟨t, ht⟩ := exists_add_mul_neg
      (a := handleForm J B E 0 (J u) + H (handleVariation B E 0 (J u)))
      (mul_ne_zero two_ne_zero (hpos hu0))
    refine ⟨t • u, J u, ?_⟩
    rw [show handleVariation B E (t • u) (J u) = handleVariation B E 0 (J u) by
      simp [handleVariation, hu],
      handleForm_fixed_left hJ u (J u) t hu]
    linarith
  push Not at hBf
  -- a variation of first order term zero and second order term at most zero
  obtain ⟨a, b, hb, hab, hle⟩ : ∃ a b, b ≠ 0 ∧ handleVariation B E a b = 0 ∧
      handleForm J B E a b ≤ 0 := by
    by_cases hEf : ∃ v, E v = v ∧ v ≠ 0
    · obtain ⟨v, hv, hv0⟩ := hEf
      exact ⟨0, v, hv0, by simp [handleVariation, hv],
        by simp [handleForm, hv, inner_skew_self hJ]⟩
    · push Not at hEf
      exact exists_handleForm_nonpos hJ hB hE hBf hEf
  set x := B.symm (J (E b)) with hx
  set L := 2 * ⟪J (B x), E b⟫ with hL'
  have hL : L ≠ 0 := by
    rw [hL', hx, B.apply_symm_apply, hJ]
    refine mul_ne_zero two_ne_zero (neg_ne_zero.2 (hpos fun h => hb ?_))
    exact E.injective (h.trans E.map_zero.symm)
  set c := handleForm J B E x 0 + H (handleVariation B E x 0) with hc'
  set t := (-|c| - 1) / L with ht'
  refine ⟨x + t • a, t • b, ?_⟩
  rw [show handleVariation B E (x + t • a) (t • b) =
      handleVariation B E x 0 + t • handleVariation B E a b by
      simp [handleVariation, smul_sub]; abel, hab, smul_zero, add_zero,
    handleForm_line hJ hB x a b t hab, ← hL']
  have htL : t * L = -|c| - 1 := div_mul_cancel₀ _ hL
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hle, le_abs_self c, hc']

end Goldman.CompactErgodicity
