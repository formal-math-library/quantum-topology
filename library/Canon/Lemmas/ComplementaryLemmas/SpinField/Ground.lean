import Canon.Lemmas.ComplementaryLemmas.SpinField.Energy

/-!
# The state of the stress tensor under the inner modes

The operator that belongs to `L_{-2}` acts on `exp (z L_{-1}) Ω` as the combination of two inner
modes that creates the state of the stress tensor from the vacuum.
-/

open Finset HahnSeries

noncomputable section

namespace ComplementaryLemmas.SpinField

open Majorana

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ψ L : ℤ → Module.End ℂ V} {Ω : V}
  (H : IsFock 0 ψ Ω) (hL : IsVirasoro 0 ψ L)

/-- The translated ground state as a smooth series. -/
def ground : Inner ψ :=
  ⟨translate L Ω, 1, fun _ hj => twisted_translate H hL (by omega)⟩

/-- The underlying series of `ground`. -/
theorem coe_ground : (ground H hL : HahnSeries ℤ V) = translate L Ω := rfl

/-- The inner modes with positive number kill the translated ground state. -/
theorem inner_ground {k : ℤ} (hk : 0 < k) :
    inner (anticomm_of_isFock H) k (ground H hL) = 0 := by
  refine Subtype.ext ?_
  rw [coe_inner, comb_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
  rcases lt_or_ge j k with h | h
  · rw [coeff_single_mul, coeff_oneSub_of_neg _ (by omega), mul_zero, zero_smul]
  · rw [coe_ground, twisted_translate H hL (by omega), smul_zero]

/-- The first creation mode on the translated ground state. -/
theorem inner_zero_ground :
    (inner (anticomm_of_isFock H) 0 (ground H hL) : HahnSeries ℤ V) =
      twisted ψ 0 (translate L Ω) := by
  rw [coe_inner, comb_apply, finsum_eq_single _ 0]
  · have h0 : (oneSub ℂ (-1 / 2)).coeff 0 = 1 := by
      simpa using coeff_oneSub_natCast (F := ℂ) (-1 / 2) 0
    rw [coeff_single_mul, sub_zero, h0, mul_one, one_smul, coe_ground]
  · intro j hj
    rcases lt_or_ge j 0 with h | h
    · rw [coeff_single_mul, coeff_oneSub_of_neg _ (by omega), mul_zero, zero_smul]
    · rw [coe_ground, twisted_translate H hL (by omega), smul_zero]

/-- The state of the stress tensor. -/
theorem vir_neg_two_translate :
    vir L (16⁻¹ : ℂ) (-2) (translate L Ω) = -((2⁻¹ : ℂ) •
      (inner (anticomm_of_isFock H) (-1) (inner (anticomm_of_isFock H) 0 (ground H hL)) :
        HahnSeries ℤ V)) := by
  set u := translate L Ω with hu
  have hψ := twisted_mul_add_swap (anticomm_of_isFock H)
  have h1 : ∀ j : ℤ, 0 < j → twisted ψ j (twisted ψ 0 u) = if j = 1 then -u else 0 := by
    intro j hj
    have := apply_apply_add hψ j 0 u
    rw [hu, twisted_translate H hL hj, ← hu, map_zero, add_zero, add_zero, if_neg hj.ne',
      zero_sub] at this
    rw [this]
    split_ifs <;> simp
  have h2 : twisted ψ 0 (twisted ψ 0 u) = (2⁻¹ : ℂ) • u := by
    have := apply_apply_add hψ 0 0 u
    rw [add_zero, if_pos rfl, if_neg (by norm_num), sub_zero, one_smul, ← two_smul ℂ] at this
    exact (eq_inv_smul_iff₀ two_ne_zero).2 this
  have d0 : (oneSub ℂ (-1 / 2)).coeff 0 = 1 := by
    simpa using coeff_oneSub_natCast (F := ℂ) (-1 / 2) 0
  have d1 : (oneSub ℂ (-1 / 2)).coeff 1 = 1 / 2 := by
    have := coeff_oneSub (F := ℂ) (-1 / 2) 1
    rw [sub_self, d0] at this
    push_cast at this
    linear_combination this
  have d2 : (oneSub ℂ (-1 / 2)).coeff 2 = 3 / 8 := by
    have := coeff_oneSub (F := ℂ) (-1 / 2) 2
    rw [show (2 : ℤ) - 1 = 1 by norm_num, d1] at this
    push_cast at this
    linear_combination this / 2
  have h3 : (inner (anticomm_of_isFock H) (-1) (inner (anticomm_of_isFock H) 0 (ground H hL)) :
      HahnSeries ℤ V) = twisted ψ (-1) (twisted ψ 0 u) - (8⁻¹ : ℂ) • u := by
    rw [coe_inner, comb_apply, inner_zero_ground,
      finsum_eq_sum_of_support_subset (s := {-1, 0, 1})]
    · simp only [coeff_single_mul, one_mul, sub_neg_eq_add]
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, ← hu, h2, h1 1 one_pos,
        if_pos rfl, show (-1 : ℤ) + 1 = 0 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
        show (1 : ℤ) + 1 = 2 by norm_num, d0, d1, d2]
      module
    · intro j hj
      by_contra h
      rw [mem_coe, mem_insert, mem_insert, mem_singleton] at h
      refine hj ?_
      simp only
      rcases lt_or_ge j (-1) with h' | h'
      · rw [coeff_single_mul, coeff_oneSub_of_neg _ (by omega), mul_zero, zero_smul]
      · rw [h1 j (by omega), if_neg (by omega), smul_zero]
  have h4 : ∀ i < 0, u.coeff i = 0 := fun i hi => coeff_translate_of_neg hi
  have h5 : ∀ i < 0, (twisted ψ 0 u).coeff i = 0 := fun i hi => by
    rw [coeff_twisted_of_le h4 (by omega), if_neg (by omega)]
  rw [h3]
  ext k
  rw [coeff_vir, coeff_neg, coeff_smul, coeff_sub, coeff_smul]
  rcases lt_or_ge 0 k with hk | hk
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨(k - 1).toNat, by omega⟩
    have h6 := virasoro_sub_coeff_translate H hL one_pos d
    have h7 : pairSum ψ u 1 = (2⁻¹ : ℂ) • twisted ψ (-1) (twisted ψ 0 u) := by
      simp [pairSum, Nat.antidiagonal_succ]
    rw [Nat.cast_one, ← hu, h7, coeff_smul, hu, apply_coeff_translate, ← hu,
      show (-1 : ℤ) - 1 = -2 by norm_num] at h6
    rw [show (d : ℤ) + 1 + -2 = d - 1 by ring]
    push_cast at h6 ⊢
    linear_combination (norm := module) (-1 : ℂ) • h6
  · rw [h4 (k + -2) (by omega), map_zero, coeff_twisted_of_le (l := 0) h5 (by omega),
      if_neg (by omega)]
    rcases eq_or_lt_of_le hk with rfl | hk
    · push_cast
      module
    · rw [h4 k hk]
      module

end ComplementaryLemmas.SpinField
