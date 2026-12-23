import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Filtration

/-!
# The map `W(k) → O_E`

A ring map from the Witt vectors of the residue field of a nonarchimedean local field to its
integers that lifts the identity of the residue field is unique.
-/

noncomputable section

open ValuativeRel WittVector

namespace FarguesFontaine

attribute [local instance] Fintype.ofFinite

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CharP 𝓀[E] p]

/-- A map `W(k) → O_E` lifting the identity of `k` is unique. -/
theorem witt_algebraMap_unique (f f' : WittVector p 𝓀[E] →+* 𝒪[E])
    (hf : ∀ w, IsLocalRing.residue 𝒪[E] (f w) = WittVector.constantCoeff w)
    (hf' : ∀ w, IsLocalRing.residue 𝒪[E] (f' w) = WittVector.constantCoeff w) : f = f' := by
  have : PerfectRing 𝓀[E] p := inferInstance
  set q := Fintype.card 𝓀[E] with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  have hT : ∀ c : 𝓀[E], f (WittVector.teichmuller p c) = f' (WittVector.teichmuller p c) := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · rw [WittVector.teichmuller_zero, map_zero, map_zero]
    have hu : IsUnit (f' (WittVector.teichmuller p c)) := by
      refine IsLocalRing.notMem_maximalIdeal.1 fun h => hc ?_
      rw [← IsLocalRing.residue_eq_zero_iff, hf'] at h
      exact (WittVector.teichmuller_coeff_zero p c).symm.trans h
    obtain ⟨u, hu⟩ := hu
    let x := f (WittVector.teichmuller p c) * ↑u⁻¹
    have hx : x ^ (q - 1) = 1 := by
      have h1 : ∀ h : WittVector p 𝓀[E] →+* 𝒪[E], h (WittVector.teichmuller p c) ^ (q - 1) = 1 :=
        fun h => by rw [← map_pow, ← map_pow, hq, FiniteField.pow_card_sub_one_eq_one c hc,
          map_one, map_one]
      rw [mul_pow, h1 f, one_mul, ← Units.val_pow_eq_pow_val, Units.val_eq_one, inv_pow,
        inv_eq_one, ← Units.val_eq_one, Units.val_pow_eq_pow_val, hu, h1 f']
    have hr : IsLocalRing.residue 𝒪[E] x = 1 := by
      have h1 : IsLocalRing.residue 𝒪[E] (f (WittVector.teichmuller p c)) =
          IsLocalRing.residue 𝒪[E] (↑u : 𝒪[E]) := by rw [hu, hf, hf']
      rw [map_mul, h1, ← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit (∑ i ∈ Finset.range (q - 1), x ^ i) := by
      refine IsLocalRing.notMem_maximalIdeal.1 fun h => ?_
      rw [← IsLocalRing.residue_eq_zero_iff, map_sum] at h
      simp only [map_pow, hr, one_pow, Finset.sum_const, Finset.card_range, nsmul_one] at h
      rw [Nat.cast_sub hq1.le, Nat.cast_one, hq, FiniteField.cast_card_eq_zero, zero_sub,
        neg_eq_zero] at h
      exact one_ne_zero h
    have hx1 : x = 1 := by
      have h := geom_sum_mul x (q - 1)
      rw [hx, sub_self] at h
      exact sub_eq_zero.1 ((hs.mul_right_eq_zero).1 h)
    have := congrArg (· * (↑u : 𝒪[E])) hx1
    simp only [x, mul_assoc, Units.inv_mul, mul_one, one_mul] at this
    exact this.trans hu
  have hdec : ∀ w : WittVector p 𝓀[E], ∃ w', w = WittVector.teichmuller p (w.coeff 0) +
      (p : WittVector p 𝓀[E]) * w' := by
    intro w
    rcases eq_or_ne (w - WittVector.teichmuller p (w.coeff 0)) 0 with h | h
    · exact ⟨0, by rw [mul_zero, add_zero, ← sub_eq_zero]; exact h⟩
    obtain ⟨m, b, hb, hm⟩ := WittVector.exists_eq_pow_p_mul _ h
    rcases m with - | m
    · refine absurd ?_ hb
      rw [pow_zero, one_mul] at hm
      rw [← hm, ← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
    · exact ⟨(p : WittVector p 𝓀[E]) ^ m * b, by
        rw [← mul_assoc, ← pow_succ', ← hm, add_sub_cancel]⟩
  have hn : ∀ (n : ℕ) w, f w - f' w ∈ IsLocalRing.maximalIdeal 𝒪[E] ^ n := by
    intro n
    induction n with
    | zero => intro w; rw [pow_zero, Ideal.one_eq_top]; trivial
    | succ n ih =>
      intro w
      obtain ⟨w', hw⟩ := hdec w
      have hp : (p : 𝒪[E]) ∈ IsLocalRing.maximalIdeal 𝒪[E] := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
      rw [hw, map_add, map_add, hT, add_sub_add_left_eq_sub, map_mul, map_mul, map_natCast,
        map_natCast, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul hp (ih w')
  refine RingHom.ext fun w => sub_eq_zero.1 ?_
  have h := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal 𝒪[E])
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  exact (Submodule.mem_bot _).1 (h ▸ Submodule.mem_iInf _ |>.2 fun n => hn n w)

end FarguesFontaine

end
