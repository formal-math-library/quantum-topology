import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Quotient
import Canon.Lemmas.Virasoro.FockForm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Vacuum representations of every central charge

On the Fock space of a free boson with a background charge `β` the Virasoro operators have the
central charge `1 - 12 β ^ 2`. So for every central charge there is an irreducible vacuum
representation.
-/

open MvPolynomial Virasoro.Oscillator

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum

theorem a_natCast_a_neg_natCast (i j : ℕ) (p : Fock) :
    a 0 ((i : ℤ) + 1) (a 0 (-((j : ℤ) + 1)) p) =
      a 0 (-((j : ℤ) + 1)) (a 0 ((i : ℤ) + 1) p) + (if i = j then (i : ℂ) + 1 else 0) • p := by
  rw [a_neg_natCast_add_one, a_natCast_add_one, a_neg_natCast_add_one, a_natCast_add_one,
    Derivation.map_smul, Derivation.leibniz, pderiv_X]
  rcases eq_or_ne i j with rfl | h
  · rw [Pi.single_eq_same, if_pos rfl, smul_add, smul_eq_mul, smul_eq_mul, mul_one]
  · rw [Pi.single_eq_of_ne h.symm, if_neg h, smul_zero, add_zero, zero_smul, add_zero, smul_eq_mul]

/-- The commutators of the oscillators. -/
theorem a_a_apply (m n : ℤ) (p : Fock) :
    a 0 m (a 0 n p) = a 0 n (a 0 m p) + (if m + n = 0 then (m : ℂ) else 0) • p := by
  rcases eq_zero_or_natCast_add_one m with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [a_zero_apply, a_zero_apply, zero_smul, zero_smul, map_zero, Int.cast_zero, ite_self,
      zero_smul, add_zero]
  all_goals rcases eq_zero_or_natCast_add_one n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [a_zero_apply, a_zero_apply, zero_smul, zero_smul, map_zero, if_neg (by omega), zero_smul,
      add_zero]
  · have h := LinearMap.congr_fun (d_mul_d_comm ((i : ℤ) + 1) ((j : ℤ) + 1)) p
    rw [d_natCast_add_one, d_natCast_add_one] at h
    rw [if_neg (by omega), zero_smul, add_zero, a_natCast_add_one, a_natCast_add_one,
      a_natCast_add_one, a_natCast_add_one]
    exact h
  · rw [a_natCast_a_neg_natCast]
    congr 2
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos rfl, if_pos (by omega)]
      push_cast
      rfl
    · rw [if_neg h, if_neg (by omega)]
  · rw [a_zero_apply, a_zero_apply, zero_smul, zero_smul, map_zero, if_neg (by omega), zero_smul,
      add_zero]
  · rw [a_natCast_a_neg_natCast, add_assoc, ← add_smul]
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos rfl, if_pos (by omega)]
      push_cast
      rw [add_neg_cancel, zero_smul, add_zero]
    · rw [if_neg h.symm, if_neg (by omega), add_zero, zero_smul, add_zero]
  · rw [if_neg (by omega), zero_smul, add_zero, a_neg_natCast_add_one, a_neg_natCast_add_one,
      a_neg_natCast_add_one, a_neg_natCast_add_one, mul_smul_comm, mul_smul_comm, smul_comm,
      mul_left_comm]

/-- The Virasoro operators of a free boson with background charge `β`. -/
def chargedMode (β : ℂ) (n : ℤ) : Module.End ℂ Fock := L 0 n + (β * (n + 1)) • a 0 n

theorem chargedMode_commutator (β : ℂ) (m n : ℤ) (p : Fock) :
    chargedMode β m (chargedMode β n p) = chargedMode β n (chargedMode β m p) +
      ((m - n : ℤ) : ℂ) • chargedMode β (m + n) p +
      (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) * ((1 - 12 * β ^ 2) / 12) else 0) • p := by
  have h := LinearMap.congr_fun (lie_L 0 m n) p
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Module.End.one_apply, sub_eq_iff_eq_add'] at h
  simp only [chargedMode, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [h, L_a_apply, L_a_apply 0 n m, a_a_apply m n, add_comm n m]
  by_cases hmn : m + n = 0
  · obtain rfl : n = -m := by omega
    simp only [add_neg_cancel, if_true]
    push_cast
    module
  · simp only [if_neg hmn]
    push_cast
    module

theorem chargedMode_one (β : ℂ) {n : ℤ} (hn : -1 ≤ n) : chargedMode β n 1 = 0 := by
  rw [chargedMode, LinearMap.add_apply, LinearMap.smul_apply]
  rcases eq_zero_or_natCast_add_one n with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [L_zero_apply_one, a_zero_apply, zero_smul, smul_zero, add_zero, zero_pow two_ne_zero,
      zero_div, zero_smul]
  · rw [L_apply_one_of_pos 0 (by omega), a_natCast_add_one, pderiv_one, smul_zero, add_zero]
  · obtain rfl : i = 0 := by omega
    rw [Nat.cast_zero, zero_add, L_neg_one_apply_one, zero_smul, Int.cast_neg, Int.cast_one,
      neg_add_cancel, mul_zero, zero_smul, add_zero]

/-- For every central charge there is an irreducible vacuum representation. -/
theorem exists_isVacuum (c : ℂ) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (L : ℤ → Module.End ℂ V) (Ω : V) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ),
      IsVacuum L c Ω ∧ IsContravariant L Ω B ∧ ∀ v, B v = 0 → v = 0 := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((1 - c) / 12) two_pos
  have hc : 1 - 12 * β ^ 2 = c := by
    rw [hβ]
    ring
  let S : Submodule ℂ Fock := Submodule.span ℂ (Set.range (word (chargedMode β) 1))
  have hS (n : ℤ) : ∀ v ∈ S, chargedMode β n v ∈ S := by
    have h : S ≤ S.comap (chargedMode β n) := Submodule.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      exact Submodule.subset_span ⟨n :: l, rfl⟩)
    exact h
  have H : IsVacuum (fun n => (chargedMode β n).restrict (hS n)) c
      ⟨1, Submodule.subset_span ⟨[], rfl⟩⟩ :=
    { commutator := fun m n v => Subtype.ext (by
        have h := chargedMode_commutator β m n v
        rwa [hc] at h)
      apply_vacuum := fun n hn => Subtype.ext (chargedMode_one β hn)
      ne_zero := fun h => one_ne_zero (congrArg Subtype.val h)
      eq_top := fun W hW h => by
        have hle : S ≤ W.map S.subtype := Submodule.span_le.2 (by
          rintro _ ⟨l, rfl⟩
          induction l with
          | nil => exact ⟨_, hW, rfl⟩
          | cons n l ih =>
            obtain ⟨v, hv, hv'⟩ := ih
            exact ⟨_, h n v hv, congrArg (chargedMode β n) hv'⟩)
        refine (Submodule.eq_top_iff').2 fun v => ?_
        obtain ⟨w, hw, hwv⟩ := hle v.2
        rwa [← Subtype.ext hwv] }
  obtain ⟨B, hB⟩ := H.exists_isContravariant
  obtain ⟨B', hB', h⟩ := hB.exists_quotient
  refine ⟨_, _, _, _, _, B', H.quotient hB.ker_le_comap fun hΩ => ?_, hB', h⟩
  have h0 := hB.apply_vacuum
  rw [LinearMap.mem_ker.1 hΩ, LinearMap.zero_apply] at h0
  exact zero_ne_one h0

end ComplementaryLemmas.VirasoroVacuum
