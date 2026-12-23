/-
Quasi-split quantum symmetric pairs of every type meet the hypotheses of the K-matrix theorems.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.NaturalModule
import Canon.Lemmas.QuantumGroup.KMatrix.OppositionInvolution
import Canon.Lemmas.QuantumInvariant.WeightFormRing

/-!
# Quasi-split quantum symmetric pairs

The theorems on universal K-matrices ask for an admissible pair with admissible parameters, for a
parameter `s` transcendental over `ℚ` and, for the braid group of type `B`, for an involution of the
diagram which is the opposition involution.  All this holds at once for `X = ∅` and the opposition
involution itself, in every finite type.

## Main statements

* `Checks.exists_quasiSplit_pair`: the pair and its parameters.
-/

open QuantumGroup

namespace Checks

/-- **Quasi-split pairs.**  For every Cartan datum of finite type the empty set with the opposition
involution is an admissible pair, with the admissible parameters `c = 1` and `t = 0`, and the
algebraic closure of `ℚ(X)` has a transcendental unit `s` with no power of `s ^ D` equal to one. -/
theorem exists_quasiSplit_pair {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) :
    ∃ (s : (AlgebraicClosure (RatFunc ℚ))ˣ) (τ : Equiv.Perm I),
      Transcendental ℚ (s : AlgebraicClosure (RatFunc ℚ)) ∧
        (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) ∧
        C.IsOppositionInvolution τ ∧ τ.trans τ = 1 ∧ (∀ i, C.d (τ i) = C.d i) ∧
        C.IsAdmissiblePair ∅ τ ∧
        C.IsAdmissibleParameters ∅ τ (fun _ => (1 : AlgebraicClosure (RatFunc ℚ))) 0 := by
  obtain ⟨s, hs⟩ := Sl2Braiding.exists_transcendentalUnit
  obtain ⟨τ, hτ, -⟩ := CartanDatum.existsUnique_isOppositionInvolution hC
  refine ⟨s, τ, hs, fun n hn h => ?_, hτ, Equiv.ext hτ.involutive, hτ.isFormAutomorphism.d_apply,
    ?_, ?_⟩
  · have h1 : s ^ (C.index.natAbs * n) = 1 := by
      rcases Int.natAbs_eq C.index with h2 | h2 <;> rw [h2] at h
      · rwa [zpow_natCast, ← pow_mul] at h
      · rwa [zpow_neg, zpow_natCast, inv_pow, inv_eq_one, ← pow_mul] at h
    refine hs (IsAlgebraic.of_pow (Nat.pos_of_ne_zero
      (mul_ne_zero (Int.natAbs_ne_zero.2 (C.index_ne_zero hC)) hn)) ?_)
    rw [← Units.val_pow_eq_pow_val, h1]
    exact isAlgebraic_one
  · refine ⟨hτ.isFormAutomorphism.toIsDiagramAutomorphism, hτ.involutive, fun _ => Iff.rfl,
      ⟨[], by simp, CartanDatum.isReducedWord_nil C, fun w hw _ => ?_⟩,
      fun _ _ j hj => absurd hj (Set.notMem_empty j), fun w hw i _ _ => ?_⟩
    · rw [List.eq_nil_iff_forall_not_mem.2 fun i hi => hw i hi]
    · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => hw.1 i hi
      simp [CartanDatum.corootSum]
  · exact ⟨fun _ => one_ne_zero, fun _ _ _ _ _ => rfl, fun _ h => absurd rfl h⟩

end Checks
