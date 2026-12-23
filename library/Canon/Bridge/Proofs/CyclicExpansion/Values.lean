import Canon.CyclicExpansion.LinkPolynomial
import Canon.Lemmas.CyclicExpansion.Evaluation
import Canon.Other.Proofs.QuantumInvariant.CyclicExpansion

/-!
# Cyclic expansions in cyclotomic fields and their values at roots of unity

A cyclic expansion of a sequence `x p` in the fields `ℚ[A]/(φ_{2p}(A))`, measured by the sum of
the absolute values of the coefficients, gives a cyclic expansion of the values of the sequence
at the complex primitive `2p`-th roots of unity, with the error measured coefficient by
coefficient.

## Main results

* `CyclicExpansion.isCyclicExpansion_of_hasCyclicExpansionWith`: the values of a sequence with a
  cyclic expansion have a cyclic expansion with the same polynomial.
-/

namespace CyclicExpansion

open Polynomial

/-- The values at the complex primitive `2p`-th roots of unity of a sequence
`x p ∈ ℚ[A]/(φ_{2p}(A))` with a cyclic expansion with polynomial `P` have a cyclic expansion
with polynomial `P`. -/
theorem isCyclicExpansion_of_hasCyclicExpansionWith
    {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} {P : LaurentPolynomial ℤ}
    (h : HasCyclicExpansionWith x P)
    {t : ℕ → ℂˣ → ℂ}
    (ht : ∀ p, p ≠ 0 → ∀ a : ℂˣ, IsPrimitiveRoot a (2 * p) →
      ∀ ψ : AdjoinRoot (cyclotomic (2 * p) ℚ) →+* ℂ, ψ (AdjoinRoot.root _) = a →
        t p a = ψ (x p)) :
    Canon.IsCyclicExpansion t P := by
  obtain ⟨β, f, C, p₀, hf, hbd⟩ := h
  refine ⟨β, f, fun α => ?_, C + 1, max p₀ 1, fun p hp hev => ?_⟩
  · obtain ⟨hc, hs, S, hS⟩ := hf α
    exact ⟨hc, hs, S, fun a b hd => hS a b fun s hs' hsI =>
      Set.disjoint_left.mp hd hsI (Finset.mem_coe.mpr hs')⟩
  have hp0 : p ≠ 0 := by
    have := le_of_max_le_right hp
    omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  set E := toReal p (x p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P
    - cyclicSum p β f with hE
  have hlt : coeffNorm p E < C / p + 1 / p :=
    (hbd p (le_of_max_le_left hp) hev).trans_lt (lt_add_of_pos_right _ (by positivity))
  rw [coeffNorm] at hlt
  obtain ⟨-, ⟨c, hc, rfl⟩, hsum⟩ :=
    exists_lt_of_csInf_lt (Set.Nonempty.image _ (exists_repr p hp0 E)) hlt
  refine ⟨c, fun n => ?_, fun a ha => ?_⟩
  · rw [add_div]
    exact (Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ n)).trans hsum.le
  obtain ⟨φ, hφ⟩ := exists_algHom_root_eq p hp0 (ha.map_of_injective Units.coeHom_injective)
  change φ (AdjoinRoot.root _) = (a : ℂ) at hφ
  have hψ : ((φ : _ →+* ℂ).comp (toReal p)) (AdjoinRoot.root _) = (a : ℂ) := by
    rw [RingHom.comp_apply, toReal, AdjoinRoot.map_root]
    exact hφ
  rw [ht p hp0 a ha _ hψ, RingHom.comp_apply]
  change φ (toReal p (x p)) = _
  have hEφ : φ E = ∑ n : Fin (p + 1), (c n : ℂ) * (a : ℂ) ^ (n : ℕ) := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, map_pow, hφ, Complex.real_smul]
  have hP : φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P) =
      Canon.bracketEval a P := by
    rw [algHom_laurent_eval₂]
    simp only [rootUnit, Units.val_mkOfMulEqOne, hφ, Canon.bracketEval, laurent_eval₂_eq_sum,
      Finsupp.sum]
    exact Finset.sum_congr rfl fun e _ => by rw [Units.val_zpow_eq_zpow_val]
  have hS : φ (cyclicSum p β f) = Canon.cyclicTerm β f p a := by
    rw [cyclicSum, algHom_smul_sum_finsum_zpow p hp0 φ (rootUnit p) rfl (2 * (β : ℤ))
      (fun α : Fin (2 * β) => ((α : ℕ) : ℤ)) f fun α => ⟨(hf α).1, (hf α).2.1⟩, hφ,
      Canon.cyclicTerm, Complex.real_smul]
    refine congrArg₂ (· * ·) (by push_cast; simp) (Finset.sum_congr rfl fun α _ => ?_)
    refine finsum_congr fun n => ?_
    rw [Complex.real_smul, Units.val_zpow_eq_zpow_val, mul_comm]
  rw [← hEφ, ← hP, ← hS, ← map_add, ← map_add, hE]
  congr 1
  abel

end CyclicExpansion
