/-
The longest element of type A reverses the order of the nodes.
-/
import Canon.Bridge.Proofs.QuantumLie.Value
import Canon.Lemmas.RootSystem.LongestWordWeights
import Canon.Lemmas.RootSystem.TypeAHighest
import Canon.Lemmas.RootSystem.TypeAPermutation
import Mathlib.Order.Fin.Basic

/-!
# The opposition of type `A_n`

A longest word of type `A_n` acts on the coordinates of `ℤ^{n+1}` by a permutation that makes
every positive root negative, so by the reversal; on the weights it is `x ↦ -(x ∘ rev)`.

## Main results

* `QuantumGroup.CartanDatum.IsLongestWord.typeA_wordProd_single`
* `QuantumGroup.CartanDatum.IsLongestWord.typeA_weightWord`
-/

namespace QuantumGroup
namespace CartanDatum

open Finsupp

variable {n : ℕ} {w : List (Fin n)}

/-- A longest word of type `A_n` sends the simple root of a node to the opposite of that of the
reversed node. -/
theorem IsLongestWord.typeA_wordProd_single (hw : (typeA n).IsLongestWord w) (i : Fin n) :
    (typeA n).wordProd w (single i 1) = -single i.rev 1 := by
  choose σ hσ using IsLongestWord.exists_wordProd_single_eq (typeA n) hw
  let φ : (Fin n →₀ ℤ) →+ (Fin (n + 1) → ℤ) :=
    (Finsupp.linearCombination ℤ fun i : Fin n =>
      (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (n + 1) → ℤ)).toAddMonoidHom
  have hφ : ∀ i, φ (single i 1) = Pi.single i.castSucc 1 - Pi.single i.succ 1 := fun i => by
    simp [φ]
  set π := (w.map fun i : Fin n => Equiv.swap i.castSucc i.succ).prod
  have hπ : ∀ j, π j.castSucc = (σ j).succ ∧ π j.succ = (σ j).castSucc := fun j => by
    have h : φ ((typeA n).wordProd w (single j 1)) = φ (single j 1) ∘ ⇑π⁻¹ :=
      typeA_wordProd_eq_perm n φ hφ w (single j 1)
    rw [hσ, map_neg, hφ, hφ] at h
    have hs : ∀ k : Fin n, k.castSucc ≠ k.succ := fun k => Fin.castSucc_lt_succ.ne
    constructor
    · have h1 := congrFun h (π j.castSucc)
      simp only [Pi.neg_apply, Pi.sub_apply, Function.comp_apply, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, Pi.single_apply, if_neg (hs j), if_true, sub_zero, neg_sub] at h1
      by_contra hne
      rw [if_neg hne] at h1
      split_ifs at h1 <;> omega
    · have h1 := congrFun h (π j.succ)
      simp only [Pi.neg_apply, Pi.sub_apply, Function.comp_apply, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, Pi.single_apply, if_neg (hs j).symm, if_true, zero_sub,
        neg_sub] at h1
      by_contra hne
      rw [if_neg hne] at h1
      split_ifs at h1 <;> omega
  have hanti : StrictMono fun k => Fin.rev (π k) := Fin.strictMono_iff_lt_succ.2 fun j => by
    rw [Fin.rev_lt_rev, (hπ j).1, (hπ j).2]
    exact Fin.castSucc_lt_succ
  have hrev : ∀ k, π k = Fin.rev k := fun k => by
    have h := congrFun (StrictMono.eq_id hanti) k
    rwa [id, Fin.rev_eq_iff] at h
  rw [hσ, show σ i = i.rev from Fin.succ_injective _ <| by
    rw [← (hπ i).1, hrev, Fin.rev_castSucc]]

/-- **A longest word of type `A_n` acts on the weights by `x ↦ -(x ∘ rev)`.** -/
theorem IsLongestWord.typeA_weightWord (hw : (typeA n).IsLongestWord w) (x : Fin n → ℤ) :
    (typeA n).weightWord w x = -(x ∘ Fin.rev) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply (typeA n) hw
  funext i
  rw [hσ, Pi.neg_apply, Function.comp_apply]
  suffices h : σ i = i.rev by rw [h]
  have h := hσ ((typeA n).toWeight (single i.rev 1)) i
  rw [← toWeight_wordProd, hw.typeA_wordProd_single, Fin.rev_rev, Finsupp.coe_neg, toWeight_neg,
    Pi.neg_apply, neg_inj, Finsupp.single_eq_pi_single, Finsupp.single_eq_pi_single,
    toWeight_single, toWeight_single, simpleRoot, simpleRoot, cartan_diag, typeA_cartan_apply] at h
  by_contra hne
  rw [if_neg hne] at h
  split_ifs at h
  omega

end CartanDatum
end QuantumGroup
