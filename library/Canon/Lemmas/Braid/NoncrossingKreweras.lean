/-
An order reversing bijection of the noncrossing partitions.
-/
import Canon.Lemmas.Braid.DualSelfDuality
import Canon.Lemmas.Braid.DualSimplesPartition
import Canon.Lemmas.Combinatorics.NoncrossingRank

/-!
# Self-duality of the noncrossing partitions

The complement of the dual simple elements, carried over to the noncrossing partitions, is an
order reversing bijection that turns the rank upside down, as the complement of Kreweras does.

## Main results

* `Braid.DualSimples.exists_dual_noncrossingPartition`: such a bijection.
-/

namespace Braid.DualSimples

open BraidGroup NoncrossingPartition

variable {n : ℕ}

/-- **Self-duality of the noncrossing partitions.** -/
theorem exists_dual_noncrossingPartition (hn : 0 < n) :
    ∃ k : NoncrossingPartition n ≃ NoncrossingPartition n,
      (∀ p q, k p ≤ k q ↔ q ≤ p) ∧ ∀ p, (k p).rank + p.rank = n - 1 := by
  obtain ⟨e, he, hcard⟩ := exists_equiv_noncrossingPartition hn
  let c : Garside.simples (bandGenerators n) (dualGarside n) →
      Garside.simples (bandGenerators n) (dualGarside n) :=
    fun s => ⟨(s : BraidGroup n)⁻¹ * dualGarside n, complement_mem_simples s.2⟩
  have hc : Function.Bijective c := by
    have hinj : Function.Injective c := fun s t h => Subtype.ext (by
      simpa [c] using congrArg Subtype.val h)
    have : Finite (Garside.simples (bandGenerators n) (dualGarside n)) := by
      have : Finite (NoncrossingPartition n) :=
        Finite.of_injective (fun p : NoncrossingPartition n => fun x y => p.1 x y) fun p q h =>
          Subtype.ext (Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y))
      exact Finite.of_equiv _ e.symm
    exact ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  refine ⟨e.symm.trans ((Equiv.ofBijective c hc).trans e), fun p q => ?_, fun p => ?_⟩
  · simp only [Equiv.trans_apply, Equiv.ofBijective_apply]
    rw [he]
    refine (complement_le_iff (e.symm q).2 (e.symm p).2).trans ?_
    rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · simp only [Equiv.trans_apply, Equiv.ofBijective_apply]
    have h₁ := hcard (e.symm p)
    have h₂ := hcard (c (e.symm p))
    rw [Equiv.apply_symm_apply] at h₁
    have hd : dualRank (dualGarside n) = ((n - 1 : ℕ) : ℤ) :=
      toAdd_exponentSum_dualGarside n
    simp only [c, dualRank_inv_mul, hd] at h₂
    have := p.rank_add_card
    have := (e (c (e.symm p))).rank_add_card
    simp only [c] at this ⊢
    omega

end Braid.DualSimples
