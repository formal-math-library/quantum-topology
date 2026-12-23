/-
The exponent of a component in the product of the conjugators along its strands is its writhe.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.StrandConjugator
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The exponent of the conjugators along a component

Count a generator `x_k` with `1` when the strand that ends in the slot `k` has a given label and
with `0` otherwise.  Then the conjugators of the strands with this label count, in all, the
signed number of the crossings between two strands of the label.  For a component of the closure
this is the diagonal entry of the linking matrix.

## Main results

* `Braid.sum_lift_strandConjugator`: the count, for every labelling.
* `Braid.lift_prod_strandConjugator_cycle`: the product along the cycle of a strand.
-/

namespace Braid

open ReshetikhinTuraev

variable {n : ℕ} {ι : Type*} [DecidableEq ι]

/-- **The exponent of a label in the conjugators of its strands.** -/
theorem sum_lift_strandConjugator (c : ι) (w : List (Fin (n - 1) × Bool)) (lab : Fin n → ι) :
    ∑ k, (if lab k = c then
      (FreeGroup.lift (fun j : Fin n =>
          Multiplicative.ofAdd (if lab ((strandPerm w).symm j) = c then (1 : ℤ) else 0))
        (strandConjugator w k)).toAdd else 0) =
      weightedExponent (fun x y => if x = c ∧ y = c then 1 else 0) w lab := by
  induction w generalizing lab with
  | nil => simp [weightedExponent_nil]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    set s := BraidGroup.adjSwap n i with hs
    let p : Fin n := ⟨i.val, by omega⟩
    let q : Fin n := ⟨i.val + 1, by omega⟩
    have hσ : ∀ j, (strandPerm ((i, b) :: w)).symm j = s ((strandPerm w).symm j) := fun j => by
      rw [Equiv.symm_apply_eq, strandPerm_cons, Equiv.Perm.mul_apply]
      rw [← hs, show s (s ((strandPerm w).symm j)) = (strandPerm w).symm j from
        Equiv.swap_apply_self _ _ _, Equiv.apply_symm_apply]
    simp only [hσ, strandConjugator_cons, map_mul, lift_artinWordEquiv_of_comm, toAdd_mul, ite_add_zero,
      Finset.sum_add_distrib, weightedExponent_cons, ← hs]
    congr 1
    · simp only [Function.comp_def, Equiv.symm_apply_apply]
      cases b
      · rw [Finset.sum_eq_single q]
        · simp only [letterConjugator, q, map_inv, FreeGroup.lift_apply_of, toAdd_inv, toAdd_ofAdd,
            if_true, Bool.false_eq_true, if_false, hs, adjSwap_mk_right]
          split_ifs <;> simp_all
        · intro k _ hk
          have : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
          simp [letterConjugator, this]
        · simp
      · rw [Finset.sum_eq_single p]
        · simp only [letterConjugator, p, FreeGroup.lift_apply_of, toAdd_ofAdd, if_true, hs,
            adjSwap_mk_left]
          split_ifs <;> simp_all
        · intro k _ hk
          have : k.val ≠ i.val := fun h => hk (Fin.ext h)
          simp [letterConjugator, this]
        · simp
    · rw [← ih (lab ∘ s), ← Equiv.sum_comp s]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show s (s k) = k from Equiv.swap_apply_self _ _ _]
      rfl

/-- **The exponent of a component along its own cycle.**  In the product of the conjugators along
the cycle of the slot `k`, the generators of the cycle count the diagonal entry of the linking
matrix. -/
theorem lift_prod_strandConjugator_cycle (w : List (Fin (n - 1) × Bool)) {m : ℕ}
    {f : Fin m → Fin n} (hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k)
    {lab : Fin n → Fin m} (hlab : ∀ k c, lab k = c ↔ (strandPerm w).SameCycle (f c) k) {c : Fin m}
    {k : Fin n} (hk : (strandPerm w).SameCycle (f c) k) :
    (FreeGroup.lift (fun j : Fin n => Multiplicative.ofAdd (if lab j = c then (1 : ℤ) else 0))
      ((List.range (Function.minimalPeriod (strandPerm w) k)).map fun i =>
        strandConjugator w ((strandPerm w)^[i] k)).prod).toAdd =
      linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) := by
  set σ := strandPerm w with hσ
  have hinv : ∀ j, lab (σ j) = lab j := fun j =>
    (hlab _ _).2 (Equiv.Perm.sameCycle_apply_right.2 ((hlab j _).1 rfl))
  have hlf : ∀ c, lab (f c) = c := fun c => (hlab _ _).2 (Equiv.Perm.SameCycle.refl _ _)
  rw [linkingMatrix_self_eq_weightedExponent hf hinv hlf c, ← sum_lift_strandConjugator,
    ← Finset.sum_filter]
  have hsymm : ∀ j, lab (σ.symm j) = lab j := fun j => by
    rw [← hinv (σ.symm j), Equiv.apply_symm_apply]
  simp only [← hσ, hsymm]
  rw [map_list_prod, List.map_map]
  set g : Fin n → Multiplicative ℤ := fun k =>
    FreeGroup.lift (fun j : Fin n => Multiplicative.ofAdd (if lab j = c then (1 : ℤ) else 0))
      (strandConjugator w k) with hg
  set N := Function.minimalPeriod σ k with hN
  have himg : Finset.univ.filter (fun j => lab j = c) =
      (Finset.range N).image fun i => σ^[i] k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [hlab]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := (hk.symm.trans h).exists_nat_pow_eq
      refine ⟨i % N, Nat.mod_lt _ (ClosedBraid.minimalPeriod_pos σ k), ?_⟩
      rw [hN, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hi]
    · rintro ⟨i, -, rfl⟩
      rw [← Equiv.Perm.coe_pow]
      exact Equiv.Perm.sameCycle_pow_right.2 hk
  rw [himg, Finset.sum_image fun a ha b hb h =>
    Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) h]
  change ((List.range N).map fun i => g (σ^[i] k)).prod.toAdd =
    ∑ i ∈ Finset.range N, (g (σ^[i] k)).toAdd
  rw [← toAdd_prod, Finset.prod, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.prod_coe]

end Braid
