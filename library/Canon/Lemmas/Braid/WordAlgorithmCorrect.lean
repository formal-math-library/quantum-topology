import Canon.Lemmas.Braid.WordAlgorithmTables
import Canon.Lemmas.Braid.PositiveLattice
import Canon.Lemmas.Braid.Garside

/-!
# Thurston's algorithm decides the word problem of the braid groups

The algorithm of `Canon.Lemmas.Braid.WordAlgorithm` reads a word in the Artin generators of the
braid group on `n` strands and their inverses from the right and keeps a number `k` and a list
of tables of permutations. This file proves that the algorithm is correct: after a word `W`
has been read, `W` represents `Δ ^ (-k)` times the product of the lifts of the permutations,
and these lifts form a padded list, in which every entry is the greatest common left divisor of
the Garside element `Δ` and the product of the entries from it onwards. Hence `W` is trivial
exactly when the first `k` permutations are the order reversing permutation and the others are
the identity, which is what the algorithm tests.

## Main definitions

* `Braid.WordAlgorithm.permLetterStep`, `Braid.WordAlgorithm.permState`: the effect of a letter
  and the state after a word, on lists of permutations instead of tables.

## Main results

* `Braid.WordAlgorithm.permState_spec`: the state of the algorithm is the state of
  permutations, with every permutation replaced by its table.
* `Braid.WordAlgorithm.mk_eq_permState`: the invariant of the algorithm.
* `Braid.WordAlgorithm.accepts_iff`: the algorithm accepts a word exactly when the word
  represents the trivial braid.
-/

namespace Braid.WordAlgorithm

open Garside.Perm

variable {m : ℕ}

/-! ### The state of permutations -/

/-- The effect of a letter on a state of permutations: the index of the letter is mirrored when
the exponent is odd, and the adjacent transposition, or for an inverse letter its product with
the order reversing permutation, which adds one to the exponent, is pushed through the
factors. -/
noncomputable def permLetterStep (x : Fin m × Bool)
    (st : ℕ × List (Equiv.Perm (Fin (m + 1)))) : ℕ × List (Equiv.Perm (Fin (m + 1))) :=
  if x.2 then
    (st.1, cascadePerm permStep (adjSwap (if st.1 % 2 = 0 then x.1 else x.1.rev)) st.2)
  else
    (st.1 + 1,
      cascadePerm permStep (Fin.revPerm * adjSwap (if st.1 % 2 = 0 then x.1 else x.1.rev)) st.2)

/-- The state of permutations after the word `W` has been read from the right. -/
noncomputable def permState (W : List (Fin m × Bool)) : ℕ × List (Equiv.Perm (Fin (m + 1))) :=
  W.foldr permLetterStep (0, [])

/-- The state of the algorithm after a word is the state of permutations, with every
permutation replaced by its table. -/
theorem permState_spec (W : List (Fin m × Bool)) :
    run (m + 1) (W.map fun x => cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1))) =
      ((permState W).1, (permState W).2.map permTable) := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    have h1 : run (m + 1) ((x :: W).map fun x =>
        cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1))) =
        step (m + 1) (cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1)))
          (run (m + 1) (W.map fun x => cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1)))) :=
      rfl
    have h2 : permState (x :: W) = permLetterStep x (permState W) := rfl
    rw [h1, ih, h2]
    obtain ⟨i, b⟩ := x
    have hi := i.isLt
    have hidx : ∀ c : ℤ, |c| = (i : ℤ) + 1 →
        (if (permState W).1 % 2 = 0 then |c| - 1 else ((m + 1 : ℕ) : ℤ) - 2 - (|c| - 1)) =
          (((if (permState W).1 % 2 = 0 then i else i.rev : Fin m) : ℕ) : ℤ) := by
      intro c hc
      split_ifs
      · omega
      · rw [Fin.val_rev]
        omega
    cases b
    · have hc : |(-((i : ℤ) + 1))| = (i : ℤ) + 1 := by
        rw [abs_neg, abs_of_nonneg (by omega)]
      have hneg : ¬ (0 : ℤ) < -((i : ℤ) + 1) := by omega
      simp only [cond_false, step, permLetterStep, if_neg hneg, Bool.false_eq_true, if_false]
      rw [hidx _ hc, letterTable_true, cascade_permTable]
    · have hc : |(i : ℤ) + 1| = (i : ℤ) + 1 := abs_of_nonneg (by omega)
      have hpos : (0 : ℤ) < (i : ℤ) + 1 := by omega
      simp only [cond_true, step, permLetterStep, if_pos hpos, if_true]
      rw [hidx _ hc, letterTable_false, cascade_permTable]

/-! ### The invariant -/

/-- A generator moves across the inverse of the Garside element to its mirror. -/
theorem σ_mul_garside_inv (j : Fin m) :
    BraidGroup.σ (n := m + 1) j * (garside (m + 1))⁻¹ =
      (garside (m + 1))⁻¹ * BraidGroup.σ (n := m + 1) j.rev := by
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, garside_mul_σ (n := m + 1) j, mul_assoc,
    mul_inv_cancel, mul_one]

/-- A generator moves across a power of the inverse of the Garside element to itself or to its
mirror, according to the parity of the exponent. -/
theorem σ_mul_garside_inv_pow (i : Fin m) (k : ℕ) :
    BraidGroup.σ (n := m + 1) i * (garside (m + 1))⁻¹ ^ k =
      (garside (m + 1))⁻¹ ^ k *
        BraidGroup.σ (n := m + 1) (if k % 2 = 0 then i else i.rev) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc,
      σ_mul_garside_inv (if k % 2 = 0 then i else i.rev), ← mul_assoc]
    congr 2
    by_cases hk : k % 2 = 0
    · have hk' : ¬ (k + 1) % 2 = 0 := by omega
      rw [if_pos hk, if_neg hk']
    · have hk' : (k + 1) % 2 = 0 := by omega
      rw [if_neg hk, if_pos hk', Fin.rev_rev]

/-- **The invariant of the algorithm.** After the word `W` has been read, the lifts of the
factors form a padded list, and `W` represents the product of the inverse of the Garside
element to the power the exponent and the product of the lifts of the factors. -/
theorem mk_eq_permState (W : List (Fin m × Bool)) :
    IsPadded (fundamental (posGen m)) ((permState W).2.map (permBraid (posGen m))) ∧
      BraidGroup.mk (m + 1) (FreeGroup.mk W) = (garside (m + 1))⁻¹ ^ (permState W).1 *
        ((((permState W).2.map (permBraid (posGen m))).prod : positiveSubmonoid (m + 1)) :
          BraidGroup (m + 1)) := by
  induction W with
  | nil =>
    refine ⟨trivial, ?_⟩
    have h : permState ([] : List (Fin m × Bool)) = (0, []) := rfl
    rw [h, ← FreeGroup.one_eq_mk, map_one]
    simp
  | cons x W ih =>
    obtain ⟨ihp, ihe⟩ := ih
    have h2 : permState (x :: W) = permLetterStep x (permState W) := rfl
    have hmk : FreeGroup.mk (x :: W) = FreeGroup.mk [x] * FreeGroup.mk W := rfl
    rw [h2, hmk, map_mul, ihe]
    obtain ⟨i, b⟩ := x
    have hG := garsideSystem_positive m
    have hcomm := σ_mul_garside_inv_pow i (permState W).1
    cases b
    · simp only [permLetterStep, Bool.false_eq_true, if_false]
      obtain ⟨hp, hprod⟩ := hG.isPadded_cascadePerm isPairStep_permStep
        (Fin.revPerm * adjSwap (if (permState W).1 % 2 = 0 then i else i.rev)) (permState W).2 ihp
      refine ⟨hp, ?_⟩
      rw [hprod, Submonoid.coe_mul]
      have hQ := mul_permBraid_eq_fundamental hG.toBraidRel
        (adjSwap (if (permState W).1 % 2 = 0 then i else i.rev))
      rw [adjSwap_inv, permBraid_adjSwap hG.toBraidRel] at hQ
      have hQ' := congrArg (Subtype.val) hQ
      rw [Submonoid.coe_mul, fundamental_posGen] at hQ'
      have hQ'' := eq_mul_inv_of_mul_eq hQ'
      have hmk1 : BraidGroup.mk (m + 1) (FreeGroup.mk [(i, false)]) =
          (BraidGroup.σ (n := m + 1) i)⁻¹ := by
        rw [← BraidGroup.mk_of (n := m + 1) i, ← map_inv]
        rfl
      have hcomm' : (BraidGroup.σ (n := m + 1) i)⁻¹ * (garside (m + 1))⁻¹ ^ (permState W).1 =
          (garside (m + 1))⁻¹ ^ (permState W).1 *
            (BraidGroup.σ (n := m + 1) (if (permState W).1 % 2 = 0 then i else i.rev))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hcomm, mul_assoc, mul_inv_cancel, mul_one]
      rw [hmk1, ← mul_assoc, hcomm', hQ'', pow_succ]
      change _ = _ * _ * (_ * (BraidGroup.σ (n := m + 1)
        (if (permState W).1 % 2 = 0 then i else i.rev))⁻¹ * _)
      simp only [mul_assoc, inv_mul_cancel_left]
    · simp only [permLetterStep, if_true]
      obtain ⟨hp, hprod⟩ := hG.isPadded_cascadePerm isPairStep_permStep
        (adjSwap (if (permState W).1 % 2 = 0 then i else i.rev)) (permState W).2 ihp
      refine ⟨hp, ?_⟩
      rw [hprod, permBraid_adjSwap hG.toBraidRel, Submonoid.coe_mul]
      have hmk1 : BraidGroup.mk (m + 1) (FreeGroup.mk [(i, true)]) =
          BraidGroup.σ (n := m + 1) i := BraidGroup.mk_of (n := m + 1) i
      rw [hmk1, ← mul_assoc, hcomm, mul_assoc]
      rfl

/-! ### The answer -/

/-- A list consists of `k` entries `a` followed by entries `b` exactly when its first `k`
entries are `a` and the others are `b`. -/
theorem eq_replicate_append_iff {α : Type*} {L : List α} {k : ℕ} (hk : k ≤ L.length) (a b : α) :
    L = List.replicate k a ++ List.replicate (L.length - k) b ↔
      (∀ t ∈ L.take k, t = a) ∧ ∀ t ∈ L.drop k, t = b := by
  constructor
  · intro h
    have h1 : L.take k = List.replicate k a := by
      conv_lhs => rw [h]
      rw [List.take_left' (List.length_replicate ..)]
    have h2 : L.drop k = List.replicate (L.length - k) b := by
      conv_lhs => rw [h]
      rw [List.drop_left' (List.length_replicate ..)]
    rw [h1, h2]
    exact ⟨fun t ht => List.eq_of_mem_replicate ht, fun t ht => List.eq_of_mem_replicate ht⟩
  · rintro ⟨h1, h2⟩
    have e1 : L.take k = List.replicate k a :=
      List.eq_replicate_iff.2 ⟨by rw [List.length_take]; omega, h1⟩
    have e2 : L.drop k = List.replicate (L.length - k) b :=
      List.eq_replicate_iff.2 ⟨List.length_drop, h2⟩
    rw [← e1, ← e2, List.take_append_drop]

/-- **Thurston's algorithm decides the word problem**, on `m + 1` strands: it accepts the list
of the codes of the letters of a word exactly when the word represents the trivial braid. -/
theorem accepts_iff_succ (W : List (Fin m × Bool)) :
    accepts (m + 1) (W.map fun x => cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1))) = true ↔
      BraidGroup.mk (m + 1) (FreeGroup.mk W) = 1 := by
  have hspec := permState_spec W
  have hlen : (permState W).2.length = W.length := by
    have h := length_snd_run (m + 1)
      (W.map fun x => cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1)))
    rw [hspec] at h
    simpa using h
  have hk : (permState W).1 ≤ (permState W).2.length := by
    have h := fst_run_le (m + 1)
      (W.map fun x => cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1)))
    rw [hspec] at h
    rw [hlen]
    simpa using h
  obtain ⟨hp, he⟩ := mk_eq_permState W
  have hG := garsideSystem_positive m
  have h1 : BraidGroup.mk (m + 1) (FreeGroup.mk W) = 1 ↔
      ((permState W).2.map (permBraid (posGen m))).prod =
        fundamental (posGen m) ^ (permState W).1 := by
    rw [he, inv_pow, inv_mul_eq_one, ← fundamental_posGen, ← SubmonoidClass.coe_pow,
      Subtype.ext_iff, eq_comm]
  rw [h1, hG.prod_map_permBraid_eq_pow_iff hp hk, eq_replicate_append_iff hk, accepts, hspec,
    Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  simp only [decide_eq_true_eq, ← List.map_take, ← List.map_drop, List.forall_mem_map]
  have e1 : ((List.range (m + 1)).map fun p : ℕ => ((m + 1 : ℕ) : ℤ) - 1 - p) =
      permTable (Fin.revPerm : Equiv.Perm (Fin (m + 1))) := map_range_eq_permTable_revPerm
  have e2 : ((List.range (m + 1)).map fun p : ℕ => (p : ℤ)) =
      permTable (1 : Equiv.Perm (Fin (m + 1))) := map_range_eq_permTable_one
  rw [e1, e2]
  simp only [permTable_injective.eq_iff]

/-- **Thurston's algorithm decides the word problem.** For `n ≥ 2` strands, the algorithm
accepts the list of the codes of the letters of a word in the Artin generators and their
inverses, the code of `σ i` being `i + 1` and that of its inverse `-(i + 1)`, exactly when the
word represents the trivial braid. -/
theorem accepts_iff (n : ℕ) (hn : 2 ≤ n) (W : List (Fin (n - 1) × Bool)) :
    accepts n (W.map fun x => cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1))) = true ↔
      BraidGroup.mk n (FreeGroup.mk W) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact accepts_iff_succ W

end Braid.WordAlgorithm
