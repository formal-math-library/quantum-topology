/-
The standard lift of the longest permutation reverses the basis, up to signs.
-/
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity

/-!
# The longest word

The lift of the longest permutation along its standard reduced word sends every basis vector to the
one with the opposite index, up to a factor.

## Main results

* `FurtherNotions.longestWord_perm`
* `FurtherNotions.exists_longestWord_mulVec`
-/

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace FurtherNotions

variable {m : ℕ}

/-- The simple transposition of the indices `i` and `i + 1`. -/
def simpleSwap (i : Fin m) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.swap i.castSucc i.succ

/-- The transposition on the indices as numbers. -/
theorem simpleSwap_apply (i : Fin m) (j : Fin (m + 1)) :
    (simpleSwap i j : ℕ) =
      if (j : ℕ) = i then (i : ℕ) + 1 else if (j : ℕ) = i + 1 then (i : ℕ) else j := by
  rw [simpleSwap, Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp

/-- A block `s_k ⋯ s_0` of the longest word moves the index `0` to `k + 1`. -/
theorem block_perm (k : ℕ) (hk : k < m) (j : Fin (m + 1)) :
    ((((List.finRange (k + 1)).map (Fin.castLE hk)).reverse.map simpleSwap).prod j : ℕ) =
      if (j : ℕ) = 0 then k + 1 else if (j : ℕ) ≤ k + 1 then (j : ℕ) - 1 else j := by
  induction k with
  | zero =>
    simp [List.finRange_succ, simpleSwap_apply]
    split_ifs <;> omega
  | succ k ih =>
    have e1 : Fin.castLE hk ∘ Fin.castSucc = Fin.castLE (show k + 1 ≤ m by omega) :=
      funext fun _ => rfl
    rw [List.finRange_succ_last, List.map_append, List.reverse_append, List.map_append,
      List.prod_append, List.map_map, e1, Equiv.Perm.mul_apply]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_cons, List.prod_nil, mul_one, simpleSwap_apply, ih (by omega)]
    simp only [Fin.val_castLE, Fin.val_last]
    split_ifs <;> omega

/-- The first `t` blocks of the longest word reverse the first `t + 1` indices. -/
theorem blocks_perm (t : ℕ) (ht : t ≤ m) (j : Fin (m + 1)) :
    (((((List.finRange t).map (Fin.castLE ht)).flatMap fun k : Fin m =>
      ((List.finRange (k.val + 1)).map (Fin.castLE k.isLt)).reverse).map simpleSwap).prod j : ℕ) =
      if (j : ℕ) ≤ t then t - j else j := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    have e1 : Fin.castLE ht ∘ Fin.castSucc = Fin.castLE (show t ≤ m by omega) := funext fun _ => rfl
    rw [List.finRange_succ_last, List.map_append, List.flatMap_append, List.map_append,
      List.prod_append, List.map_map, e1, Equiv.Perm.mul_apply, ih]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine (congrArg (fun y : ℕ => if y ≤ t then t - y else y) (block_perm t ht j)).trans ?_
    split_ifs <;> omega

/-- The longest word reverses the order of the indices. -/
theorem longestWord_perm (j : Fin (m + 1)) : ((longestWord m).map simpleSwap).prod j = j.rev := by
  have h := blocks_perm m le_rfl j
  have e : (List.finRange m).map (Fin.castLE le_rfl) = List.finRange m := by simp
  rw [e, if_pos (Nat.lt_succ_iff.1 j.2)] at h
  refine Fin.ext (h.trans ?_)
  rw [Fin.val_rev]
  omega

/-- The lift of a simple transposition moves the basis vectors as it does, up to a sign. -/
theorem exists_simpleReflectionLift_mulVec {K : Type*} [CommRing K] (i : Fin m) (j : Fin (m + 1)) :
    ∃ ε : Kˣ, ((simpleReflectionLift i : SL(m + 1, K)) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ
      Pi.single j 1 = (ε : K) • Pi.single (simpleSwap i j) 1 := by
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have hT : ∀ (a b : Fin (m + 1)) (c : K) (v : Fin (m + 1) → K),
      transvection a b c *ᵥ v = v + Pi.single a (c * v b) := fun a b c v => by
    rw [Matrix.transvection, add_mulVec, one_mulVec, single_mulVec]
    rfl
  have hM : ((simpleReflectionLift i : SL(m + 1, K)) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
      transvection i.succ i.castSucc 1 * transvection i.castSucc i.succ (-1) *
        transvection i.succ i.castSucc 1 := rfl
  rw [hM, ← mulVec_mulVec, ← mulVec_mulVec, hT, hT, hT]
  by_cases h1 : j = i.castSucc
  · refine ⟨1, ?_⟩
    subst h1
    rw [simpleSwap, Equiv.swap_apply_left]
    funext x
    by_cases h2 : x = i.castSucc
    · subst h2; simp [h, h.symm]
    · by_cases h3 : x = i.succ
      · subst h3; simp [h, h.symm]
      · simp [h, h.symm, h2, h3]
  by_cases h2 : j = i.succ
  · refine ⟨-1, ?_⟩
    subst h2
    rw [simpleSwap, Equiv.swap_apply_right]
    funext x
    by_cases h2 : x = i.castSucc
    · subst h2; simp [h]
    · by_cases h3 : x = i.succ
      · subst h3; simp [h, h.symm]
      · simp [h, h2, h3]
  · refine ⟨1, ?_⟩
    rw [simpleSwap, Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [Ne.symm h1, Ne.symm h2]

/-- **The lift of the longest permutation** reverses the basis, up to signs. -/
theorem exists_longestWord_mulVec {K : Type*} [CommRing K] (j : Fin (m + 1)) :
    ∃ ε : Kˣ, ((((longestWord m).map simpleReflectionLift).prod : SL(m + 1, K)) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ Pi.single j 1 = (ε : K) • Pi.single j.rev 1 := by
  have key : ∀ (l : List (Fin m)) (j : Fin (m + 1)),
      ∃ ε : Kˣ, (((l.map simpleReflectionLift).prod : SL(m + 1, K)) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ Pi.single j 1 =
          (ε : K) • Pi.single ((l.map simpleSwap).prod j) 1 := by
    intro l
    induction l with
    | nil =>
      exact fun j => ⟨1, by
        rw [List.map_nil, List.prod_nil, Matrix.SpecialLinearGroup.coe_one, one_mulVec,
          Units.val_one, one_smul]
        rfl⟩
    | cons a l ih =>
      intro j
      obtain ⟨ε, h⟩ := ih j
      obtain ⟨δ, h'⟩ := exists_simpleReflectionLift_mulVec (K := K) a ((l.map simpleSwap).prod j)
      refine ⟨ε * δ, ?_⟩
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
        Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, h, mulVec_smul, h', smul_smul,
        Units.val_mul]
  rw [← longestWord_perm]
  exact key _ j

end FurtherNotions
