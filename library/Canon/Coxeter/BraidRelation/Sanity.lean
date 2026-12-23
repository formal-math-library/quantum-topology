import Canon.Coxeter.BraidRelation
import Canon.GroupTheory.Coxeter.Basic
import Canon.Lemmas.Coxeter.SymmetricGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for braid relations

* the two alternating words: their letters, their length, and Mathlib's alternating word;
* the braid relation for `m = 2, 3, 4`, for `m` infinite and for a generator with itself;
* for involutions the braid relation holds exactly when `(s * r) ^ m = 1`, so it holds for the
  simple reflections of a Coxeter system, and the relations that present a Coxeter group are
  the braid relations of involutions;
* links with `CoxeterMatrix.BraidRelationsHold` and with the braid relators
  `CoxeterMatrix.braidRelation` of the free group;
* the symmetric group on three letters, the symmetries of the square, type `A`, and free
  generators, for which the relation fails.
-/

namespace CoxeterMatrix

variable {B : Type*} {G : Type*}

/-! ### The alternating words -/

/-- The word with no letter. -/
theorem alternatingWordFrom_zero (i i' : B) : alternatingWordFrom i i' 0 = [] := rfl

/-- The word with five letters on `true` and `false` that starts with `true`. -/
theorem alternatingWordFrom_true_false :
    alternatingWordFrom true false 5 = [true, false, true, false, true] := by
  decide

/-- Two letters: `i, i'`. -/
theorem alternatingWordFrom_two (i i' : B) : alternatingWordFrom i i' 2 = [i, i'] := rfl

/-- Three letters: `i, i', i`. -/
theorem alternatingWordFrom_three (i i' : B) : alternatingWordFrom i i' 3 = [i, i', i] := rfl

/-- Four letters: `i, i', i, i'`. -/
theorem alternatingWordFrom_four (i i' : B) : alternatingWordFrom i i' 4 = [i, i', i, i'] := rfl

/-- The word has `m` letters. -/
theorem length_alternatingWordFrom (i i' : B) (m : ℕ) :
    (alternatingWordFrom i i' m).length = m := by
  induction m generalizing i i' with
  | zero => rfl
  | succ m ih => simp [alternatingWordFrom, ih]

/-- The letters in even places are `i`, those in odd places are `i'`, counting from `0`. -/
theorem getElem?_alternatingWordFrom (i i' : B) (m k : ℕ) (hk : k < m) :
    (alternatingWordFrom i i' m)[k]? = some (if Even k then i else i') := by
  induction m generalizing i i' k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp [alternatingWordFrom]
    | succ k =>
      rw [alternatingWordFrom, List.getElem?_cons_succ, ih i' i k (by omega)]
      by_cases h : Even k
      · simp [h, Nat.even_add_one]
      · simp [h, Nat.even_add_one]

/-- Read backwards, the word is Mathlib's alternating word that ends with `i`. -/
theorem alternatingWordFrom_eq_reverse (i i' : B) (m : ℕ) :
    alternatingWordFrom i i' m = (CoxeterSystem.alternatingWord i' i m).reverse := by
  induction m generalizing i i' with
  | zero => rfl
  | succ m ih =>
    rw [alternatingWordFrom, CoxeterSystem.alternatingWord_succ, List.concat_eq_append,
      List.reverse_append, ih]
    rfl

/-! ### The relation in small cases -/

section Monoid

variable [Monoid G] (M : CoxeterMatrix B) (f : B → G) (i i' : B)

/-- For `m = 2` the braid relation says that the two elements commute. -/
theorem braidRelationHolds_iff_of_eq_two (h : M i i' = 2) :
    M.BraidRelationHolds f i i' ↔ f i * f i' = f i' * f i := by
  simp [BraidRelationHolds, h, alternatingWordFrom]

/-- For `m = 3` the braid relation is `s * r * s = r * s * r`. -/
theorem braidRelationHolds_iff_of_eq_three (h : M i i' = 3) :
    M.BraidRelationHolds f i i' ↔ f i * f i' * f i = f i' * f i * f i' := by
  simp [BraidRelationHolds, h, alternatingWordFrom, mul_assoc]

/-- For `m = 4` the braid relation is `s * r * s * r = r * s * r * s`. -/
theorem braidRelationHolds_iff_of_eq_four (h : M i i' = 4) :
    M.BraidRelationHolds f i i' ↔ f i * f i' * f i * f i' = f i' * f i * f i' * f i := by
  simp [BraidRelationHolds, h, alternatingWordFrom, mul_assoc]

/-- Where the entry of the Coxeter matrix is `0` (no relation between the two generators), the
braid relation is the trivial equation `1 = 1`. -/
theorem braidRelationHolds_of_eq_zero (h : M i i' = 0) : M.BraidRelationHolds f i i' := by
  simp [BraidRelationHolds, h, alternatingWordFrom]

/-- For `i' = i` both sides are `f i`. -/
theorem braidRelationHolds_self : M.BraidRelationHolds f i i := by
  simp [BraidRelationHolds]

/-- The braid relation for `i`, `i'` is the braid relation for `i'`, `i` with its two sides
exchanged. -/
theorem braidRelationHolds_comm : M.BraidRelationHolds f i i' ↔ M.BraidRelationHolds f i' i := by
  unfold BraidRelationHolds
  rw [M.symmetric i' i]
  exact eq_comm

end Monoid

/-! ### Involutions: the braid relation and the relation `(s * r) ^ m = 1` -/

section Group

variable [Group G]

/-- The alternating product of `m` factors of two involutions `a`, `b`, starting with `a`,
times the inverse of the alternating product of `m` factors starting with `b`, is
`(a * b) ^ m`. -/
theorem prod_alternatingWordFrom_mul_inv (f : B → G) (i i' : B)
    (hi : f i * f i = 1) (hi' : f i' * f i' = 1) (m : ℕ) :
    ((alternatingWordFrom i i' m).map f).prod * ((alternatingWordFrom i' i m).map f).prod⁻¹ =
      (f i * f i') ^ m := by
  have ha : (f i)⁻¹ = f i := inv_eq_of_mul_eq_one_right hi
  have hb : (f i')⁻¹ = f i' := inv_eq_of_mul_eq_one_right hi'
  induction m with
  | zero => simp [alternatingWordFrom]
  | succ m ih =>
    have h1 : ((alternatingWordFrom i' i m).map f).prod *
        ((alternatingWordFrom i i' m).map f).prod⁻¹ = (f i' * f i) ^ m := by
      rw [← inv_inj, mul_inv_rev, inv_inv, ih, ← inv_pow, mul_inv_rev, ha, hb]
    simp only [alternatingWordFrom, List.map_cons, List.prod_cons, mul_inv_rev, hb]
    calc f i * ((alternatingWordFrom i' i m).map f).prod *
          (((alternatingWordFrom i i' m).map f).prod⁻¹ * f i')
        = f i * (((alternatingWordFrom i' i m).map f).prod *
          ((alternatingWordFrom i i' m).map f).prod⁻¹) * f i' := by simp only [mul_assoc]
      _ = f i * (f i' * f i) ^ m * f i' := by rw [h1]
      _ = (f i * f i') ^ (m + 1) := by rw [← mul_pow_mul, mul_assoc, ← pow_succ]

/-- For two involutions the braid relation holds exactly when `(s * r) ^ m = 1`. -/
theorem braidRelationHolds_iff_pow_eq_one (M : CoxeterMatrix B) (f : B → G) (i i' : B)
    (hi : f i * f i = 1) (hi' : f i' * f i' = 1) :
    M.BraidRelationHolds f i i' ↔ (f i * f i') ^ M i i' = 1 := by
  rw [← prod_alternatingWordFrom_mul_inv f i i' hi hi', mul_inv_eq_one]
  exact Iff.rfl

end Group

/-! ### Coxeter systems -/

/-- In a Coxeter system the braid relation holds for every pair of simple reflections. -/
theorem braidRelationHolds_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i i' : B) : M.BraidRelationHolds cs.simple i i' :=
  (braidRelationHolds_iff_pow_eq_one M cs.simple i i' (cs.simple_mul_simple_self i)
    (cs.simple_mul_simple_self i')).2 (cs.simple_mul_simple_pow i i')

/-- The relations `(s * r) ^ m = 1` that present a Coxeter group say that the generators are
involutions and satisfy the braid relations. -/
theorem isLiftable_iff_braidRelationHolds [Group G] (M : CoxeterMatrix B) (f : B → G) :
    M.IsLiftable f ↔ (∀ i, f i * f i = 1) ∧ ∀ i i', M.BraidRelationHolds f i i' := by
  constructor
  · intro h
    have h1 : ∀ i, f i * f i = 1 := fun i => by simpa [M.diagonal i] using h i i
    exact ⟨h1, fun i i' => (braidRelationHolds_iff_pow_eq_one M f i i' (h1 i) (h1 i')).2 (h i i')⟩
  · rintro ⟨h1, h2⟩ i i'
    exact (braidRelationHolds_iff_pow_eq_one M f i i' (h1 i) (h1 i')).1 (h2 i i')

/-! ### The braid words of Mathlib and the braid relators -/

/-- Mathlib's alternating word, which ends with its second letter, starts with its first letter
when its length is even and with its second letter when its length is odd. -/
theorem alternatingWord_eq_ite (i i' : B) (m : ℕ) :
    CoxeterSystem.alternatingWord i i' m =
      if Even m then alternatingWordFrom i i' m else alternatingWordFrom i' i m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', ih]
    by_cases h : Even m
    · simp [h, Nat.even_add_one, alternatingWordFrom]
    · simp [h, Nat.even_add_one, alternatingWordFrom]

/-- A family of elements of a monoid satisfies the braid relations of `M`, in the sense of
`CoxeterMatrix.BraidRelationsHold`, exactly when the braid relation holds for every pair. -/
theorem braidRelationsHold_iff [Monoid G] (M : CoxeterMatrix B) (f : B → G) :
    M.BraidRelationsHold f ↔ ∀ i i', M.BraidRelationHolds f i i' := by
  refine forall₂_congr fun i i' => ?_
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, M.symmetric i' i, alternatingWord_eq_ite,
    alternatingWord_eq_ite]
  by_cases h : Even (M i i')
  · simp only [h, if_true]
    exact Iff.rfl
  · simp only [h, if_false]
    exact eq_comm

/-- The braid relator `CoxeterMatrix.braidRelation` of the free group is sent to `1` by the
homomorphism that extends `f` exactly when the braid relation holds for `f`. -/
theorem lift_braidRelation_eq_one_iff [Group G] (M : CoxeterMatrix B) (f : B → G) (i i' : B) :
    FreeGroup.lift f (M.braidRelation i i') = 1 ↔ M.BraidRelationHolds f i i' := by
  have hw : ∀ w : List B, FreeGroup.lift f ((w.map FreeGroup.of).prod) = (w.map f).prod := by
    intro w
    induction w with
    | nil => simp
    | cons a w ih => simp [ih]
  rw [braidRelation, map_mul, map_inv, hw, hw, mul_inv_eq_one, CoxeterSystem.braidWord,
    CoxeterSystem.braidWord, M.symmetric i' i, alternatingWord_eq_ite, alternatingWord_eq_ite]
  by_cases h : Even (M i i')
  · simp only [h, if_true]
    exact Iff.rfl
  · simp only [h, if_false]
    exact eq_comm

open Equiv

/-! ### The symmetric group on three letters -/

/-- In the symmetric group on three letters, with its two adjacent transpositions as simple
reflections (`m = 3`), the braid relation is `s * r * s = r * s * r`. -/
theorem braidRelationHolds_perm_three_iff :
    (CoxeterMatrix.A 2).BraidRelationHolds (Perm.coxeterSystem 2).simple 0 1 ↔
      swap (0 : Fin 3) 1 * swap 1 2 * swap 0 1 = swap 1 2 * swap 0 1 * swap 1 2 := by
  rw [braidRelationHolds_iff_of_eq_three _ _ _ _ (by decide), Perm.coxeterSystem_simple,
    Perm.coxeterSystem_simple]
  rfl

/-- The braid relation `s * r * s = r * s * r` of the two adjacent transpositions of three
letters. -/
theorem braidRelationHolds_adjacentSwaps :
    (CoxeterMatrix.A 2).BraidRelationHolds ![swap (0 : Fin 3) 1, swap 1 2] 0 1 := by
  decide

/-- The two adjacent transpositions of three letters do not commute: for them the braid
relation with `m = 2` fails. -/
theorem not_braidRelationHolds_adjacentSwaps_two :
    ¬ (CoxeterMatrix.I 0).BraidRelationHolds ![swap (0 : Fin 3) 1, swap 1 2] 0 1 := by
  decide

/-- Nor do they satisfy the braid relation with `m = 4`. -/
theorem not_braidRelationHolds_adjacentSwaps_four :
    ¬ (CoxeterMatrix.I 2).BraidRelationHolds ![swap (0 : Fin 3) 1, swap 1 2] 0 1 := by
  decide

/-! ### The symmetries of the square -/

/-- Two reflections of the square in adjacent axes (`m = 4`) satisfy
`s * r * s * r = r * s * r * s`. -/
theorem braidRelationHolds_dihedral_four :
    (CoxeterMatrix.I 2).BraidRelationHolds
      ![DihedralGroup.sr (0 : ZMod 4), DihedralGroup.sr 1] 0 1 := by
  decide

/-- For these two reflections the relation reads `s * r * s * r = r * s * r * s`. -/
theorem braidRelationHolds_dihedral_four_iff :
    (CoxeterMatrix.I 2).BraidRelationHolds
        ![DihedralGroup.sr (0 : ZMod 4), DihedralGroup.sr 1] 0 1 ↔
      DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 1 * DihedralGroup.sr 0 *
          DihedralGroup.sr 1 =
        DihedralGroup.sr 1 * DihedralGroup.sr 0 * DihedralGroup.sr 1 * DihedralGroup.sr 0 :=
  braidRelationHolds_iff_of_eq_four _ _ _ _ (by decide)

/-- The relation `s * r * s = r * s * r` fails for them. -/
theorem not_braidRelationHolds_dihedral_four_three :
    ¬ (CoxeterMatrix.I 1).BraidRelationHolds
      ![DihedralGroup.sr (0 : ZMod 4), DihedralGroup.sr 1] 0 1 := by
  decide

/-! ### Type `A` -/

/-- In the symmetric group on `n + 1` letters, the braid relation for two adjacent
transpositions that share a letter is `s_i * s_j * s_i = s_j * s_i * s_j`. -/
theorem braidRelationHolds_perm_iff_of_succ (n : ℕ) (i j : Fin n) (h : (i : ℕ) + 1 = j) :
    (CoxeterMatrix.A n).BraidRelationHolds (Perm.coxeterSystem n).simple i j ↔
      swap i.castSucc i.succ * swap j.castSucc j.succ * swap i.castSucc i.succ =
        swap j.castSucc j.succ * swap i.castSucc i.succ * swap j.castSucc j.succ := by
  have hij : i ≠ j := fun e => by rw [e] at h; omega
  rw [braidRelationHolds_iff_of_eq_three _ _ _ _
    (by rw [SymmetricCoxeter.A_apply, if_neg hij, if_pos (Or.inr h)]),
    Perm.coxeterSystem_simple, Perm.coxeterSystem_simple]

/-- The braid relation for two adjacent transpositions with no common letter says that they
commute. -/
theorem braidRelationHolds_perm_iff_of_lt (n : ℕ) (i j : Fin n) (h : (i : ℕ) + 1 < j) :
    (CoxeterMatrix.A n).BraidRelationHolds (Perm.coxeterSystem n).simple i j ↔
      swap i.castSucc i.succ * swap j.castSucc j.succ =
        swap j.castSucc j.succ * swap i.castSucc i.succ := by
  have hij : i ≠ j := fun e => by rw [e] at h; omega
  rw [braidRelationHolds_iff_of_eq_two _ _ _ _
    (by rw [SymmetricCoxeter.A_apply, if_neg hij, if_neg (by omega)]),
    Perm.coxeterSystem_simple, Perm.coxeterSystem_simple]

/-! ### Free generators -/

/-- The free generators of a free monoid do not satisfy the braid relation with `m = 3`: the
words `0, 1, 0` and `1, 0, 1` are different. -/
theorem not_braidRelationHolds_freeMonoid :
    ¬ (CoxeterMatrix.A 2).BraidRelationHolds (FreeMonoid.of : Fin 2 → FreeMonoid (Fin 2)) 0 1 := by
  intro h
  have h' := congrArg FreeMonoid.toList h
  revert h'
  decide

end CoxeterMatrix
