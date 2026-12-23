import Canon.GroupTheory.Coxeter.Basic
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.PresentedGroup

/-!
# The braid group of a Coxeter matrix (Artin–Tits group)

Basic facts on `CoxeterMatrix.BraidGroup`: the values of the braid relators, the braid relations
among the generators, the universal property, the exponent sum, the projection onto the Coxeter
group, and the two extreme cases: one generator (an infinite cyclic group) and no finite
off-diagonal entry (a free group).
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The braid relator of a pair `(i, i)` is trivial: both alternating words are the word `i`. -/
theorem braidRelation_self (i : B) : M.braidRelation i i = 1 :=
  mul_inv_cancel _

/-- Exchanging the two indices inverts the braid relator. -/
theorem braidRelation_swap (i i' : B) : M.braidRelation i' i = (M.braidRelation i i')⁻¹ := by
  simp only [braidRelation, mul_inv_rev, inv_inv]

/-- The braid relator of a pair with entry `0` (no relation between the two generators) is
trivial: both alternating words are empty. -/
theorem braidRelation_of_eq_zero {i i' : B} (h : M i i' = 0) : M.braidRelation i i' = 1 := by
  have h' : M i' i = 0 := (M.symmetric i' i).trans h
  simp only [braidRelation, CoxeterSystem.braidWord, h, h', CoxeterSystem.alternatingWord,
    List.map_nil, List.prod_nil, inv_one, mul_one]

/-- The braid relator of a pair with entry `2` is the commutator relator
`i i' (i' i)⁻¹`. -/
theorem braidRelation_of_eq_two {i i' : B} (h : M i i' = 2) :
    M.braidRelation i i' =
      FreeGroup.of i * FreeGroup.of i' * (FreeGroup.of i' * FreeGroup.of i)⁻¹ := by
  have h' : M i' i = 2 := (M.symmetric i' i).trans h
  simp only [braidRelation, CoxeterSystem.braidWord, h, h', CoxeterSystem.alternatingWord,
    List.concat_eq_append, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

/-- The braid relator of a pair with entry `3` is `i' i i' (i i' i)⁻¹`. -/
theorem braidRelation_of_eq_three {i i' : B} (h : M i i' = 3) :
    M.braidRelation i i' =
      FreeGroup.of i' * FreeGroup.of i * FreeGroup.of i' *
        (FreeGroup.of i * FreeGroup.of i' * FreeGroup.of i)⁻¹ := by
  have h' : M i' i = 3 := (M.symmetric i' i).trans h
  simp only [braidRelation, CoxeterSystem.braidWord, h, h', CoxeterSystem.alternatingWord,
    List.concat_eq_append, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- Every braid relator belongs to the set of braid relators. -/
theorem braidRelation_mem_braidRelationsSet (i i' : B) :
    M.braidRelation i i' ∈ M.braidRelationsSet :=
  ⟨(i, i'), rfl⟩

/-- The set of braid relators is closed under inversion. -/
theorem inv_mem_braidRelationsSet {r : FreeGroup B} (hr : r ∈ M.braidRelationsSet) :
    r⁻¹ ∈ M.braidRelationsSet := by
  obtain ⟨⟨i, i'⟩, rfl⟩ := hr
  exact ⟨(i', i), M.braidRelation_swap i i'⟩

/-- The braid relations hold among the generators of the braid group of a Coxeter matrix: for
every pair of indices, the two alternating words of length `M i i'` have the same product. -/
theorem braidGenerator_braidWord (i i' : B) :
    ((CoxeterSystem.braidWord M i i').map M.braidGenerator).prod =
      ((CoxeterSystem.braidWord M i' i).map M.braidGenerator).prod := by
  have h : PresentedGroup.mk M.braidRelationsSet (M.braidRelation i i') = 1 :=
    (PresentedGroup.mk_eq_one_iff).mpr
      (Subgroup.subset_normalClosure (M.braidRelation_mem_braidRelationsSet i i'))
  simp only [braidRelation, map_mul, map_inv, map_list_prod, List.map_map, mul_inv_eq_one] at h
  exact h

/-- Two generators whose entry is `2` commute in the braid group. -/
theorem braidGenerator_commute {i i' : B} (h : M i i' = 2) :
    Commute (M.braidGenerator i) (M.braidGenerator i') := by
  have h' : M i' i = 2 := (M.symmetric i' i).trans h
  have e := M.braidGenerator_braidWord i i'
  simp only [CoxeterSystem.braidWord, h, h', CoxeterSystem.alternatingWord,
    List.concat_eq_append, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] at e
  exact e

/-- Two generators whose entry is `3` satisfy the braid relation of length three. -/
theorem braidGenerator_braid {i i' : B} (h : M i i' = 3) :
    M.braidGenerator i * M.braidGenerator i' * M.braidGenerator i =
      M.braidGenerator i' * M.braidGenerator i * M.braidGenerator i' := by
  have h' : M i' i = 3 := (M.symmetric i' i).trans h
  have e := M.braidGenerator_braidWord i i'
  simp only [CoxeterSystem.braidWord, h, h', CoxeterSystem.alternatingWord,
    List.concat_eq_append, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] at e
  simp only [mul_assoc]
  exact e.symm

/-- The product of the images of an alternating word under a family of elements of a monoid:
a power of `f i * f i'`, preceded by `f i'` when the length is odd. -/
theorem prod_map_alternatingWord {G : Type*} [Monoid G] (f : B → G) (i i' : B) (m : ℕ) :
    ((CoxeterSystem.alternatingWord i i' m).map f).prod =
      (if Even m then 1 else f i') * (f i * f i') ^ (m / 2) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.map_cons, List.prod_cons, ih]
    by_cases h : Even m
    · have h' : ¬Even (m + 1) := by
        rw [Nat.even_add_one]
        exact not_not.2 h
      have e : (m + 1) / 2 = m / 2 := by
        obtain ⟨k, rfl⟩ := h
        omega
      rw [if_pos h, if_pos h, if_neg h', one_mul, e]
    · have h' : Even (m + 1) := by
        rw [Nat.even_add_one]
        exact h
      have e : (m + 1) / 2 = m / 2 + 1 := by
        obtain ⟨k, hk⟩ := h'
        omega
      rw [if_neg h, if_neg h, if_pos h', one_mul, e, pow_succ', mul_assoc]

/-- For a family of involutions of a group, the braid relation of a pair of indices holds
exactly when the product of the two elements has order dividing the entry of the pair. -/
theorem braidWord_prod_eq_iff_of_involutive {G : Type*} [Group G] (f : B → G)
    (hf : ∀ i, f i * f i = 1) (i i' : B) :
    ((CoxeterSystem.braidWord M i i').map f).prod =
        ((CoxeterSystem.braidWord M i' i).map f).prod ↔
      (f i * f i') ^ M i i' = 1 := by
  have hba : f i' * f i = (f i * f i')⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [mul_assoc, ← mul_assoc (f i'), hf i', one_mul, hf i]
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, M.symmetric i' i,
    prod_map_alternatingWord, prod_map_alternatingWord, hba, inv_pow]
  by_cases h : Even (M i i')
  · rw [if_pos h, if_pos h, one_mul, one_mul, eq_inv_iff_mul_eq_one, ← pow_add]
    obtain ⟨k, hk⟩ := h
    have e : M i i' / 2 + M i i' / 2 = M i i' := by omega
    rw [e]
  · rw [if_neg h, if_neg h]
    have e : M i i' = 1 + (M i i' / 2 + M i i' / 2) := by
      have := Nat.not_even_iff_odd.1 h
      obtain ⟨k, hk⟩ := this
      omega
    have key : (f i * f i') ^ M i i' =
        f i * (f i' * (f i * f i') ^ (M i i' / 2)) * (f i * f i') ^ (M i i' / 2) := by
      conv_lhs => rw [e]
      rw [pow_add, pow_one, pow_add, mul_assoc (f i), ← mul_assoc, ← mul_assoc, mul_assoc (f i)]
    rw [key]
    constructor
    · intro h1
      rw [h1, ← mul_assoc, hf i, one_mul, inv_mul_cancel]
    · intro h1
      have h2 := eq_inv_of_mul_eq_one_left h1
      have h3 : f i' * (f i * f i') ^ (M i i' / 2) =
          f i * (f i * (f i' * (f i * f i') ^ (M i i' / 2))) := by
        rw [← mul_assoc (f i), hf i, one_mul]
      rw [h3, h2]

/-- A family of elements of a monoid satisfies the braid relations of type `A` exactly when
neighbours satisfy the braid relation of length three and the others commute. -/
theorem braidWord_prod_eq_typeA_iff (n : ℕ) {G : Type*} [Monoid G] (f : Fin n → G) :
    (∀ i i' : Fin n, ((CoxeterSystem.braidWord (CoxeterMatrix.A n) i i').map f).prod =
        ((CoxeterSystem.braidWord (CoxeterMatrix.A n) i' i).map f).prod) ↔
      (∀ i j : Fin n, i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) ∧
        ∀ i j : Fin n, i.val + 1 < j.val → f i * f j = f j * f i := by
  have h3 : ∀ i j : Fin n, i.val + 1 = j.val → CoxeterMatrix.A n i j = 3 := by
    intro i j h
    show (if _ then 1 else _) = 3
    rw [if_neg (fun e => by subst e; omega), if_pos (Or.inr h)]
  have h2 : ∀ i j : Fin n, i.val + 1 < j.val → CoxeterMatrix.A n i j = 2 := by
    intro i j h
    show (if _ then 1 else _) = 2
    rw [if_neg (fun e => by subst e; omega), if_neg (by omega)]
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · have e := h i j
      simp only [CoxeterSystem.braidWord, h3 i j hij, (CoxeterMatrix.A n).symmetric j i,
        CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at e
      rw [mul_assoc, mul_assoc]
      exact e.symm
    · have e := h i j
      simp only [CoxeterSystem.braidWord, h2 i j hij, (CoxeterMatrix.A n).symmetric j i,
        CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at e
      exact e
  · rintro ⟨hb, hc⟩ i j
    rcases lt_trichotomy i.val j.val with h | h | h
    · by_cases h1 : i.val + 1 = j.val
      · simp only [CoxeterSystem.braidWord, h3 i j h1, (CoxeterMatrix.A n).symmetric j i,
          CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
          List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [← mul_assoc, ← mul_assoc]
        exact (hb i j h1).symm
      · simp only [CoxeterSystem.braidWord, h2 i j (by omega), (CoxeterMatrix.A n).symmetric j i,
          CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
          List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact hc i j (by omega)
    · have e : i = j := Fin.ext h
      subst e
      rfl
    · by_cases h1 : j.val + 1 = i.val
      · simp only [CoxeterSystem.braidWord, (CoxeterMatrix.A n).symmetric i j, h3 j i h1,
          CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
          List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [← mul_assoc, ← mul_assoc]
        exact hb j i h1
      · simp only [CoxeterSystem.braidWord, (CoxeterMatrix.A n).symmetric i j,
          h2 j i (by omega), CoxeterSystem.alternatingWord, List.concat_eq_append,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
        exact (hc j i (by omega)).symm

/-- The generators generate the braid group of a Coxeter matrix. -/
theorem closure_range_braidGenerator : Subgroup.closure (Set.range M.braidGenerator) = ⊤ :=
  PresentedGroup.closure_range_of M.braidRelationsSet

namespace BraidGroup

variable {M}

/-- The universal property of the braid group of a Coxeter matrix: a family `f` of elements of
a group for which the two alternating words of length `M i i'` have the same product, for every
pair of indices, extends to a homomorphism that sends the generator of index `i` to `f i`. -/
def lift {G : Type*} [Group G] (f : B → G)
    (hf : ∀ i i', ((CoxeterSystem.braidWord M i i').map f).prod =
      ((CoxeterSystem.braidWord M i' i).map f).prod) : M.BraidGroup →* G :=
  PresentedGroup.toGroup (rels := M.braidRelationsSet) (f := f) <| by
    rintro _ ⟨⟨i, i'⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_list_prod,
      List.map_map, Function.comp_def, FreeGroup.lift_apply_of, hf i i', map_inv, mul_inv_cancel]

/-- The homomorphism `lift f hf` sends the generator of index `i` of the braid group of a Coxeter
matrix to `f i`. -/
@[simp]
theorem lift_braidGenerator {G : Type*} [Group G] (f : B → G)
    (hf : ∀ i i', ((CoxeterSystem.braidWord M i i').map f).prod =
      ((CoxeterSystem.braidWord M i' i).map f).prod) (i : B) :
    lift f hf (M.braidGenerator i) = f i :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms out of the braid group of a Coxeter matrix that agree on the generators
are equal. -/
theorem hom_ext {G : Type*} [Group G] {φ ψ : M.BraidGroup →* G}
    (h : ∀ i, φ (M.braidGenerator i) = ψ (M.braidGenerator i)) : φ = ψ :=
  PresentedGroup.ext (rels := M.braidRelationsSet) h

/-- The images of the generators under a homomorphism satisfy the braid relations. -/
theorem map_braidWord {G : Type*} [Monoid G] (φ : M.BraidGroup →* G) (i i' : B) :
    ((CoxeterSystem.braidWord M i i').map fun k => φ (M.braidGenerator k)).prod =
      ((CoxeterSystem.braidWord M i' i).map fun k => φ (M.braidGenerator k)).prod := by
  have h := congrArg φ (M.braidGenerator_braidWord i i')
  simpa only [map_list_prod, List.map_map, Function.comp_def] using h

variable (M)

/-- The exponent sum on the braid group of a Coxeter matrix: the homomorphism to the integers
that sends every generator to `1`. -/
def exponentSum : M.BraidGroup →* Multiplicative ℤ :=
  lift (fun _ => Multiplicative.ofAdd 1) fun i i' => by
    simp only [List.map_const', List.prod_replicate, CoxeterSystem.length_alternatingWord,
      M.symmetric i' i]

/-- The exponent sum of every generator of the braid group of a Coxeter matrix is `1`. -/
@[simp]
theorem exponentSum_braidGenerator (i : B) :
    exponentSum M (M.braidGenerator i) = Multiplicative.ofAdd 1 :=
  lift_braidGenerator _ _ i

/-- The exponent sum of the `k`-th power of a generator is `k`. -/
theorem exponentSum_braidGenerator_zpow (i : B) (k : ℤ) :
    exponentSum M (M.braidGenerator i ^ k) = Multiplicative.ofAdd k := by
  rw [map_zpow, exponentSum_braidGenerator, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- A generator of the braid group of a Coxeter matrix has infinite order: its `k`-th power is
trivial only for `k = 0`. -/
theorem braidGenerator_zpow_eq_one_iff (i : B) (k : ℤ) : M.braidGenerator i ^ k = 1 ↔ k = 0 := by
  constructor
  · intro h
    have e := exponentSum_braidGenerator_zpow M i k
    rw [h, map_one] at e
    exact (Multiplicative.ofAdd.injective (e.symm.trans ofAdd_zero.symm))
  · rintro rfl
    exact zpow_zero _

/-- The projection of the braid group of a Coxeter matrix onto its Coxeter group, sending each
generator to the simple reflection of the same index. -/
def toCoxeterGroup : M.BraidGroup →* M.Group :=
  lift M.simple fun i i' => by
    have h := M.toCoxeterSystem.wordProd_braidWord_eq i i'
    simpa only [CoxeterSystem.wordProd, CoxeterMatrix.toCoxeterSystem_simple] using h

/-- The projection onto the Coxeter group sends the generator of index `i` of the braid group to the
simple reflection of index `i`. -/
@[simp]
theorem toCoxeterGroup_braidGenerator (i : B) :
    toCoxeterGroup M (M.braidGenerator i) = M.simple i :=
  lift_braidGenerator _ _ i

/-- The projection of the braid group onto the Coxeter group is surjective. -/
theorem toCoxeterGroup_surjective : Function.Surjective (toCoxeterGroup M) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← M.toCoxeterSystem.subgroup_closure_range_simple, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨M.braidGenerator i, by
    rw [toCoxeterGroup_braidGenerator, CoxeterMatrix.toCoxeterSystem_simple]⟩

/-- The braid group of a Coxeter matrix with one index is infinite cyclic: the exponent sum is
an isomorphism onto the integers. -/
def equivInt [Unique B] : M.BraidGroup ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv (exponentSum M) (zpowersHom M.BraidGroup (M.braidGenerator default))
    (hom_ext fun i => by
      rw [Unique.eq_default i]
      simp only [MonoidHom.comp_apply, exponentSum_braidGenerator, zpowersHom_apply, toAdd_ofAdd,
        zpow_one, MonoidHom.id_apply])
    (MonoidHom.ext_mint (by
      simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
        exponentSum_braidGenerator, MonoidHom.id_apply]))

/-- For a Coxeter matrix with one index, the isomorphism `equivInt` sends the generator of the braid
group to `1`. -/
@[simp]
theorem equivInt_braidGenerator [Unique B] (i : B) :
    equivInt M (M.braidGenerator i) = Multiplicative.ofAdd 1 :=
  exponentSum_braidGenerator M i

/-- For a Coxeter matrix all of whose off-diagonal entries are `0`, the homomorphism from the
braid group to the free group on the indices that sends each generator to the free generator of
the same index. -/
def toFreeGroup (h : ∀ i i', i ≠ i' → M i i' = 0) : M.BraidGroup →* FreeGroup B :=
  lift FreeGroup.of fun i i' => by
    by_cases e : i = i'
    · rw [e]
    · rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, h i i' e, h i' i (Ne.symm e)]
      rfl

/-- For a Coxeter matrix all of whose off-diagonal entries are `0`, the homomorphism `toFreeGroup`
sends the generator of index `i` to the free generator of index `i`. -/
@[simp]
theorem toFreeGroup_braidGenerator (h : ∀ i i', i ≠ i' → M i i' = 0) (i : B) :
    toFreeGroup M h (M.braidGenerator i) = FreeGroup.of i :=
  lift_braidGenerator _ _ i

/-- The braid group of a Coxeter matrix all of whose off-diagonal entries are `0` (no relation
between distinct generators) is the free group on the indices. -/
def equivFreeGroup (h : ∀ i i', i ≠ i' → M i i' = 0) : M.BraidGroup ≃* FreeGroup B :=
  MonoidHom.toMulEquiv (toFreeGroup M h) (FreeGroup.lift M.braidGenerator)
    (hom_ext fun i => by
      simp only [MonoidHom.comp_apply, toFreeGroup_braidGenerator, FreeGroup.lift_apply_of,
        MonoidHom.id_apply])
    (FreeGroup.ext_hom _ _ fun i => by
      simp only [MonoidHom.comp_apply, toFreeGroup_braidGenerator, FreeGroup.lift_apply_of,
        MonoidHom.id_apply])

/-- For a Coxeter matrix all of whose off-diagonal entries are `0`, the isomorphism `equivFreeGroup`
sends the generator of index `i` to the free generator of index `i`. -/
@[simp]
theorem equivFreeGroup_braidGenerator (h : ∀ i i', i ≠ i' → M i i' = 0) (i : B) :
    equivFreeGroup M h (M.braidGenerator i) = FreeGroup.of i :=
  toFreeGroup_braidGenerator M h i

end BraidGroup

end CoxeterMatrix
