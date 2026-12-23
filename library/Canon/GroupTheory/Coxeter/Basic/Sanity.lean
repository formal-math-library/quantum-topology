import Canon.GroupTheory.Coxeter.Basic
import Canon.GroupTheory.Coxeter.Examples
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for `Canon.GroupTheory.Coxeter.Basic`

The braid group of a Coxeter matrix (the Artin–Tits group): the values of the braid relators
for the entries `1`, `2`, `3`, `4` and `0` (the encoding of `∞`), the set of relators of the
types `A₁` and `A₂`, the universal property of the group, its generators, and the examples of
the infinite cyclic group (type `A₁`), Artin's braid group (type `A`), the free group (all
off-diagonal entries `∞`) and the dihedral type with entry `4`. The Coxeter relators `s²` are
not braid relators, and the generators have infinite order, while the group maps onto the
Coxeter group.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

section BraidRelation

/-- The braid relator of a pair of equal indices is trivial: it is not the Coxeter relator
`s²`. -/
theorem braidRelation_diagonal (i : B) : M.braidRelation i i = 1 :=
  M.braidRelation_self i

/-- A pair of indices whose entry is `0`, the encoding of `∞`, has the trivial braid relator:
it contributes no relation. -/
theorem braidRelation_entry_zero {i i' : B} (h : M i i' = 0) : M.braidRelation i i' = 1 :=
  M.braidRelation_of_eq_zero h

/-- For the entry `2` the braid relator is `s t (t s)⁻¹`: the two generators commute. -/
theorem braidRelation_entry_two {i i' : B} (h : M i i' = 2) :
    M.braidRelation i i' =
      FreeGroup.of i * FreeGroup.of i' * (FreeGroup.of i' * FreeGroup.of i)⁻¹ :=
  M.braidRelation_of_eq_two h

/-- For the entry `3` the braid relator is `t s t (s t s)⁻¹`: both alternating words have three
letters. -/
theorem braidRelation_entry_three {i i' : B} (h : M i i' = 3) :
    M.braidRelation i i' =
      FreeGroup.of i' * FreeGroup.of i * FreeGroup.of i' *
        (FreeGroup.of i * FreeGroup.of i' * FreeGroup.of i)⁻¹ :=
  M.braidRelation_of_eq_three h

/-- For the dihedral type with entry `4` the braid relator is `s t s t (t s t s)⁻¹`: both
alternating words have four letters, one starting with `s` and the other with `t`. -/
theorem braidRelation_entry_four :
    (CoxeterMatrix.I 2).braidRelation 0 1 =
      FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0)⁻¹ := by
  have h : CoxeterMatrix.I 2 0 1 = 4 := rfl
  have h' : CoxeterMatrix.I 2 1 0 = 4 := rfl
  simp only [braidRelation, CoxeterSystem.braidWord, h, h', CoxeterSystem.alternatingWord,
    List.concat_eq_append, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- Exchanging the two indices inverts the braid relator: the pairs `(s, t)` and `(t, s)` give
the same relation. -/
theorem braidRelation_exchange (i i' : B) : M.braidRelation i' i = (M.braidRelation i i')⁻¹ :=
  M.braidRelation_swap i i'

/-- Every braid relator has exponent sum zero: it equates two words of the same length. -/
theorem braidRelation_exponentSum (i i' : B) :
    FreeGroup.lift (fun _ : B => Multiplicative.ofAdd (1 : ℤ)) (M.braidRelation i i') = 1 := by
  simp only [braidRelation, map_mul, map_inv, map_list_prod, List.map_map, Function.comp_def,
    FreeGroup.lift_apply_of, List.map_const', List.prod_replicate,
    CoxeterSystem.length_alternatingWord, M.symmetric i' i, mul_inv_cancel]

/-- The braid relator of the two generators of type `A₂` is not trivial in the free group. -/
theorem braidRelation_typeA_two_ne_one : (CoxeterMatrix.A 2).braidRelation 0 1 ≠ 1 := by
  intro h
  have h3 : CoxeterMatrix.A 2 0 1 = 3 := rfl
  rw [braidRelation_of_eq_three _ h3] at h
  have e := congrArg
    (FreeGroup.lift fun k : Fin 2 => if k = 0 then Multiplicative.ofAdd (1 : ℤ) else 1) h
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, map_one] at e
  revert e
  decide

end BraidRelation

section BraidRelationsSet

/-- Every braid relator lies in the set of relators, and the set is closed under inversion. -/
theorem braidRelationsSet_inv_mem (i i' : B) :
    M.braidRelation i i' ∈ M.braidRelationsSet ∧ (M.braidRelation i i')⁻¹ ∈ M.braidRelationsSet :=
  ⟨M.braidRelation_mem_braidRelationsSet i i',
    M.inv_mem_braidRelationsSet (M.braidRelation_mem_braidRelationsSet i i')⟩

/-- With a single index the only braid relator is the trivial one. -/
theorem braidRelationsSet_typeA_one : (CoxeterMatrix.A 1).braidRelationsSet = {1} := by
  ext r
  constructor
  · rintro ⟨⟨i, i'⟩, rfl⟩
    rw [Subsingleton.elim i' i]
    exact braidRelation_self _ i
  · rintro rfl
    exact ⟨(0, 0), braidRelation_self _ 0⟩

/-- For the type `A₂` the braid relators are the trivial one, `t s t (s t s)⁻¹` and its
inverse. -/
theorem braidRelationsSet_typeA_two :
    (CoxeterMatrix.A 2).braidRelationsSet =
      {1,
        FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 *
          (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0)⁻¹,
        FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
          (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹} := by
  have h01 : CoxeterMatrix.A 2 0 1 = 3 := rfl
  have h10 : CoxeterMatrix.A 2 1 0 = 3 := rfl
  ext r
  constructor
  · rintro ⟨⟨i, i'⟩, rfl⟩
    fin_cases i <;> fin_cases i'
    · exact Or.inl (braidRelation_self _ _)
    · exact Or.inr (Or.inl (braidRelation_of_eq_three _ h01))
    · exact Or.inr (Or.inr (braidRelation_of_eq_three _ h10))
    · exact Or.inl (braidRelation_self _ _)
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0, 0), braidRelation_self _ 0⟩
    · exact ⟨(0, 1), braidRelation_of_eq_three _ h01⟩
    · exact ⟨(1, 0), braidRelation_of_eq_three _ h10⟩

/-- If all off-diagonal entries are `0` (the encoding of `∞`), no relator is imposed besides
the trivial one. -/
theorem braidRelationsSet_subset_one_of_entries_zero (h : ∀ i i', i ≠ i' → M i i' = 0) :
    M.braidRelationsSet ⊆ {1} := by
  rintro _ ⟨⟨i, i'⟩, rfl⟩
  by_cases e : i = i'
  · rw [e]
    exact M.braidRelation_self i'
  · exact M.braidRelation_of_eq_zero (h i i' e)

/-- The Coxeter relator `s²` is not a consequence of the braid relators: it does not lie in the
normal closure of the set of braid relators, and in particular is not a braid relator. -/
theorem sq_not_mem_normalClosure_braidRelationsSet (i : B) :
    FreeGroup.of i ^ 2 ∉ Subgroup.normalClosure M.braidRelationsSet ∧
      FreeGroup.of i ^ 2 ∉ M.braidRelationsSet := by
  have key : FreeGroup.of i ^ 2 ∉ Subgroup.normalClosure M.braidRelationsSet := by
    intro h
    have h1 : PresentedGroup.mk M.braidRelationsSet (FreeGroup.of i ^ 2) = 1 :=
      PresentedGroup.mk_eq_one_iff.mpr h
    have h2 : M.braidGenerator i ^ (2 : ℤ) = 1 := by
      rw [zpow_ofNat]
      rw [map_pow] at h1
      exact h1
    exact absurd ((BraidGroup.braidGenerator_zpow_eq_one_iff M i 2).mp h2) (by decide)
  exact ⟨key, fun h => key (Subgroup.subset_normalClosure h)⟩

end BraidRelationsSet

section BraidGroup

/-- The universal property of the braid group of a Coxeter matrix: a family of elements of a
group that satisfies the braid relations extends in exactly one way to a homomorphism on the
braid group. -/
theorem braidGroup_existsUnique_hom {G : Type*} [Group G] (f : B → G)
    (hf : M.BraidRelationsHold f) :
    ∃! φ : M.BraidGroup →* G, ∀ i, φ (M.braidGenerator i) = f i :=
  ⟨BraidGroup.lift f hf, BraidGroup.lift_braidGenerator f hf, fun _ hψ =>
    BraidGroup.hom_ext fun i => (hψ i).trans (BraidGroup.lift_braidGenerator f hf i).symm⟩

/-- Conversely the images of the generators under a homomorphism satisfy the braid
relations. -/
theorem braidRelationsHold_of_hom {G : Type*} [Group G] (φ : M.BraidGroup →* G) :
    M.BraidRelationsHold fun i => φ (M.braidGenerator i) :=
  fun i i' => BraidGroup.map_braidWord φ i i'

/-- The braid group of type `A₁` (one generator, no relation) is infinite cyclic, generated by
its generator: it is the braid group on two strands. -/
theorem braidGroup_typeA_one_equiv_int :
    ∃ e : (CoxeterMatrix.A 1).BraidGroup ≃* Multiplicative ℤ,
      e ((CoxeterMatrix.A 1).braidGenerator 0) = Multiplicative.ofAdd 1 :=
  ⟨BraidGroup.equivInt _, BraidGroup.equivInt_braidGenerator _ 0⟩

/-- The braid group of type `A_{n-1}` is Artin's braid group on `n` strands, the generators
corresponding to the Artin generators. -/
theorem braidGroup_typeA_equiv_artin (n : ℕ) :
    ∃ e : (CoxeterMatrix.A (n - 1)).BraidGroup ≃* Braid.BraidGroup n,
      ∀ i, e ((CoxeterMatrix.A (n - 1)).braidGenerator i) = Braid.BraidGroup.σ i :=
  ⟨_root_.BraidGroup.artinEquiv n, _root_.BraidGroup.artinEquiv_sigma⟩

/-- If all off-diagonal entries are `0` (the encoding of `∞`), the braid group is the free
group on the indices. -/
theorem braidGroup_equiv_freeGroup_of_entries_zero (h : ∀ i i', i ≠ i' → M i i' = 0) :
    ∃ e : M.BraidGroup ≃* FreeGroup B, ∀ i, e (M.braidGenerator i) = FreeGroup.of i :=
  ⟨BraidGroup.equivFreeGroup M h, BraidGroup.equivFreeGroup_braidGenerator M h⟩

/-- The braid group of the infinite dihedral type is free on its two generators. -/
theorem braidGroup_infiniteDihedral_equiv_freeGroup :
    ∃ e : infiniteDihedral.BraidGroup ≃* FreeGroup (Fin 2),
      ∀ i, e (infiniteDihedral.braidGenerator i) = FreeGroup.of i :=
  braidGroup_equiv_freeGroup_of_entries_zero infiniteDihedral fun i i' h => by
    simp only [infiniteDihedral, Matrix.of_apply, h, if_false]

/-- The braid group of a Coxeter system maps onto the Coxeter group, each generator going to
the simple reflection of the same index; the squares of the generators lie in the kernel. -/
theorem braidGroup_surjects_onto_coxeterGroup {W : Type*} [Group W] (cs : CoxeterSystem M W) :
    ∃ π : M.BraidGroup →* W, Function.Surjective π ∧
      (∀ i, π (M.braidGenerator i) = cs.simple i) ∧ ∀ i, π (M.braidGenerator i ^ 2) = 1 := by
  have key : ∀ i, (cs.mulEquiv.symm.toMonoidHom.comp (BraidGroup.toCoxeterGroup M))
      (M.braidGenerator i) = cs.simple i := fun i => by
    simp only [MonoidHom.comp_apply, BraidGroup.toCoxeterGroup_braidGenerator]
    rfl
  refine ⟨cs.mulEquiv.symm.toMonoidHom.comp (BraidGroup.toCoxeterGroup M),
    cs.mulEquiv.symm.surjective.comp (BraidGroup.toCoxeterGroup_surjective M), key, fun i => ?_⟩
  rw [map_pow, key, cs.simple_sq]

/-- The braid group of type `A₂` is not commutative. -/
theorem braidGroup_typeA_two_not_commutative :
    ¬ ∀ x y : (CoxeterMatrix.A 2).BraidGroup, x * y = y * x := by
  intro h
  have e := congrArg
    (fun x => SymmetricCoxeter.π 2 (BraidGroup.toCoxeterGroup (CoxeterMatrix.A 2) x))
    (h ((CoxeterMatrix.A 2).braidGenerator 0) ((CoxeterMatrix.A 2).braidGenerator 1))
  simp only [map_mul, BraidGroup.toCoxeterGroup_braidGenerator] at e
  have e0 := SymmetricCoxeter.π_simple 2 0
  have e1 := SymmetricCoxeter.π_simple 2 1
  rw [CoxeterMatrix.toCoxeterSystem_simple] at e0 e1
  rw [e0, e1] at e
  revert e
  decide

end BraidGroup

section BraidGenerator

/-- The braid relations hold among the generators: for every pair of indices the two
alternating words of length `M i i'` have the same product in the braid group. -/
theorem braidGenerator_braidWord_prod (i i' : B) :
    ((CoxeterSystem.braidWord M i i').map M.braidGenerator).prod =
      ((CoxeterSystem.braidWord M i' i).map M.braidGenerator).prod :=
  M.braidGenerator_braidWord i i'

/-- The generators themselves satisfy the braid relations. -/
theorem braidRelationsHold_braidGenerator : M.BraidRelationsHold M.braidGenerator :=
  M.braidGenerator_braidWord

/-- Two generators with entry `2` commute. -/
theorem braidGenerator_mul_comm_of_entry_two {i i' : B} (h : M i i' = 2) :
    M.braidGenerator i * M.braidGenerator i' = M.braidGenerator i' * M.braidGenerator i :=
  (M.braidGenerator_commute h).eq

/-- Two generators with entry `3` satisfy `s t s = t s t`. -/
theorem braidGenerator_braid_of_entry_three {i i' : B} (h : M i i' = 3) :
    M.braidGenerator i * M.braidGenerator i' * M.braidGenerator i =
      M.braidGenerator i' * M.braidGenerator i * M.braidGenerator i' :=
  M.braidGenerator_braid h

/-- In the dihedral type with entry `4` the generators satisfy `s t s t = t s t s`. -/
theorem braidGenerator_typeI_four :
    (CoxeterMatrix.I 2).braidGenerator 0 * (CoxeterMatrix.I 2).braidGenerator 1 *
        (CoxeterMatrix.I 2).braidGenerator 0 * (CoxeterMatrix.I 2).braidGenerator 1 =
      (CoxeterMatrix.I 2).braidGenerator 1 * (CoxeterMatrix.I 2).braidGenerator 0 *
        (CoxeterMatrix.I 2).braidGenerator 1 * (CoxeterMatrix.I 2).braidGenerator 0 := by
  have h : CoxeterMatrix.I 2 0 1 = 4 := rfl
  have h' : CoxeterMatrix.I 2 1 0 = 4 := rfl
  have e := (CoxeterMatrix.I 2).braidGenerator_braidWord 0 1
  simp only [CoxeterSystem.braidWord, h, h', CoxeterSystem.alternatingWord,
    List.concat_eq_append, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] at e
  simp only [mul_assoc]
  exact e

/-- In the dihedral type with entry `4` the shorter relation `s t s = t s t` fails: the
alternating words of the braid relation have exactly four letters. -/
theorem braidGenerator_typeI_four_not_braid :
    (CoxeterMatrix.I 2).braidGenerator 0 * (CoxeterMatrix.I 2).braidGenerator 1 *
        (CoxeterMatrix.I 2).braidGenerator 0 ≠
      (CoxeterMatrix.I 2).braidGenerator 1 * (CoxeterMatrix.I 2).braidGenerator 0 *
        (CoxeterMatrix.I 2).braidGenerator 1 := by
  intro h
  have hf : ∀ i i' : Fin 2,
      ((CoxeterSystem.braidWord (CoxeterMatrix.I 2) i i').map
        fun k : Fin 2 => DihedralGroup.sr (k.val : ZMod 4)).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.I 2) i' i).map
        fun k : Fin 2 => DihedralGroup.sr (k.val : ZMod 4)).prod := by
    decide
  have e := congrArg (BraidGroup.lift _ hf) h
  simp only [map_mul, BraidGroup.lift_braidGenerator] at e
  revert e
  decide

/-- In type `A₂` the two generators do not commute. -/
theorem braidGenerator_typeA_two_not_commute :
    (CoxeterMatrix.A 2).braidGenerator 0 * (CoxeterMatrix.A 2).braidGenerator 1 ≠
      (CoxeterMatrix.A 2).braidGenerator 1 * (CoxeterMatrix.A 2).braidGenerator 0 := by
  intro h
  have e := congrArg
    (fun x => SymmetricCoxeter.π 2 (BraidGroup.toCoxeterGroup (CoxeterMatrix.A 2) x)) h
  simp only [map_mul, BraidGroup.toCoxeterGroup_braidGenerator] at e
  have e0 := SymmetricCoxeter.π_simple 2 0
  have e1 := SymmetricCoxeter.π_simple 2 1
  rw [CoxeterMatrix.toCoxeterSystem_simple] at e0 e1
  rw [e0, e1] at e
  revert e
  decide

/-- A generator has infinite order: its `k`-th power is trivial only for `k = 0`. -/
theorem braidGenerator_zpow_eq_one_iff_eq_zero (i : B) (k : ℤ) :
    M.braidGenerator i ^ k = 1 ↔ k = 0 :=
  BraidGroup.braidGenerator_zpow_eq_one_iff M i k

/-- The square of a generator is not trivial: the relation `s² = 1` of the Coxeter group does
not hold in the braid group. -/
theorem braidGenerator_sq_ne_one (i : B) : M.braidGenerator i ^ 2 ≠ 1 := by
  intro h
  have h2 : M.braidGenerator i ^ (2 : ℤ) = 1 := by
    rw [zpow_ofNat]
    exact h
  exact absurd ((BraidGroup.braidGenerator_zpow_eq_one_iff M i 2).mp h2) (by decide)

/-- The generators generate the braid group. -/
theorem braidGenerator_closure_eq_top : Subgroup.closure (Set.range M.braidGenerator) = ⊤ :=
  M.closure_range_braidGenerator

/-- The braid group is the quotient of the free group on the indices by the braid relations,
through the generators: a word in the free group becomes trivial when the generators are put
for its letters exactly when it lies in the normal closure of the set of braid relators. -/
theorem ker_freeGroupLift_braidGenerator :
    (FreeGroup.lift M.braidGenerator).ker = Subgroup.normalClosure M.braidRelationsSet := by
  have h : FreeGroup.lift M.braidGenerator = PresentedGroup.mk M.braidRelationsSet :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [FreeGroup.lift_apply_of]
      rfl
  rw [h]
  exact QuotientGroup.ker_mk' _

/-- The family of generators is onto the braid group from the free group: every element is a
word in the generators and their inverses. -/
theorem freeGroupLift_braidGenerator_surjective :
    Function.Surjective (FreeGroup.lift M.braidGenerator) := by
  have h : FreeGroup.lift M.braidGenerator = PresentedGroup.mk M.braidRelationsSet :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [FreeGroup.lift_apply_of]
      rfl
  rw [h]
  exact QuotientGroup.mk'_surjective _

/-- The length homomorphism: some homomorphism from the braid group to the integers takes the
value `1` on every generator.  The two sides of a braid relation have the same number of
letters. -/
theorem braidGroup_exists_hom_int :
    ∃ ℓ : M.BraidGroup →* Multiplicative ℤ,
      ∀ i, ℓ (M.braidGenerator i) = Multiplicative.ofAdd 1 :=
  ⟨BraidGroup.exponentSum M, BraidGroup.exponentSum_braidGenerator M⟩

/-- The generators of the two indices of type `A₂` are different elements, and neither is the
inverse of the other. -/
theorem braidGenerator_typeA_two_ne :
    (CoxeterMatrix.A 2).braidGenerator 0 ≠ (CoxeterMatrix.A 2).braidGenerator 1 ∧
      (CoxeterMatrix.A 2).braidGenerator 0 ≠ ((CoxeterMatrix.A 2).braidGenerator 1)⁻¹ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := congrArg
      (fun x => SymmetricCoxeter.π 2 (BraidGroup.toCoxeterGroup (CoxeterMatrix.A 2) x)) h
    simp only [BraidGroup.toCoxeterGroup_braidGenerator] at e
    have e0 := SymmetricCoxeter.π_simple 2 0
    have e1 := SymmetricCoxeter.π_simple 2 1
    rw [CoxeterMatrix.toCoxeterSystem_simple] at e0 e1
    rw [e0, e1] at e
    revert e
    decide
  · have e := congrArg (BraidGroup.exponentSum (CoxeterMatrix.A 2)) h
    rw [map_inv, BraidGroup.exponentSum_braidGenerator,
      BraidGroup.exponentSum_braidGenerator] at e
    revert e
    decide

/-- The generators of the infinite dihedral type satisfy no relation: in particular they do
not commute. -/
theorem braidGenerator_infiniteDihedral_not_commute :
    infiniteDihedral.braidGenerator 0 * infiniteDihedral.braidGenerator 1 ≠
      infiniteDihedral.braidGenerator 1 * infiniteDihedral.braidGenerator 0 := by
  intro h
  obtain ⟨e, he⟩ := braidGroup_infiniteDihedral_equiv_freeGroup
  have h' := congrArg e h
  simp only [map_mul, he] at h'
  have h'' := congrArg
    (FreeGroup.lift fun k : Fin 2 => (DihedralGroup.sr (k.val : ZMod 4) : DihedralGroup 4)) h'
  simp only [map_mul, FreeGroup.lift_apply_of] at h''
  revert h''
  decide

end BraidGenerator

section Twin

/-- The relator `CoxeterMatrix.artinRelation` of the module on root data is the braid
relator. -/
theorem artinRelation_eq_braidRelation : M.artinRelation = M.braidRelation :=
  rfl

/-- The group `CoxeterMatrix.ArtinGroup` of the module on root data is the braid group of the
Coxeter matrix. -/
theorem artinGroup_eq_braidGroup : M.ArtinGroup = M.BraidGroup :=
  rfl

end Twin

section BraidRelationsHold

/-- The simple reflections of a Coxeter system satisfy the braid relations. -/
theorem braidRelationsHold_simple {W : Type*} [Group W] (cs : CoxeterSystem M W) :
    M.BraidRelationsHold cs.simple :=
  fun i i' => cs.wordProd_braidWord_eq i i'

/-- For involutions `s`, `r` of a group the braid relation `s r s ⋯ = r s r ⋯` with `m`
letters on each side holds exactly when `(s r) ^ m = 1`: a family of involutions satisfies the
braid relations exactly when it satisfies the relations of the Coxeter group. -/
theorem braidRelationsHold_iff_of_involutive {G : Type*} [Group G] (f : B → G)
    (hf : ∀ i, f i * f i = 1) :
    M.BraidRelationsHold f ↔ ∀ i i', (f i * f i') ^ M i i' = 1 :=
  forall_congr' fun i => forall_congr' fun i' => M.braidWord_prod_eq_iff_of_involutive f hf i i'

/-- Type `A`: the braid relations say that neighbours satisfy `s t s = t s t` and that the
other pairs commute. -/
theorem braidRelationsHold_typeA_iff (n : ℕ) {G : Type*} [Monoid G] (f : Fin n → G) :
    (CoxeterMatrix.A n).BraidRelationsHold f ↔
      (∀ i j : Fin n, i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) ∧
        ∀ i j : Fin n, i.val + 1 < j.val → f i * f j = f j * f i :=
  braidWord_prod_eq_typeA_iff n f

/-- The two transpositions `(0 1)` and `(1 2)` of the symmetric group on three letters satisfy
the braid relations of type `A₂`: `s r s = r s r`. -/
theorem braidRelationsHold_swap_three :
    (CoxeterMatrix.A 2).BraidRelationsHold
      fun i : Fin 2 => (Equiv.swap i.castSucc i.succ : Equiv.Perm (Fin 3)) := by
  unfold BraidRelationsHold
  decide

/-- The adjacent transpositions of the symmetric group on `n + 1` letters satisfy the braid
relations of type `A_n`. -/
theorem braidRelationsHold_swap (n : ℕ) :
    (CoxeterMatrix.A n).BraidRelationsHold
      fun i : Fin n => (Equiv.swap i.castSucc i.succ : Equiv.Perm (Fin (n + 1))) := by
  have h := braidRelationsHold_simple (CoxeterMatrix.A n) (Equiv.Perm.coxeterSystem n)
  have e : (Equiv.Perm.coxeterSystem n).simple =
      fun i : Fin n => (Equiv.swap i.castSucc i.succ : Equiv.Perm (Fin (n + 1))) :=
    funext fun i => Equiv.Perm.coxeterSystem_simple n i
  rw [e] at h
  exact h

/-- Two adjacent reflections of the square satisfy the braid relation of length four,
`s r s r = r s r s`, of the dihedral type with entry `4`. -/
theorem braidRelationsHold_dihedral_four :
    (CoxeterMatrix.I 2).BraidRelationsHold
      fun k : Fin 2 => (DihedralGroup.sr (k.val : ZMod 4) : DihedralGroup 4) := by
  unfold BraidRelationsHold
  decide

/-- The same two reflections of the square do not satisfy the braid relation of length three:
the length of the two words is the entry of the matrix. -/
theorem not_braidRelationsHold_dihedral_four_typeA :
    ¬ (CoxeterMatrix.A 2).BraidRelationsHold
      fun k : Fin 2 => (DihedralGroup.sr (k.val : ZMod 4) : DihedralGroup 4) := by
  unfold BraidRelationsHold
  decide

/-- The free generators do not satisfy the braid relations of type `A₂`. -/
theorem not_braidRelationsHold_freeGroup_of :
    ¬ (CoxeterMatrix.A 2).BraidRelationsHold (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) := by
  intro h
  have e := h 0 1
  rw [← mul_inv_eq_one] at e
  exact braidRelation_typeA_two_ne_one e

/-- With at most one index there is no relation: every family satisfies the braid relations,
whether or not its member is an involution. -/
theorem braidRelationsHold_of_subsingleton [Subsingleton B] {G : Type*} [Monoid G]
    (f : B → G) : M.BraidRelationsHold f := by
  intro i i'
  rw [Subsingleton.elim i' i]

end BraidRelationsHold

end CoxeterMatrix
