import Canon.Cluster.ExchangeMatrix.Sanity
import Canon.Cluster.FieldSeed.Sanity
import Canon.Cluster.FieldSeedMutation
import Canon.Lemmas.Cluster.FreeGeneratingSet
import Mathlib.Tactic

/-!
# Tests for mutation equivalence of seeds in a field of rational functions

The mutation of a labelled triple: it exists and is unique in each exchangeable direction, it is
undone by the mutation in the same direction, and it turns a seed into a seed.

Mutation equivalence: it is an equivalence relation, and it keeps the elements of the seed at the
labels that are not exchangeable. With one label the class of a seed `x` consists of the two
seeds `x` and `2 / x`; in the field of rational functions in one indeterminate `t` the seed
`t + 1` is therefore not mutation equivalent to the seed `t`. In type `A₂` five mutations lead
back to the seed, through the five clusters of the pentagon, the last step being a relabelling.
-/

namespace Cluster.SkewSymmetrizableSeed

open ExchangeMatrixSanity

section Labelled

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}

/-! ### The mutation of a labelled triple -/

/-- A triple whose element at the label `k` is not zero has a mutation in the direction `k`: the
new element at `k` is the sum of the two monomials divided by the old one. -/
theorem exists_isMutationAt (k : ex) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) (hk : x k ≠ 0) :
    IsMutationAt k x B
      (Function.update x k ((∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) / x k))
      (matrixMutation (fun j : ex => (j : Fin m)) B k) := by
  refine ⟨fun i hi => Function.update_of_ne hi _ _, ?_, rfl⟩
  rw [Function.update_self, mul_div_cancel₀ _ hk]

/-- The mutation in a given direction is unique. -/
theorem IsMutationAt.unique {k : ex} {x x₁ x₂ : Fin m → F} {B B₁ B₂ : Matrix (Fin m) ex ℤ}
    (hk : x k ≠ 0) (h₁ : IsMutationAt k x B x₁ B₁) (h₂ : IsMutationAt k x B x₂ B₂) :
    x₁ = x₂ ∧ B₁ = B₂ := by
  refine ⟨funext fun i => ?_, h₁.2.2.trans h₂.2.2.symm⟩
  by_cases hi : i = k
  · subst hi
    exact mul_left_cancel₀ hk (h₁.2.1.trans h₂.2.1.symm)
  · rw [h₁.1 i hi, h₂.1 i hi]

/-- Mutation is an involution: when the diagonal entry of the matrix at `k` vanishes, as it does
for a seed, the mutation of the mutated triple in the same direction is the triple itself. -/
theorem IsMutationAt.symm {k : ex} {x x' : Fin m → F} {B B' : Matrix (Fin m) ex ℤ}
    (hB : B k k = 0) (h : IsMutationAt k x B x' B') : IsMutationAt k x' B' x B := by
  obtain ⟨h1, h2, h3⟩ := h
  have hcol : ∀ i, B' i k = -B i k := fun i => by
    rw [h3, matrixMutation_apply_col]
  have hpow : ∀ (c : Fin m → ℕ), c k = 0 → ∏ i, x' i ^ c i = ∏ i, x i ^ c i := by
    intro c hc
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = k
    · rw [hi, hc, pow_zero, pow_zero]
    · rw [h1 i hi]
  refine ⟨fun i hi => (h1 i hi).symm, ?_, ?_⟩
  · simp only [hcol, neg_neg]
    rw [hpow (fun i => (-B i k).toNat) (by simp [hB]), hpow (fun i => (B i k).toNat) (by simp [hB]),
      mul_comm, h2, add_comm]
  · rw [h3, matrixMutation_involutive]

/-- The matrix part of the link: read on the sum of the exchangeable labels and the others, the
matrix mutation is the matrix mutation of the library. -/
theorem matrixMutation_submatrix_sumCompl (k : ex) (B : Matrix (Fin m) ex ℤ) :
    (matrixMutation (fun j : ex => (j : Fin m)) B k).submatrix (Equiv.sumCompl (· ∈ ex)) id =
      (B.submatrix (Equiv.sumCompl (· ∈ ex)) id).mutate k := by
  ext i j
  have hi : Equiv.sumCompl (· ∈ ex) i = (k : Fin m) ↔ i = Sum.inl k := by
    rw [← Equiv.sumCompl_apply_inl (p := (· ∈ ex)) k,
      (Equiv.sumCompl (· ∈ ex)).injective.eq_iff]
  by_cases h : i = Sum.inl k ∨ j = k
  · have h' : Equiv.sumCompl (· ∈ ex) i = (k : Fin m) ∨ j = k := h.imp hi.2 id
    simp only [Matrix.submatrix_apply, id, matrixMutation, Matrix.of_apply, Matrix.mutate, if_pos h,
      if_pos h']
  · have h' : ¬ (Equiv.sumCompl (· ∈ ex) i = (k : Fin m) ∨ j = k) := fun h' => h (h'.imp hi.1 id)
    rw [not_or] at h'
    simp only [Matrix.submatrix_apply, id, Matrix.mutate, Matrix.of_apply, if_neg h,
      Equiv.sumCompl_apply_inl]
    exact matrixMutation_apply_of_ne _ B k _ j h'.1 h'.2

/-- Mutation commutes with relabelling: the mutation in the direction `σ k` of a relabelling by
`σ` of a triple is the relabelling by `σ` of its mutation in the direction `k`. -/
theorem IsMutationAt.relabel {σ : Equiv.Perm (Fin m)} {x x' y : Fin m → F}
    {ey : Finset (Fin m)} {B B' : Matrix (Fin m) ex ℤ} {By : Matrix (Fin m) ey ℤ} {k : ex}
    (hm : IsMutationAt k x B x' B') (r : IsRelabelling σ x ex B y ey By) :
    ∃ (y' : Fin m → F) (By' : Matrix (Fin m) ey ℤ),
      IsMutationAt ⟨σ k, (r.2.1 k).2 k.2⟩ y By y' By' ∧ IsRelabelling σ x' ex B' y' ey By' := by
  obtain ⟨h1, h2, h3⟩ := hm
  obtain ⟨rx, rex, rB⟩ := r
  have hcol : ∀ i, By (σ i) ⟨σ k, (rex k).2 k.2⟩ = B i k := fun i => rB i k _ rfl
  refine ⟨x' ∘ σ.symm, matrixMutation (fun j : ey => (j : Fin m)) By ⟨σ k, (rex k).2 k.2⟩,
    ⟨fun i hi => ?_, ?_, rfl⟩, fun i => by simp, rex, fun i j j' hj => ?_⟩
  · have hi' : σ.symm i ≠ k := fun e => hi (by
      change i = σ k
      rw [← e, Equiv.apply_symm_apply])
    rw [Function.comp_apply, h1 _ hi', ← rx (σ.symm i), Equiv.apply_symm_apply]
  · rw [← Equiv.prod_comp σ, ← Equiv.prod_comp σ fun i => y i ^ (-By i _).toNat]
    simp only [hcol, rx, Function.comp_apply, Equiv.symm_apply_apply]
    exact h2
  · have hj' : j' = ⟨σ k, (rex k).2 k.2⟩ ↔ j = k := by
      rw [Subtype.ext_iff, Subtype.ext_iff, hj]
      exact σ.injective.eq_iff
    rw [h3]
    simp only [matrixMutation, Matrix.of_apply, σ.injective.eq_iff, hj', hcol, rB i j j' hj,
      rB k j j' hj]

/-- The matrix part of a mutation: the column of the direction changes sign. -/
theorem IsMutationAt.apply_col {k : ex} {x x' : Fin m → F} {B B' : Matrix (Fin m) ex ℤ}
    (h : IsMutationAt k x B x' B') (i : Fin m) : B' i k = -B i k := by
  rw [h.2.2, matrixMutation_apply_col]

/-- The exchange relation with an empty column: when the column `k` of the matrix vanishes, both
monomials are `1` and the product of the old and the new element is `2`. -/
theorem IsMutationAt.mul_eq_two {k : ex} {x x' : Fin m → F} {B B' : Matrix (Fin m) ex ℤ}
    (hB : ∀ i, B i k = 0) (h : IsMutationAt k x B x' B') : x k * x' k = 2 := by
  rw [h.2.1]
  simp [hB]
  norm_num

/-- The exchange relation in rank one over the rationals: with the zero matrix, `2` is the
mutation of `1`, and the other elements are kept. -/
theorem isMutationAt_one_two :
    IsMutationAt (F := ℚ) (ex := {0}) ⟨0, by simp⟩ ![1, 5] 0 ![2, 5] 0 := by
  refine ⟨fun i hi => ?_, by simp; norm_num, ?_⟩
  · fin_cases i
    · exact absurd rfl hi
    · rfl
  · ext i j
    simp [matrixMutation]

/-- The same over the rationals with the second label exchangeable: the element at the first
label is kept. -/
theorem isMutationAt_five_one :
    IsMutationAt (F := ℚ) (ex := {1}) ⟨1, by simp⟩ ![5, 1] 0 ![5, 2] 0 := by
  refine ⟨fun i hi => ?_, by simp; norm_num, ?_⟩
  · fin_cases i
    · rfl
    · exact absurd rfl hi
  · ext i j
    simp [matrixMutation]

/-- The matrix of type `A₂`, with both labels exchangeable. -/
def a2 : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  Matrix.of fun i j => !![0, 1; -1, 0] i j

/-- The matrix part of a mutation in type `A₂`: the mutation at the first label changes the sign
of the matrix. -/
theorem IsMutationAt.a2_apply {x x' : Fin 2 → F}
    {B' : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ}
    (h : IsMutationAt ⟨0, Finset.mem_univ _⟩ x a2 x' B') :
    B' 0 ⟨1, Finset.mem_univ _⟩ = -1 ∧ B' 1 ⟨0, Finset.mem_univ _⟩ = 1 := by
  rw [h.2.2]
  constructor <;> simp [matrixMutation, a2]

/-- The exchange relation in type `A₂`: the mutation at the first label replaces `x 0` by
`(x 1 + 1) / x 0`. -/
theorem IsMutationAt.a2_mul {x x' : Fin 2 → F}
    {B' : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ}
    (h : IsMutationAt ⟨0, Finset.mem_univ _⟩ x a2 x' B') :
    x 0 * x' 0 = 1 + x 1 ∧ x' 1 = x 1 := by
  refine ⟨?_, h.1 1 (by decide)⟩
  have := h.2.1
  simpa [a2, Fin.prod_univ_two] using this

/-- A mutation in type `A₂` over the rationals: from the family `(1, 3)` the mutation at the
first label gives `(4, 3)`, as `1 * 4 = 1 + 3`, with the opposite matrix; the family `(2, 3)` is
not the mutation, and the matrix does not stay. -/
theorem isMutationAt_a2_rat :
    IsMutationAt (F := ℚ) ⟨0, Finset.mem_univ _⟩ ![1, 3] a2 ![4, 3] (-a2) ∧
      ¬ IsMutationAt (F := ℚ) ⟨0, Finset.mem_univ _⟩ ![1, 3] a2 ![2, 3] (-a2) ∧
      ¬ IsMutationAt (F := ℚ) ⟨0, Finset.mem_univ _⟩ ![1, 3] a2 ![4, 3] a2 := by
  refine ⟨⟨fun i hi => ?_, ?_, by decide⟩, fun h => ?_, fun h => ?_⟩
  · fin_cases i
    · exact absurd rfl hi
    · rfl
  · simp [a2, Fin.prod_univ_two]
    norm_num
  · have := h.a2_mul.1
    norm_num at this
  · have := h.a2_apply.1
    simp [a2] at this

end Labelled

section Seeds

variable {F : Type*} [Field F] [Algebra ℚ F] {m n : ℕ} {ex : Finset (Fin m)}

/-! ### Mutation of seeds -/

/-- The mutation of a seed is a seed: the new family generates the field, since the old element
at `k` is a quotient of two elements generated by the new family, it is therefore again a
transcendence basis, and the symmetrizer of the old matrix serves for the new one. -/
theorem IsLabelling.of_isMutationAt {k : ex} {x x' : Fin m → F} {B B' : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (hm : IsMutationAt k x B x' B') : IsLabelling n x' ex B' := by
  obtain ⟨h1, h2, h3⟩ := hm
  have hkk : B k k = 0 := h.apply_self_eq_zero k
  have hP : ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat ≠ 0 :=
    h.1.1.prod_pow_add_prod_pow_ne_zero _ _
  have hx'k : x' k ≠ 0 := fun h0 => hP (by rw [← h2, h0, mul_zero])
  have htop : IntermediateField.adjoin ℚ (Set.range x') = ⊤ := by
    rw [eq_top_iff, ← h.2.1, IntermediateField.adjoin_le_iff]
    have hmem : ∀ i, i ≠ (k : Fin m) → x i ∈ IntermediateField.adjoin ℚ (Set.range x') :=
      fun i hi => h1 i hi ▸ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have hprod : ∀ c : Fin m → ℕ, c k = 0 →
        ∏ i, x i ^ c i ∈ IntermediateField.adjoin ℚ (Set.range x') := by
      intro c hc
      refine prod_mem fun i _ => ?_
      by_cases hi : i = k
      · rw [hi, hc, pow_zero]
        exact one_mem _
      · exact pow_mem (hmem i hi) _
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = k
    · have e : x i = (∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) / x' k := by
        rw [hi, eq_div_iff hx'k, h2]
      rw [e]
      exact div_mem (add_mem (hprod _ (by simp [hkk])) (hprod _ (by simp [hkk])))
        (IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩)
    · exact hmem i hi
  obtain ⟨d, hd, hB⟩ := h.2.2.2
  rw [transpose_diagonal_mul_eq_neg_iff] at hB
  refine ⟨h.1.of_adjoin_eq_top_of_finite htop, htop, h.2.2.1, d, hd, ?_⟩
  rw [transpose_diagonal_mul_eq_neg_iff]
  intro i j
  have key := matrixMutation_skewSymmetrizable (principalPart B) d hd hB k i j
  rw [← principalPart_matrixMutation] at key
  rw [h3]
  exact key

/-- Every seed can be mutated in the direction of each of its exchangeable labels, from any
family, set of labels and matrix that give it. -/
theorem exists_isMutation {x : Fin m → F} {B : Matrix (Fin m) ex ℤ} (h : IsLabelling n x ex B)
    (k : ex) :
    ∃ (x' : Fin m → F) (B' : Matrix (Fin m) ex ℤ) (h' : IsLabelling n x' ex B'),
      IsMutationAt k x B x' B' ∧ IsMutation (mk x ex B h) (mk x' ex B' h') := by
  have hm := exists_isMutationAt k x B (h.1.1.ne_zero k)
  exact ⟨_, _, h.of_isMutationAt hm, hm, _, _, _, _, _, h, h.of_isMutationAt hm, k, hm, rfl, rfl⟩

/-- The mutations of a seed are the mutations of any one family, set of labels and matrix that
give it, in the directions of its exchangeable labels. -/
theorem isMutation_mk_iff {x : Fin m → F} {B : Matrix (Fin m) ex ℤ} (h : IsLabelling n x ex B)
    (S' : SkewSymmetrizableSeed F m n) :
    IsMutation (mk x ex B h) S' ↔
      ∃ (k : ex) (x' : Fin m → F) (B' : Matrix (Fin m) ex ℤ) (h' : IsLabelling n x' ex B'),
        IsMutationAt k x B x' B' ∧ S' = mk x' ex B' h' := by
  constructor
  · rintro ⟨y, y', ey, By, By', hy, hy', k, hm, e1, rfl⟩
    obtain ⟨σ, r⟩ := (mk_eq_mk_iff hy h).1 e1.symm
    obtain ⟨x'', B'', hm', r'⟩ := hm.relabel r
    exact ⟨_, x'', B'', h.of_isMutationAt hm', hm', Quot.sound ⟨σ, r'⟩⟩
  · rintro ⟨k, x', B', h', hm, rfl⟩
    exact ⟨x, x', ex, B, B', h, h', k, hm, rfl, rfl⟩

/-- Mutation of seeds is a symmetric relation. -/
theorem IsMutation.symm {S S' : SkewSymmetrizableSeed F m n} (h : IsMutation S S') :
    IsMutation S' S := by
  obtain ⟨x, x', ex, B, B', h, h', k, hm, rfl, rfl⟩ := h
  exact ⟨x', x, ex, B', B, h', h, k, hm.symm (h.apply_self_eq_zero k), rfl, rfl⟩

/-! ### Mutation equivalence -/

/-- A seed is mutation equivalent to itself. -/
theorem MutationEquivalent.refl (S : SkewSymmetrizableSeed F m n) : MutationEquivalent S S :=
  Relation.ReflTransGen.refl

/-- A mutation of a seed is mutation equivalent to it. -/
theorem IsMutation.mutationEquivalent {S S' : SkewSymmetrizableSeed F m n} (h : IsMutation S S') :
    MutationEquivalent S S' :=
  Relation.ReflTransGen.single h

/-- Mutation equivalence is transitive. -/
theorem MutationEquivalent.trans {S S' S'' : SkewSymmetrizableSeed F m n}
    (h : MutationEquivalent S S') (h' : MutationEquivalent S' S'') : MutationEquivalent S S'' :=
  Relation.ReflTransGen.trans h h'

/-- Mutation equivalence is symmetric, since every mutation is undone by a mutation. -/
theorem MutationEquivalent.symm {S S' : SkewSymmetrizableSeed F m n}
    (h : MutationEquivalent S S') : MutationEquivalent S' S := by
  induction h with
  | refl => exact .refl _
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- Mutation equivalence is an equivalence relation on the seeds of a field. -/
theorem mutationEquivalent_equivalence :
    Equivalence (MutationEquivalent : SkewSymmetrizableSeed F m n → _ → Prop) :=
  ⟨MutationEquivalent.refl, MutationEquivalent.symm, MutationEquivalent.trans⟩

/-- The exchange relation generates mutation equivalence: a seed is mutation equivalent to the
seed obtained, for an exchangeable label `k`, by putting the sum of the two monomials of the
column `k` divided by the element at `k` in the place of that element, and mutating the matrix
at `k`. -/
theorem mutationEquivalent_update {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (k : ex) :
    ∃ h' : IsLabelling n
        (Function.update x k ((∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) / x k)) ex
        (matrixMutation (fun j : ex => (j : Fin m)) B k),
      MutationEquivalent (mk x ex B h) (mk _ ex _ h') := by
  have hm := exists_isMutationAt k x B (h.1.1.ne_zero k)
  exact ⟨h.of_isMutationAt hm,
    IsMutation.mutationEquivalent ⟨_, _, _, _, _, h, h.of_isMutationAt hm, k, hm, rfl, rfl⟩⟩

/-- A seed has exactly one mutation in the direction of each of its exchangeable labels, read on
a family, a set of labels and a matrix that give it; the mutation is a seed, mutation equivalent
to the first. -/
theorem existsUnique_isMutationAt_mutationEquivalent {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (k : ex) :
    ∃! p : (Fin m → F) × Matrix (Fin m) ex ℤ, IsMutationAt k x B p.1 p.2 ∧
      ∃ h' : IsLabelling n p.1 ex p.2, MutationEquivalent (mk x ex B h) (mk p.1 ex p.2 h') := by
  have hk : x k ≠ 0 := h.1.1.ne_zero k
  have hm := exists_isMutationAt k x B hk
  refine ⟨(_, _), ⟨hm, h.of_isMutationAt hm,
    IsMutation.mutationEquivalent ⟨_, _, _, _, _, h, h.of_isMutationAt hm, k, hm, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨x', B'⟩ ⟨hm', -⟩
  obtain ⟨rfl, rfl⟩ := hm'.unique hk hm
  rfl

omit [Field F] [Algebra ℚ F] in
/-- A relabelling keeps the set of the elements at the labels that are not exchangeable. -/
theorem IsRelabelling.image_notMem {σ : Equiv.Perm (Fin m)} {x x' : Fin m → F}
    {ex ex' : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ} {B' : Matrix (Fin m) ex' ℤ}
    (r : IsRelabelling σ x ex B x' ex' B') : x '' {i | i ∉ ex} = x' '' {i | i ∉ ex'} := by
  ext z
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨σ i, fun h => hi ((r.2.1 i).1 h), r.1 i⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨σ.symm i, fun h => hi ?_, ?_⟩
    · have := (r.2.1 (σ.symm i)).2 h
      simpa using this
    · have := r.1 (σ.symm i)
      simpa using this.symm

omit [Algebra ℚ F] in
/-- A mutation keeps the elements at the labels that are not exchangeable. -/
theorem IsMutationAt.image_notMem {k : ex} {x x' : Fin m → F} {B B' : Matrix (Fin m) ex ℤ}
    (h : IsMutationAt k x B x' B') : x '' {i | i ∉ ex} = x' '' {i | i ∉ ex} := by
  have key : ∀ i, i ∉ ex → x' i = x i := fun i hi => h.1 i fun e => hi (e ▸ k.2)
  ext z
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, key i hi⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (key i hi).symm⟩

/-- Mutation equivalent seeds share the set of their elements at the labels that are not
exchangeable, whatever families, sets of labels and matrices give them. -/
theorem MutationEquivalent.image_notMem {x x' : Fin m → F} {ex ex' : Finset (Fin m)}
    {B : Matrix (Fin m) ex ℤ} {B' : Matrix (Fin m) ex' ℤ} {h : IsLabelling n x ex B}
    {h' : IsLabelling n x' ex' B'} (e : MutationEquivalent (mk x ex B h) (mk x' ex' B' h')) :
    x '' {i | i ∉ ex} = x' '' {i | i ∉ ex'} := by
  have key : ∀ S S' : SkewSymmetrizableSeed F m n, MutationEquivalent S S' →
      ∀ (x : Fin m → F) (ex : Finset (Fin m)) (B : Matrix (Fin m) ex ℤ) (h : IsLabelling n x ex B)
        (x' : Fin m → F) (ex' : Finset (Fin m)) (B' : Matrix (Fin m) ex' ℤ)
        (h' : IsLabelling n x' ex' B'), S = mk x ex B h → S' = mk x' ex' B' h' →
        x '' {i | i ∉ ex} = x' '' {i | i ∉ ex'} := by
    intro S S' e
    induction e with
    | refl =>
      intro x ex B h x' ex' B' h' e1 e2
      obtain ⟨σ, r⟩ := (mk_eq_mk_iff h h').1 (e1.symm.trans e2)
      exact r.image_notMem
    | tail _ hbc ih =>
      intro x ex B h x' ex' B' h' e1 e2
      obtain ⟨y, y', ey, By, By', hy, hy', k, hm, rfl, e3⟩ := hbc
      rw [ih x ex B h y ey By hy e1 rfl, hm.image_notMem]
      obtain ⟨σ, r⟩ := (mk_eq_mk_iff hy' h').1 (e3.symm.trans e2)
      exact r.image_notMem
  exact key _ _ e _ _ _ _ _ _ _ _ rfl rfl

end Seeds

section RankOne

variable {F : Type*} [Field F] [Algebra ℚ F]

/-! ### Rank one: the class of a seed `x` consists of `x` and `2 / x` -/

/-- With one label, two seeds are equal exactly when their elements are. -/
theorem mk_eq_mk_iff_of_one {x x' : Fin 1 → F} {ex ex' : Finset (Fin 1)}
    {B : Matrix (Fin 1) ex ℤ} {B' : Matrix (Fin 1) ex' ℤ} (h : IsLabelling 1 x ex B)
    (h' : IsLabelling 1 x' ex' B') : mk x ex B h = mk x' ex' B' h' ↔ x 0 = x' 0 := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨σ, r⟩
    rw [← r.1 0, Subsingleton.elim (σ 0) 0]
  · intro e
    have hex : ∀ (ex : Finset (Fin 1)), ex.card = 1 → ∀ j : Fin 1, j ∈ ex := by
      intro ex hc j
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (hc ▸ Nat.one_pos)
      rwa [Subsingleton.elim j a]
    refine ⟨1, fun i => ?_, fun j => ?_, fun i j j' _ => ?_⟩
    · rw [Subsingleton.elim i 0, Equiv.Perm.one_apply, e]
    · simp [hex ex h.2.2.1, hex ex' h'.2.2.1]
    · have e1 := h.apply_self_eq_zero j
      have e2 := h'.apply_self_eq_zero j'
      rw [Subsingleton.elim (j : Fin 1) i] at e1
      rw [Subsingleton.elim (j' : Fin 1) ((1 : Equiv.Perm (Fin 1)) i)] at e2
      rw [e1, e2]

/-- With one label, which is exchangeable, a seed is a mutation of another exactly when the
product of their elements is `2`: both monomials of the exchange relation are empty. -/
theorem isMutation_iff_of_one {x x' : Fin 1 → F} {ex ex' : Finset (Fin 1)}
    {B : Matrix (Fin 1) ex ℤ} {B' : Matrix (Fin 1) ex' ℤ} (h : IsLabelling 1 x ex B)
    (h' : IsLabelling 1 x' ex' B') :
    IsMutation (mk x ex B h) (mk x' ex' B' h') ↔ x 0 * x' 0 = 2 := by
  constructor
  · rintro ⟨y, y', ey, By, By', hy, hy', k, hm, e1, e2⟩
    rw [(mk_eq_mk_iff_of_one h hy).1 e1, (mk_eq_mk_iff_of_one h' hy').1 e2]
    have hcol : ∀ i, By i k = 0 := fun i => by
      rw [Subsingleton.elim i (k : Fin 1)]
      exact hy.apply_self_eq_zero k
    have := hm.mul_eq_two hcol
    rwa [Subsingleton.elim (k : Fin 1) 0] at this
  · intro e
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (h.2.2.1 ▸ Nat.one_pos)
    obtain rfl : a = 0 := Subsingleton.elim _ _
    have hcol : ∀ i, B i ⟨0, ha⟩ = 0 := fun i => by
      rw [Subsingleton.elim i 0]
      exact h.apply_self_eq_zero ⟨0, ha⟩
    have hm : IsMutationAt ⟨0, ha⟩ x B x'
        (matrixMutation (fun j : ex => (j : Fin 1)) B ⟨0, ha⟩) := by
      refine ⟨fun i hi => absurd (Subsingleton.elim i 0) hi, ?_, rfl⟩
      rw [e]
      simp [hcol]
      norm_num
    have h'' := h.of_isMutationAt hm
    have e' : mk x' ex' B' h' = mk x' ex _ h'' := (mk_eq_mk_iff_of_one h' h'').2 rfl
    rw [e']
    exact ⟨x, x', ex, B, _, h, h'', ⟨0, ha⟩, hm, rfl, rfl⟩

/-- With one label, which is exchangeable, the seeds mutation equivalent to the seed `x` are
`x` itself and the seed `2 / x`. -/
theorem mutationEquivalent_iff_of_one {x x' : Fin 1 → F} {ex ex' : Finset (Fin 1)}
    {B : Matrix (Fin 1) ex ℤ} {B' : Matrix (Fin 1) ex' ℤ} (h : IsLabelling 1 x ex B)
    (h' : IsLabelling 1 x' ex' B') :
    MutationEquivalent (mk x ex B h) (mk x' ex' B' h') ↔ x' 0 = x 0 ∨ x 0 * x' 0 = 2 := by
  constructor
  · intro e
    have key : ∀ S' : SkewSymmetrizableSeed F 1 1, MutationEquivalent (mk x ex B h) S' →
        ∀ (x' : Fin 1 → F) (ex' : Finset (Fin 1)) (B' : Matrix (Fin 1) ex' ℤ)
          (h' : IsLabelling 1 x' ex' B'), S' = mk x' ex' B' h' →
          x' 0 = x 0 ∨ x 0 * x' 0 = 2 := by
      intro S' e
      induction e with
      | refl =>
        intro x' ex' B' h' e1
        exact Or.inl ((mk_eq_mk_iff_of_one h h').1 e1).symm
      | tail _ hbc ih =>
        intro x' ex' B' h' e1
        rename_i S'' _ _
        obtain ⟨y, ey, By, hy, rfl⟩ := S''.exists_mk
        rw [e1] at hbc
        have e2 := (isMutation_iff_of_one hy h').1 hbc
        rcases ih y ey By hy rfl with e3 | e3
        · right
          rw [← e3, e2]
        · left
          have hy0 : y 0 ≠ 0 := hy.1.1.ne_zero 0
          apply mul_left_cancel₀ hy0
          rw [e2, mul_comm, e3]
    exact key _ e _ _ _ _ rfl
  · rintro (e | e)
    · rw [(mk_eq_mk_iff_of_one h h').2 e.symm]
      exact .refl _
    · exact ((isMutation_iff_of_one h h').2 e).mutationEquivalent

/-- The seed of the field of rational functions in one indeterminate `t` given by `t`. -/
theorem isLabelling_a1 :
    IsLabelling 1 (indeterminates 1) {0} (0 : Matrix (Fin 1) ({0} : Finset (Fin 1)) ℤ) := by
  have h := (isLabelling_indeterminates_iff (n := 1) ({0} : Finset (Fin 1)) 0).2
    ⟨rfl, 1, fun _ => one_pos, by simp⟩
  convert h
  exact Subsingleton.elim _ _

/-- The family `2 / t` with the zero matrix is the mutation of the family `t`, hence a seed. -/
theorem isMutationAt_a1 :
    IsMutationAt (ex := {0}) ⟨0, by simp⟩ (indeterminates 1) 0
      (fun _ => 2 / indeterminates 1 0) 0 := by
  have ht : indeterminates 1 0 ≠ 0 := isLabelling_a1.1.1.ne_zero 0
  refine ⟨fun i hi => absurd (Subsingleton.elim i 0) hi, ?_, ?_⟩
  · simp only [Matrix.zero_apply, neg_zero, Int.toNat_zero, pow_zero, Finset.prod_const_one]
    field_simp
    norm_num
  · ext i j
    simp [matrixMutation]

/-- The seeds `t` and `2 / t` are mutation equivalent, and they are two seeds. -/
theorem mutationEquivalent_a1 :
    MutationEquivalent (mk _ _ _ isLabelling_a1)
        (mk _ _ _ (isLabelling_a1.of_isMutationAt isMutationAt_a1)) ∧
      mk _ _ _ isLabelling_a1 ≠ mk _ _ _ (isLabelling_a1.of_isMutationAt isMutationAt_a1) := by
  have ht : indeterminates 1 0 ≠ 0 := isLabelling_a1.1.1.ne_zero 0
  refine ⟨(mutationEquivalent_iff_of_one _ _).2 (Or.inr ?_), fun e => ?_⟩
  · field_simp
  · have e1 := (mk_eq_mk_iff_of_one _ _).1 e
    have e2 : indeterminates 1 0 * indeterminates 1 0 = 2 := by
      field_simp at e1
      rw [← e1]
      ring
    have e3 : (MvPolynomial.X 0 * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) = 2 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 1) ℚ)
        (FractionRing (MvPolynomial (Fin 1) ℚ))
      rw [map_mul, map_ofNat]
      exact e2
    have e4 := congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) e3
    simp only [map_mul, MvPolynomial.eval_X, map_ofNat] at e4
    norm_num at e4

/-- The family `t + 1` with the zero matrix is a seed of the field of rational functions in one
indeterminate `t`. -/
theorem isLabelling_a1_add_one :
    IsLabelling 1 (fun _ => indeterminates 1 0 + 1) {0}
      (0 : Matrix (Fin 1) ({0} : Finset (Fin 1)) ℤ) := by
  have htop : IntermediateField.adjoin ℚ
      (Set.range fun _ : Fin 1 => indeterminates 1 0 + 1) = ⊤ := by
    rw [eq_top_iff, ← isLabelling_a1.2.1, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 : indeterminates 1 0 + 1 ∈ IntermediateField.adjoin ℚ
        (Set.range fun _ : Fin 1 => indeterminates 1 0 + 1) :=
      IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have h2 := sub_mem h1 (one_mem _)
    rwa [add_sub_cancel_right] at h2
  exact ⟨isLabelling_a1.1.of_adjoin_eq_top_of_finite htop, htop, rfl, 1, fun _ => one_pos,
    by simp⟩

/-- The seed `t + 1` is not mutation equivalent to the seed `t`: it is neither `t` nor `2 / t`. -/
theorem not_mutationEquivalent_a1_add_one :
    ¬ MutationEquivalent (mk _ _ _ isLabelling_a1) (mk _ _ _ isLabelling_a1_add_one) := by
  rw [mutationEquivalent_iff_of_one]
  rintro (e | e)
  · simp at e
  · have e3 : (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) : MvPolynomial (Fin 1) ℚ) = 2 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 1) ℚ)
        (FractionRing (MvPolynomial (Fin 1) ℚ))
      rw [map_mul, map_add, map_one, map_ofNat]
      exact e
    have e4 := congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) e3
    simp only [map_mul, map_add, map_one, MvPolynomial.eval_X, map_ofNat] at e4
    norm_num at e4

end RankOne

section Pentagon

variable {F : Type*} [Field F]

/-! ### Type `A₂`: five mutations lead back to the seed -/

/-- The mutation at the first label of a triple with the matrix of type `A₂`. -/
theorem isMutationAt_a2_zero (x : Fin 2 → F) (c : F) (hc : x 0 * c = 1 + x 1) :
    IsMutationAt ⟨0, Finset.mem_univ _⟩ x a2 ![c, x 1] (-a2) := by
  refine ⟨fun i hi => ?_, ?_, by decide⟩
  · fin_cases i
    · exact absurd rfl hi
    · rfl
  · simpa [a2, Fin.prod_univ_two] using hc

/-- The mutation at the second label of a triple with the opposite of the matrix of type
`A₂`. -/
theorem isMutationAt_neg_a2_one (x : Fin 2 → F) (c : F) (hc : x 1 * c = 1 + x 0) :
    IsMutationAt ⟨1, Finset.mem_univ _⟩ x (-a2) ![x 0, c] a2 := by
  refine ⟨fun i hi => ?_, ?_, by decide⟩
  · fin_cases i
    · rfl
    · exact absurd rfl hi
  · simpa [a2, Fin.prod_univ_two] using hc

variable [Algebra ℚ F]

/-- The pentagon. From a seed `(x₀, x₁)` with the matrix of type `A₂`, mutations at the first and
the second label in turn give the seeds `((1 + x₁) / x₀, x₁)`,
`((1 + x₁) / x₀, (x₀ + x₁ + 1) / (x₀ x₁))`, `((x₀ + 1) / x₁, (x₀ + x₁ + 1) / (x₀ x₁))` and
`((x₀ + 1) / x₁, x₀)`, and the fifth mutation gives `(x₁, x₀)` with the opposite matrix, which is
the first seed with its two labels exchanged: the same seed. -/
theorem isMutation_pentagon {x : Fin 2 → F} (h : IsLabelling 2 x Finset.univ a2) :
    ∃ (h₁ : IsLabelling 2 ![(1 + x 1) / x 0, x 1] Finset.univ (-a2))
      (h₂ : IsLabelling 2 ![(1 + x 1) / x 0, (x 0 + x 1 + 1) / (x 0 * x 1)] Finset.univ a2)
      (h₃ : IsLabelling 2 ![(x 0 + 1) / x 1, (x 0 + x 1 + 1) / (x 0 * x 1)] Finset.univ (-a2))
      (h₄ : IsLabelling 2 ![(x 0 + 1) / x 1, x 0] Finset.univ a2),
      IsMutation (mk _ _ _ h) (mk _ _ _ h₁) ∧ IsMutation (mk _ _ _ h₁) (mk _ _ _ h₂) ∧
        IsMutation (mk _ _ _ h₂) (mk _ _ _ h₃) ∧ IsMutation (mk _ _ _ h₃) (mk _ _ _ h₄) ∧
        IsMutation (mk _ _ _ h₄) (mk _ _ _ h) := by
  have h0 : x 0 ≠ 0 := h.1.1.ne_zero 0
  have h1 : x 1 ≠ 0 := h.1.1.ne_zero 1
  have m1 : IsMutationAt ⟨0, Finset.mem_univ _⟩ x a2 ![(1 + x 1) / x 0, x 1] (-a2) :=
    isMutationAt_a2_zero x _ (by field_simp)
  have l1 := h.of_isMutationAt m1
  have m2 : IsMutationAt ⟨1, Finset.mem_univ _⟩ ![(1 + x 1) / x 0, x 1] (-a2)
      ![(1 + x 1) / x 0, (x 0 + x 1 + 1) / (x 0 * x 1)] a2 :=
    isMutationAt_neg_a2_one ![(1 + x 1) / x 0, x 1] _ (by simp; field_simp; ring)
  have l2 := l1.of_isMutationAt m2
  have m3 : IsMutationAt ⟨0, Finset.mem_univ _⟩
      ![(1 + x 1) / x 0, (x 0 + x 1 + 1) / (x 0 * x 1)] a2
      ![(x 0 + 1) / x 1, (x 0 + x 1 + 1) / (x 0 * x 1)] (-a2) :=
    isMutationAt_a2_zero ![(1 + x 1) / x 0, (x 0 + x 1 + 1) / (x 0 * x 1)] _
      (by simp; field_simp; ring)
  have l3 := l2.of_isMutationAt m3
  have m4 : IsMutationAt ⟨1, Finset.mem_univ _⟩
      ![(x 0 + 1) / x 1, (x 0 + x 1 + 1) / (x 0 * x 1)] (-a2) ![(x 0 + 1) / x 1, x 0] a2 :=
    isMutationAt_neg_a2_one ![(x 0 + 1) / x 1, (x 0 + x 1 + 1) / (x 0 * x 1)] _
      (by simp; field_simp; ring)
  have l4 := l3.of_isMutationAt m4
  have m5 : IsMutationAt ⟨0, Finset.mem_univ _⟩ ![(x 0 + 1) / x 1, x 0] a2 ![x 1, x 0] (-a2) :=
    isMutationAt_a2_zero ![(x 0 + 1) / x 1, x 0] _ (by simp; field_simp; ring)
  have l5 := l4.of_isMutationAt m5
  have e : mk x Finset.univ a2 h = mk ![x 1, x 0] Finset.univ (-a2) l5 := by
    refine (mk_eq_mk_iff h l5).2 ⟨Equiv.swap 0 1, fun i => ?_, fun j => by simp, ?_⟩
    · fin_cases i <;> simp
    · decide
  exact ⟨l1, l2, l3, l4, ⟨_, _, _, _, _, h, l1, _, m1, rfl, rfl⟩,
    ⟨_, _, _, _, _, l1, l2, _, m2, rfl, rfl⟩, ⟨_, _, _, _, _, l2, l3, _, m3, rfl, rfl⟩,
    ⟨_, _, _, _, _, l3, l4, _, m4, rfl, rfl⟩, ⟨_, _, _, _, _, l4, l5, _, m5, rfl, e⟩⟩

/-- The indeterminates of the field of rational functions in two indeterminates make a seed with
the matrix of type `A₂`, so the pentagon is there. -/
theorem isLabelling_a2_indeterminates : IsLabelling 2 (indeterminates 2) Finset.univ a2 := by
  have h := (isLabelling_indeterminates_iff (n := 2) (Finset.univ : Finset (Fin 2)) a2).2
    ⟨rfl, 1, fun _ => one_pos, by decide⟩
  convert h
  exact Subsingleton.elim _ _

/-- The five seeds of the pentagon are mutation equivalent, and the fifth mutation leads from the
last of them back to the first: in type `A₂` the class of a seed `(x₀, x₁)` holds the seeds with
the clusters `(x₀, x₁)`, `((1 + x₁) / x₀, x₁)`, `((1 + x₁) / x₀, (x₀ + x₁ + 1) / (x₀ x₁))`,
`((x₀ + 1) / x₁, (x₀ + x₁ + 1) / (x₀ x₁))` and `((x₀ + 1) / x₁, x₀)`. -/
theorem mutationEquivalent_pentagon {x : Fin 2 → F} (h : IsLabelling 2 x Finset.univ a2) :
    ∃ (h₁ : IsLabelling 2 ![(1 + x 1) / x 0, x 1] Finset.univ (-a2))
      (h₂ : IsLabelling 2 ![(1 + x 1) / x 0, (x 0 + x 1 + 1) / (x 0 * x 1)] Finset.univ a2)
      (h₃ : IsLabelling 2 ![(x 0 + 1) / x 1, (x 0 + x 1 + 1) / (x 0 * x 1)] Finset.univ (-a2))
      (h₄ : IsLabelling 2 ![(x 0 + 1) / x 1, x 0] Finset.univ a2),
      MutationEquivalent (mk _ _ _ h) (mk _ _ _ h₁) ∧
        MutationEquivalent (mk _ _ _ h) (mk _ _ _ h₂) ∧
        MutationEquivalent (mk _ _ _ h) (mk _ _ _ h₃) ∧
        MutationEquivalent (mk _ _ _ h) (mk _ _ _ h₄) ∧ IsMutation (mk _ _ _ h₄) (mk _ _ _ h) := by
  obtain ⟨h₁, h₂, h₃, h₄, e₁, e₂, e₃, e₄, e₅⟩ := isMutation_pentagon h
  have f₁ := e₁.mutationEquivalent
  have f₂ := f₁.trans e₂.mutationEquivalent
  have f₃ := f₂.trans e₃.mutationEquivalent
  exact ⟨h₁, h₂, h₃, h₄, f₁, f₂, f₃, f₃.trans e₄.mutationEquivalent, e₅⟩

end Pentagon

end Cluster.SkewSymmetrizableSeed
