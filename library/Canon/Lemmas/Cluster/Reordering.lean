import Canon.Lemmas.Cluster.Mutation

/-!
# Reordering of quantum seeds and the normal form of mutation equivalence

Reordering the indices of a quantum seed commutes with mutation. Hence two seeds are mutation
equivalent exactly when the second is a reordering of a seed reached from the first by
mutations alone, and the quantum cluster algebra and the quantum upper cluster algebra can be
computed from the seeds reached by mutations alone.
-/

namespace Cluster

namespace QuantumSeed

open Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- Every seed is its own reordering by the identity. -/
theorem IsReordering.refl (S : QuantumSeed v F ex) : IsReordering 1 S S := by
  refine ⟨fun _ => Iff.rfl, fun j l l' hl => ?_, fun _ _ => rfl, fun _ => rfl⟩
  rw [show l' = l from Subtype.ext hl]
  rfl

/-- The only reordering of a seed by the identity is the seed itself. -/
theorem isReordering_one_iff {S S' : QuantumSeed v F ex} : IsReordering 1 S S' ↔ S' = S := by
  refine ⟨fun h => ?_, fun h => h ▸ IsReordering.refl S⟩
  exact QuantumSeed.ext (Matrix.ext fun j l => h.2.1 j l l rfl) (Matrix.ext h.2.2.1)
    (funext h.2.2.2)

/-- A reordering can be undone by the inverse permutation. -/
theorem IsReordering.symm {σ : Equiv.Perm ι} {S S' : QuantumSeed v F ex}
    (h : IsReordering σ S S') : IsReordering σ⁻¹ S' S := by
  rw [Equiv.Perm.inv_def]
  refine ⟨fun j => ?_, fun j l l' hl => ?_, fun i j => ?_, fun α => ?_⟩
  · have h1 := h.1 (σ.symm j)
    rw [σ.apply_symm_apply] at h1
    exact h1.symm
  · have h1 := h.2.1 (σ.symm j) l' l (by rw [hl, σ.apply_symm_apply])
    rw [σ.apply_symm_apply] at h1
    exact h1.symm
  · rw [← h.2.2.1, σ.apply_symm_apply, σ.apply_symm_apply]
  · rw [h.2.2.2]
    congr 1
    funext j
    simp

/-- Reorderings compose. -/
theorem IsReordering.trans {σ τ : Equiv.Perm ι} {S S' S'' : QuantumSeed v F ex}
    (h : IsReordering σ S S') (h' : IsReordering τ S' S'') : IsReordering (τ * σ) S S'' := by
  refine ⟨fun j => ?_, fun j l l'' hl => ?_, fun i j => ?_, fun α => ?_⟩
  · rw [Equiv.Perm.mul_apply, h'.1, h.1]
  · rw [Equiv.Perm.mul_apply] at hl ⊢
    rw [h'.2.1 (σ j) ⟨σ l, (h.1 l).mpr l.2⟩ l'' hl, h.2.1 j l ⟨σ l, (h.1 l).mpr l.2⟩ rfl]
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h'.2.2.1, h.2.2.1]
  · rw [h'.2.2.2, h.2.2.2]
    rfl

/-- The form of a reordered seed is the form of the seed, for the reordered vectors. -/
theorem IsReordering.form_eq {σ : Equiv.Perm ι} {S S' : QuantumSeed v F ex}
    (h : IsReordering σ S S') (α β : ι → ℤ) : S'.form α β = S.form (α ∘ σ) (β ∘ σ) := by
  simp only [form, dotProduct, mulVec]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ]
  simp only [h.2.2.1, Function.comp_apply]

/-- When `v` is not a root of unity, a seed is determined by its exchange matrix and its toric
frame. -/
theorem eq_of_M_eq (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {S S' : QuantumSeed v F ex}
    (hB : S'.B = S.B) (hM : S'.M = S.M) : S' = S := by
  refine QuantumSeed.ext hB (matrix_eq_of_dotProduct_eq fun α β => sub_eq_zero.1 (hv _ ?_)) hM
  have h1 := S'.M_mul α β
  rw [hM, S.M_mul, Units.smul_def, Units.smul_def] at h1
  rw [zpow_sub, mul_inv_eq_one]
  exact (Units.ext (S.M_linearIndependent.smul_left_injective _ h1)).symm

/-- A reordered seed has the same based quantum torus. -/
theorem IsReordering.torus_eq {σ : Equiv.Perm ι} {S S' : QuantumSeed v F ex}
    (h : IsReordering σ S S') : S'.torus = S.torus := by
  have hrange : Set.range S'.M = Set.range S.M := by
    ext x
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨α ∘ σ, (h.2.2.2 α).symm⟩
    · rintro ⟨α, rfl⟩
      refine ⟨α ∘ σ.symm, ?_⟩
      rw [h.2.2.2]
      congr 1
      funext j
      simp
  refine SetLike.ext fun x => ?_
  change x ∈ Submodule.span k (Set.range S'.M) ↔ x ∈ Submodule.span k (Set.range S.M)
  rw [hrange]

/-- Reordering commutes with mutation: the mutations of a seed and of its reordering, at
corresponding indices, are again reorderings of each other. -/
theorem IsReordering.mutation {σ : Equiv.Perm ι} {S S' S₁ S₁' : QuantumSeed v F ex} {i i' : ex}
    (h : IsReordering σ S S') (hi : (i' : ι) = σ i) (h₁ : S.IsMutation i S₁)
    (h₁' : S'.IsMutation i' S₁') : IsReordering σ S₁ S₁' := by
  obtain rfl := h₁.eq_mutate
  obtain rfl := h₁'.eq_mutate
  have hBi : ∀ j : ι, S'.B (σ j) i' = S.B j i := fun j => h.2.1 j i i' hi
  have hplus : S'.ePlus i' ∘ σ = S.ePlus i := by
    funext j
    simp [ePlus, hBi, hi, Pi.single_apply]
  have hminus : S'.eMinus i' ∘ σ = S.eMinus i := by
    funext j
    simp [eMinus, hBi, hi, Pi.single_apply]
  have hexch : S'.exch i' = S.exch i := by
    rw [exch, exch, h.2.2.2, h.2.2.2, hplus, hminus]
  have hupd : ∀ α : ι → ℤ,
      Function.update α (i' : ι) 0 ∘ σ = Function.update (α ∘ σ) (i : ι) 0 := by
    intro α
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hi]
    · have : σ j ≠ i' := fun h' => hj (σ.injective (h'.trans hi))
      simp [hj, this]
  have hE : (mutationE S'.B i').submatrix σ σ = mutationE S.B i := by
    ext a b
    simp only [mutationE, submatrix_apply, of_apply, hi, hBi, σ.apply_eq_iff_eq]
  refine ⟨h.1, fun j l l' hl => ?_, fun a b => ?_, fun α => ?_⟩
  · change matrixMutation _ S'.B i' (σ j) l' = matrixMutation _ S.B i j l
    by_cases hc : j = i ∨ l = i
    · have hc' : σ j = i' ∨ l' = i' := by
        rcases hc with hc | hc
        · exact Or.inl (by rw [hc, hi])
        · exact Or.inr (Subtype.ext (by rw [hl, hc, hi]))
      rw [S'.matrixMutation_apply_of_eq i' _ _ hc', S.matrixMutation_apply_of_eq i _ _ hc,
        h.2.1 j l l' hl]
    · rw [not_or] at hc
      have hj' : σ j ≠ i' := fun h' => hc.1 (σ.injective (h'.trans hi))
      have hl' : l' ≠ i' := fun h' => hc.2 (Subtype.ext (σ.injective (by rw [← hl, h', hi])))
      rw [S'.matrixMutation_apply_of_ne i' _ _ hj' hl',
        S.matrixMutation_apply_of_ne i _ _ hc.1 hc.2, h.2.1 j l l' hl, hBi, hi, h.2.1 i l l' hl]
  · have hΛ : S'.Λ.submatrix σ σ = S.Λ := Matrix.ext h.2.2.1
    change (((mutationE S'.B i')ᵀ * S'.Λ * mutationE S'.B i').submatrix σ σ) a b =
      ((mutationE S.B i)ᵀ * S.Λ * mutationE S.B i) a b
    rw [← submatrix_mul_equiv _ _ _ σ, ← submatrix_mul_equiv _ _ _ σ, ← transpose_submatrix, hE, hΛ]
  · change S'.mutM i' α = S.mutM i (α ∘ σ)
    rw [mutM, mutM, hexch, h.2.2.2, h.form_eq, hupd, hplus, hi]
    rfl

/-- The seed `S'` is reached from the seed `S` by a finite chain of mutations. -/
def Reachable (S S' : QuantumSeed v F ex) : Prop :=
  Relation.ReflTransGen (fun S₁ S₂ : QuantumSeed v F ex => ∃ i : ex, IsMutation i S₁ S₂) S S'

/-- Every seed is reached from itself. -/
theorem Reachable.refl (S : QuantumSeed v F ex) : Reachable S S :=
  Relation.ReflTransGen.refl

/-- A mutation of a seed is reached from it. -/
theorem IsMutation.reachable {S S' : QuantumSeed v F ex} {i : ex} (h : S.IsMutation i S') :
    Reachable S S' :=
  Relation.ReflTransGen.single ⟨i, h⟩

/-- Chains of mutations compose. -/
theorem Reachable.trans {S S' S'' : QuantumSeed v F ex} (h : Reachable S S')
    (h' : Reachable S' S'') : Reachable S S'' :=
  Relation.ReflTransGen.trans h h'

/-- Chains of mutations can be run backwards. -/
theorem Reachable.symm {S S' : QuantumSeed v F ex} (h : Reachable S S') : Reachable S' S := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    exact Relation.ReflTransGen.head ⟨i, hi.symm⟩ ih

/-- Seeds reached by mutations are mutation equivalent. -/
theorem Reachable.mutationEquiv {S S' : QuantumSeed v F ex} (h : Reachable S S') :
    MutationEquiv S S' := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl hstep))

/-- A chain of mutations can be followed on a reordering of the first seed, ending at a
reordering of the last seed. -/
theorem Reachable.reorder {σ : Equiv.Perm ι} {S S' S₁ : QuantumSeed v F ex}
    (h : IsReordering σ S S') (hr : Reachable S S₁) :
    ∃ S₁', Reachable S' S₁' ∧ IsReordering σ S₁ S₁' := by
  induction hr with
  | refl => exact ⟨S', Relation.ReflTransGen.refl, h⟩
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    obtain ⟨T, hT, hσ⟩ := ih
    refine ⟨T.mutate ⟨σ i, (h.1 i).mpr i.2⟩, hT.trans (T.isMutation_mutate _).reachable, ?_⟩
    exact hσ.mutation rfl hi (T.isMutation_mutate _)

/-- The normal form of mutation equivalence: the second seed is a reordering of a seed reached
from the first by mutations alone. -/
theorem mutationEquiv_iff {S S'' : QuantumSeed v F ex} :
    MutationEquiv S S'' ↔ ∃ (S' : QuantumSeed v F ex) (σ : Equiv.Perm ι),
      Reachable S S' ∧ IsReordering σ S' S'' := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with ⟨i, hi⟩ | ⟨σ, hσ⟩
      · exact ⟨y, 1, hi.reachable, IsReordering.refl y⟩
      · exact ⟨x, σ, Reachable.refl x, hσ⟩
    | refl x => exact ⟨x, 1, Reachable.refl x, IsReordering.refl x⟩
    | symm x y _ ih =>
      obtain ⟨S', σ, hr, hσ⟩ := ih
      obtain ⟨T, hT, hσT⟩ := hr.symm.reorder hσ
      exact ⟨T, σ⁻¹, hT, hσT.symm⟩
    | trans x y z _ _ ih₁ ih₂ =>
      obtain ⟨S₁, σ, hr₁, hσ⟩ := ih₁
      obtain ⟨S₂, τ, hr₂, hτ⟩ := ih₂
      obtain ⟨T, hT, hσT⟩ := hr₂.reorder hσ.symm
      have h1 := hσT.symm
      rw [inv_inv] at h1
      exact ⟨T, τ * σ, hr₁.trans hT, h1.trans hτ⟩
  · rintro ⟨S', σ, hr, hσ⟩
    exact Relation.EqvGen.trans _ _ _ hr.mutationEquiv (Relation.EqvGen.rel _ _ (Or.inr ⟨σ, hσ⟩))

/-- Mutation equivalent seeds have the same quantum cluster algebra. -/
theorem MutationEquiv.clusterAlgebra_eq {S S' : QuantumSeed v F ex} (h : MutationEquiv S S') :
    S.clusterAlgebra = S'.clusterAlgebra := by
  have key : ∀ {S₁ S₂ : QuantumSeed v F ex}, MutationEquiv S₁ S₂ →
      S₂.clusterAlgebra ≤ S₁.clusterAlgebra := by
    intro S₁ S₂ h12
    refine Algebra.adjoin_mono ?_
    rintro x ⟨T, hT, α, hα, rfl⟩
    exact ⟨T, Relation.EqvGen.trans _ _ _ h12 hT, α, hα, rfl⟩
  exact le_antisymm (key (Relation.EqvGen.symm _ _ h)) (key h)

/-- Mutation equivalent seeds have the same quantum upper cluster algebra. -/
theorem MutationEquiv.upperClusterAlgebra_eq {S S' : QuantumSeed v F ex}
    (h : MutationEquiv S S') : S.upperClusterAlgebra = S'.upperClusterAlgebra := by
  have key : ∀ {S₁ S₂ : QuantumSeed v F ex}, MutationEquiv S₁ S₂ →
      S₁.upperClusterAlgebra ≤ S₂.upperClusterAlgebra := by
    intro S₁ S₂ h12
    refine le_iInf fun T => ?_
    exact iInf_le (fun T : {T : QuantumSeed v F ex // MutationEquiv S₁ T} => T.1.torus)
      ⟨T.1, Relation.EqvGen.trans _ _ _ h12 T.2⟩
  exact le_antisymm (key h) (key (Relation.EqvGen.symm _ _ h))

/-- An element lies in the quantum upper cluster algebra exactly when it lies in the based
quantum torus of every seed reached by mutations. -/
theorem mem_upperClusterAlgebra_iff {S : QuantumSeed v F ex} {x : F} :
    x ∈ S.upperClusterAlgebra ↔ ∀ S', Reachable S S' → x ∈ S'.torus := by
  rw [upperClusterAlgebra, Algebra.mem_iInf]
  constructor
  · intro h S' hr
    exact h ⟨S', hr.mutationEquiv⟩
  · rintro h ⟨S'', hS''⟩
    obtain ⟨S', σ, hr, hσ⟩ := mutationEquiv_iff.mp hS''
    rw [hσ.torus_eq]
    exact h S' hr

/-- The quantum cluster algebra is generated by the cluster monomials of the seeds reached by
mutations. -/
theorem clusterAlgebra_eq_adjoin_reachable (S : QuantumSeed v F ex) :
    S.clusterAlgebra = Algebra.adjoin k {x | ∃ S' : QuantumSeed v F ex, Reachable S S' ∧
      ∃ α : ι → ℤ, (∀ i ∈ ex, 0 ≤ α i) ∧ x = S'.M α} := by
  refine le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_mono ?_)
  · rintro x ⟨S'', hS'', α, hα, rfl⟩
    obtain ⟨S', σ, hr, hσ⟩ := mutationEquiv_iff.mp hS''
    exact ⟨S', hr, α ∘ σ, fun i hi => hα (σ i) ((hσ.1 i).mpr hi), hσ.2.2.2 α⟩
  · rintro x ⟨S', hr, α, hα, rfl⟩
    exact ⟨S', hr.mutationEquiv, α, hα, rfl⟩

/-- Mutations do not change the monomials of the vectors supported on the frozen indices. -/
theorem Reachable.M_eq_of_forall_eq_zero {S S' : QuantumSeed v F ex} (h : Reachable S S')
    {α : ι → ℤ} (hα : ∀ i ∈ ex, α i = 0) : S'.M α = S.M α := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    rw [hi.2.2.1 α (hα i i.2), ih]

/-- A monomial lies in every subalgebra that contains the variables at the indices where its
exponent is positive and the inverses of the variables at the indices where it is negative. -/
theorem M_mem_of_single_mem (S : QuantumSeed v F ex) (A : Subalgebra k F) {α : ι → ℤ}
    (hpos : ∀ l, 0 < α l → S.M (Pi.single l 1) ∈ A)
    (hneg : ∀ l, α l < 0 → (S.M (Pi.single l 1))⁻¹ ∈ A) : S.M α ∈ A := by
  classical
  have key : ∀ s : Finset ι, S.M (∑ l ∈ s, α l • (Pi.single l 1 : ι → ℤ)) ∈ A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, S.M_zero]
      exact A.one_mem
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, S.M_add]
      refine A.smul_mem (A.mul_mem ?_ ih) _
      rcases lt_trichotomy (α a) 0 with h | h | h
      · have h1 : α a • (Pi.single a 1 : ι → ℤ) =
            (-α a).toNat • (-Pi.single a 1 : ι → ℤ) := by
          rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]
          simp
        rw [h1, ← S.M_pow, S.M_neg]
        exact A.pow_mem (hneg a h) _
      · rw [h, zero_smul, S.M_zero]
        exact A.one_mem
      · have h1 : α a • (Pi.single a 1 : ι → ℤ) =
            (α a).toNat • (Pi.single a 1 : ι → ℤ) := by
          rw [← natCast_zsmul, Int.toNat_of_nonneg h.le]
        rw [h1, ← S.M_pow]
        exact A.pow_mem (hpos a h) _
  have hα : α = ∑ l, α l • (Pi.single l 1 : ι → ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hα]
  exact key Finset.univ

/-- The quantum cluster algebra is generated by the cluster variables of the mutation equivalent
seeds together with the inverses of the frozen variables. -/
theorem clusterAlgebra_eq_adjoin_clusterVariables (S : QuantumSeed v F ex) :
    S.clusterAlgebra = Algebra.adjoin k
      ({x | ∃ S' : QuantumSeed v F ex, MutationEquiv S S' ∧
          ∃ j : ι, x = S'.M (Pi.single j 1)} ∪
        {x | ∃ j : ι, j ∉ ex ∧ x = (S.M (Pi.single j 1))⁻¹}) := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rw [S.clusterAlgebra_eq_adjoin_reachable]
    refine Algebra.adjoin_le ?_
    rintro x ⟨S', hS', α, hα, rfl⟩
    refine S'.M_mem_of_single_mem _ (fun l _ => ?_) (fun l hl => ?_)
    · exact Algebra.subset_adjoin (Or.inl ⟨S', hS'.mutationEquiv, l, rfl⟩)
    · have hlex : l ∉ ex := fun h => absurd (hα l h) (by omega)
      have h1 : S'.M (Pi.single l 1) = S.M (Pi.single l 1) := by
        refine hS'.M_eq_of_forall_eq_zero fun i hi => ?_
        rw [Pi.single_apply, if_neg]
        rintro rfl
        exact hlex hi
      rw [h1]
      exact Algebra.subset_adjoin (Or.inr ⟨l, hlex, rfl⟩)
  · rintro x (⟨S', hS', j, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine Algebra.subset_adjoin ⟨S', hS', _, fun i _ => ?_, rfl⟩
      rw [Pi.single_apply]
      split_ifs <;> simp
    · rw [← S.M_neg]
      refine Algebra.subset_adjoin ⟨S, Relation.EqvGen.refl S, _, fun i hi => ?_, rfl⟩
      rw [Pi.neg_apply, Pi.single_apply, if_neg]
      · simp
      · rintro rfl
        exact hj hi

/-- The product of a monomial and the monomial of the opposite vector is `1`. -/
theorem M_mul_M_neg (S : QuantumSeed v F ex) (α : ι → ℤ) : S.M α * S.M (-α) = 1 := by
  rw [S.M_neg, mul_inv_cancel₀ (S.M_ne_zero α)]

/-- The product of the monomial of the opposite vector and a monomial is `1`. -/
theorem M_neg_mul_M (S : QuantumSeed v F ex) (α : ι → ℤ) : S.M (-α) * S.M α = 1 := by
  rw [S.M_neg, inv_mul_cancel₀ (S.M_ne_zero α)]

/-- Conjugation by a monomial in the frozen variables maps the algebra generated by the cluster
variables to itself: a frozen variable quasi-commutes with every cluster variable. -/
theorem conj_mem_adjoin_clusterVariables (S : QuantumSeed v F ex) {γ : ι → ℤ}
    (hγ : ∀ i ∈ ex, γ i = 0) {b : F}
    (hb : b ∈ Algebra.adjoin k {y | ∃ S' : QuantumSeed v F ex, MutationEquiv S S' ∧
      ∃ j : ι, y = S'.M (Pi.single j 1)}) :
    S.M γ * b * S.M (-γ) ∈ Algebra.adjoin k {y | ∃ S' : QuantumSeed v F ex,
      MutationEquiv S S' ∧ ∃ j : ι, y = S'.M (Pi.single j 1)} := by
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨S', hS', j, rfl⟩ := hy
    obtain ⟨T, σ, hr, hσ⟩ := mutationEquiv_iff.mp hS'
    have hγ' : ∀ i ∈ ex, (-γ) i = 0 := fun i hi => by rw [Pi.neg_apply, hγ i hi, neg_zero]
    rw [← hr.M_eq_of_forall_eq_zero hγ, ← hr.M_eq_of_forall_eq_zero hγ', hσ.2.2.2,
      T.M_comm, smul_mul_assoc, mul_assoc, T.M_mul_M_neg, mul_one, ← hσ.2.2.2]
    refine Subalgebra.smul_mem _ ?_ _
    exact Algebra.subset_adjoin ⟨S', hS', j, rfl⟩
  | algebraMap r =>
    rw [← Algebra.commutes r (S.M γ), mul_assoc, S.M_mul_M_neg, mul_one]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have h : S.M γ * (x * y) * S.M (-γ) = S.M γ * x * S.M (-γ) * (S.M γ * y * S.M (-γ)) := by
      rw [mul_assoc (S.M γ * x), ← mul_assoc (S.M (-γ)), ← mul_assoc (S.M (-γ)),
        S.M_neg_mul_M, one_mul]
      simp only [mul_assoc]
    rw [h]
    exact Subalgebra.mul_mem _ hx hy

/-- Every element of the quantum cluster algebra is `a⁻¹ * b`, where `a` is a monomial in the
frozen variables with non-negative exponents and `b` is a polynomial in the cluster variables of
the mutation equivalent seeds (Muller, Proposition 7.4). -/
theorem exists_eq_inv_mul_of_mem_clusterAlgebra (S : QuantumSeed v F ex) {x : F}
    (hx : x ∈ S.clusterAlgebra) :
    ∃ α : ι → ℤ, (∀ i ∈ ex, α i = 0) ∧ (∀ i, 0 ≤ α i) ∧
      ∃ b ∈ Algebra.adjoin k {y | ∃ S' : QuantumSeed v F ex, MutationEquiv S S' ∧
        ∃ j : ι, y = S'.M (Pi.single j 1)}, x = (S.M α)⁻¹ * b := by
  have hP : ∀ (S' : QuantumSeed v F ex), Reachable S S' → ∀ β : ι → ℤ,
      (∀ i, 0 ≤ β i) →
      S'.M β ∈ Algebra.adjoin k {y | ∃ S' : QuantumSeed v F ex, MutationEquiv S S' ∧
        ∃ j : ι, y = S'.M (Pi.single j 1)} := by
    intro S' hS' β hβ
    refine S'.M_mem_of_single_mem _ (fun l _ => ?_) (fun l hl => absurd (hβ l) (by omega))
    exact Algebra.subset_adjoin ⟨S', hS'.mutationEquiv, l, rfl⟩
  simp only [← S.M_neg]
  rw [S.clusterAlgebra_eq_adjoin_reachable] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨S', hS', β, hβ, rfl⟩ := hy
    obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ι → ℤ, ∀ l, α₀ l = max (-β l) 0 :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ι → ℤ, ∀ l, β₀ l = max (β l) 0 :=
      ⟨_, fun _ => rfl⟩
    have hα : ∀ i ∈ ex, α₀ i = 0 := fun i hi => by
      have := hβ i hi
      rw [hα₀]
      omega
    have hβ' : β = -α₀ + β₀ := by
      funext l
      rw [Pi.add_apply, Pi.neg_apply, hα₀, hβ₀]
      omega
    have hα' : ∀ i ∈ ex, (-α₀) i = 0 := fun i hi => by rw [Pi.neg_apply, hα i hi, neg_zero]
    refine ⟨α₀, hα, fun i => by rw [hα₀]; exact le_max_right _ _,
      v ^ (-S'.form (-α₀) β₀) • S'.M β₀,
      Subalgebra.smul_mem _ (hP S' hS' _ fun i => by rw [hβ₀]; exact le_max_right _ _) _, ?_⟩
    rw [mul_smul_comm, ← hS'.M_eq_of_forall_eq_zero hα', ← S'.M_add, ← hβ']
  | algebraMap r =>
    refine ⟨0, fun _ _ => rfl, fun _ => le_rfl, algebraMap k F r,
      Subalgebra.algebraMap_mem _ r, ?_⟩
    rw [neg_zero, S.M_zero, one_mul]
  | add x y _ _ hx hy =>
    obtain ⟨α₁, hα₁, hα₁', b₁, hb₁, rfl⟩ := hx
    obtain ⟨α₂, hα₂, hα₂', b₂, hb₂, rfl⟩ := hy
    have h1 : S.M (-α₁) =
        S.M (-(α₁ + α₂)) * (v ^ (-S.form (-(α₁ + α₂)) α₂) • S.M α₂) := by
      rw [mul_smul_comm, ← S.M_add]
      congr 1
      abel
    have h2 : S.M (-α₂) =
        S.M (-(α₁ + α₂)) * (v ^ (-S.form (-(α₁ + α₂)) α₁) • S.M α₁) := by
      rw [mul_smul_comm, ← S.M_add]
      congr 1
      abel
    refine ⟨α₁ + α₂, fun i hi => by rw [Pi.add_apply, hα₁ i hi, hα₂ i hi, add_zero],
      fun i => add_nonneg (hα₁' i) (hα₂' i),
      v ^ (-S.form (-(α₁ + α₂)) α₂) • S.M α₂ * b₁ +
        v ^ (-S.form (-(α₁ + α₂)) α₁) • S.M α₁ * b₂,
      ?_, ?_⟩
    · refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.smul_mem _ ?_ _) hb₁)
        (Subalgebra.mul_mem _ (Subalgebra.smul_mem _ ?_ _) hb₂)
      · exact hP S (Reachable.refl S) α₂ hα₂'
      · exact hP S (Reachable.refl S) α₁ hα₁'
    · rw [mul_add, ← mul_assoc, ← mul_assoc, ← h1, ← h2]
  | mul x y _ _ hx hy =>
    obtain ⟨α₁, hα₁, hα₁', b₁, hb₁, rfl⟩ := hx
    obtain ⟨α₂, hα₂, hα₂', b₂, hb₂, rfl⟩ := hy
    refine ⟨α₁ + α₂, fun i hi => by rw [Pi.add_apply, hα₁ i hi, hα₂ i hi, add_zero],
      fun i => add_nonneg (hα₁' i) (hα₂' i),
      v ^ S.form (-α₁) (-α₂) • (S.M α₂ * b₁ * S.M (-α₂) * b₂),
      Subalgebra.smul_mem _
        (Subalgebra.mul_mem _ (S.conj_mem_adjoin_clusterVariables hα₂ hb₁) hb₂) _, ?_⟩
    have h1 : S.M (-α₁) * b₁ * (S.M (-α₂) * b₂) =
        S.M (-α₁) * S.M (-α₂) * (S.M α₂ * b₁ * S.M (-α₂) * b₂) := by
      rw [mul_assoc (S.M (-α₁)) (S.M (-α₂)), ← mul_assoc (S.M (-α₂)),
        ← mul_assoc (S.M (-α₂)), ← mul_assoc (S.M (-α₂)), S.M_neg_mul_M, one_mul]
      simp only [mul_assoc]
    rw [h1, S.M_mul_M, smul_mul_assoc, mul_smul_comm, neg_add]

omit [Fintype ι] [DecidableEq ι] in
/-- The inverse of a permutation that maps the exchangeable indices to themselves maps the
exchangeable indices to exchangeable indices. -/
theorem symm_mem_of_forall_mem_iff {σ : Equiv.Perm ι} (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex) (l : ex) :
    σ.symm l ∈ ex := by
  have h := hσ (σ.symm l)
  rw [σ.apply_symm_apply] at h
  exact h.mp l.2

/-- The seed with its indices reordered by a permutation that maps the exchangeable indices to
themselves. -/
def reorder (S : QuantumSeed v F ex) (σ : Equiv.Perm ι) (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex) :
    QuantumSeed v F ex where
  B := Matrix.of fun a l => S.B (σ.symm a) ⟨σ.symm l, symm_mem_of_forall_mem_iff hσ l⟩
  Λ := Matrix.of fun a b => S.Λ (σ.symm a) (σ.symm b)
  M := fun α => S.M (α ∘ σ)
  principal_skew := fun i j => S.principal_skew ⟨σ.symm i, symm_mem_of_forall_mem_iff hσ i⟩
    ⟨σ.symm j, symm_mem_of_forall_mem_iff hσ j⟩
  Λ_skew := fun i j => S.Λ_skew _ _
  compatible := by
    obtain ⟨D, hD, hc⟩ := S.compatible
    refine ⟨fun a => D (σ.symm a), fun a => hD _, ?_⟩
    ext a l
    have h1 := congrFun (congrFun hc (σ.symm a)) ⟨σ.symm l, symm_mem_of_forall_mem_iff hσ l⟩
    rw [Matrix.diagonal_mul, Matrix.mul_apply] at h1 ⊢
    rw [← Equiv.sum_comp σ]
    simp only [Equiv.symm_apply_apply, Matrix.of_apply] at h1 ⊢
    rw [h1]
    simp
  M_mul := fun α β => by
    rw [S.M_mul]
    have h : (α ∘ σ) ⬝ᵥ S.Λ *ᵥ (β ∘ σ) =
        α ⬝ᵥ (Matrix.of fun a b => S.Λ (σ.symm a) (σ.symm b)) *ᵥ β := by
      simp only [dotProduct, mulVec, Matrix.of_apply]
      rw [← Equiv.sum_comp σ (fun a => α a * ∑ b, S.Λ (σ.symm a) (σ.symm b) * β b)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp σ (fun b => S.Λ (σ.symm (σ a)) (σ.symm b) * β b)]
      simp
    rw [h]
    rfl
  M_linearIndependent := S.M_linearIndependent.comp (fun α : ι → ℤ => α ∘ σ)
    fun α β h => by
      funext j
      have := congrFun h (σ.symm j)
      simpa using this
  M_fractions := fun x => by
    have hrange : Set.range (fun α : ι → ℤ => S.M (α ∘ σ)) = Set.range S.M := by
      ext y
      constructor
      · rintro ⟨α, rfl⟩
        exact ⟨α ∘ σ, rfl⟩
      · rintro ⟨α, rfl⟩
        refine ⟨α ∘ σ.symm, ?_⟩
        change S.M ((α ∘ σ.symm) ∘ σ) = S.M α
        congr 1
        funext j
        simp
    rw [hrange]
    exact S.M_fractions x

/-- Every seed can be reordered by every permutation that maps the exchangeable indices to
themselves. -/
theorem isReordering_reorder (S : QuantumSeed v F ex) (σ : Equiv.Perm ι)
    (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex) : IsReordering σ S (S.reorder σ hσ) := by
  refine ⟨hσ, fun j l l' hl => ?_, fun i j => ?_, fun α => rfl⟩
  · change S.B (σ.symm (σ j)) ⟨σ.symm l', _⟩ = S.B j l
    have h : (⟨σ.symm l', symm_mem_of_forall_mem_iff hσ l'⟩ : ex) = l :=
      Subtype.ext (by simp [hl])
    rw [h, σ.symm_apply_apply]
  · exact congrArg₂ S.Λ (σ.symm_apply_apply i) (σ.symm_apply_apply j)

/-- A matrix with the entries of the exchange matrix of a seed in the new order is the exchange
matrix of the reordered seed. -/
theorem eq_reorder_B (S : QuantumSeed v F ex) {σ : Equiv.Perm ι} (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex)
    {B : Matrix ι ex ℤ} (hB : ∀ (j : ι) (l l' : ex), (l' : ι) = σ l → B (σ j) l' = S.B j l) :
    B = (S.reorder σ hσ).B := by
  ext a l
  have h1 := hB (σ.symm a) ⟨σ.symm l, symm_mem_of_forall_mem_iff hσ l⟩ l (by simp)
  rw [σ.apply_symm_apply] at h1
  exact h1

/-- A reordering of a seed by a permutation is the reordered seed. -/
theorem IsReordering.eq_reorder {σ : Equiv.Perm ι} {S S' : QuantumSeed v F ex}
    (h : IsReordering σ S S') : S' = S.reorder σ h.1 := by
  refine QuantumSeed.ext (S.eq_reorder_B h.1 h.2.1) (Matrix.ext fun a b => ?_) (funext h.2.2.2)
  have h1 := h.2.2.1 (σ.symm a) (σ.symm b)
  rwa [σ.apply_symm_apply, σ.apply_symm_apply] at h1

/-- The reorderings of a seed by a permutation are the reordered seed alone. -/
theorem eq_reorder_iff {σ : Equiv.Perm ι} (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex)
    {S S' : QuantumSeed v F ex} : S' = S.reorder σ hσ ↔ IsReordering σ S S' :=
  ⟨fun h => h ▸ S.isReordering_reorder σ hσ, fun h => h.eq_reorder⟩

/-- When `v` is not a root of unity, a seed whose exchange matrix and toric frame are those of `S` in
the new order is a reordering of `S`: its compatibility matrix is the reordered one too. -/
theorem isReordering_of_M_eq (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {σ : Equiv.Perm ι}
    {S S' : QuantumSeed v F ex} (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex)
    (hB : ∀ (j : ι) (l l' : ex), (l' : ι) = σ l → S'.B (σ j) l' = S.B j l)
    (hM : ∀ α : ι → ℤ, S'.M α = S.M (α ∘ σ)) : IsReordering σ S S' :=
  (eq_reorder_iff hσ).1 (eq_of_M_eq hv (S.eq_reorder_B hσ hB) (funext hM))

end QuantumSeed

end Cluster
