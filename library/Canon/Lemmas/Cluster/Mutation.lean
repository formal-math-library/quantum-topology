import Canon.Lemmas.Cluster.MutationFrame

/-!
# Mutation of quantum seeds: existence, uniqueness and involutivity

Every quantum seed has a mutation at every exchangeable index, built from the frame of
`Canon.Lemmas.Cluster.MutationFrame`; the relation `Cluster.QuantumSeed.IsMutation` determines
the mutated seed, and it is symmetric.
-/

namespace Cluster

namespace QuantumSeed

open Matrix

open scoped Pointwise

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The entries of the mutated exchange matrix in the row or in the column of `i`. -/
theorem matrixMutation_apply_of_eq (S : QuantumSeed v F ex) (i : ex) (j : ι) (l : ex)
    (h : j = i ∨ l = i) : matrixMutation (fun j : ex => (j : ι)) S.B i j l = -S.B j l := by
  simp [matrixMutation, h]

/-- The entries of the mutated exchange matrix away from the row and the column of `i`. -/
theorem matrixMutation_apply_of_ne (S : QuantumSeed v F ex) (i : ex) (j : ι) (l : ex)
    (hj : j ≠ i) (hl : l ≠ i) : matrixMutation (fun j : ex => (j : ι)) S.B i j l =
      S.B j l + max (S.B j i) 0 * S.B i l + S.B j i * max (-S.B i l) 0 := by
  simp [matrixMutation, hj, hl, abs_mul_add_mul_abs_ediv_two, add_assoc]

/-- The principal part of the mutated exchange matrix is skew-symmetric. -/
theorem matrixMutation_principal_skew (S : QuantumSeed v F ex) (i j l : ex) :
    matrixMutation (fun j : ex => (j : ι)) S.B i j l =
      -matrixMutation (fun j : ex => (j : ι)) S.B i l j := by
  by_cases h : j = i ∨ l = i
  · rw [S.matrixMutation_apply_of_eq i j l (h.imp (congrArg _) id),
      S.matrixMutation_apply_of_eq i l j (h.symm.imp (congrArg _) id), S.principal_skew j l]
  · rw [not_or] at h
    have hj : (j : ι) ≠ i := fun h' => h.1 (Subtype.ext h')
    have hl : (l : ι) ≠ i := fun h' => h.2 (Subtype.ext h')
    rw [S.matrixMutation_apply_of_ne i j l hj h.2, S.matrixMutation_apply_of_ne i l j hl h.1,
      S.principal_skew l j, S.principal_skew l i, S.principal_skew i j, neg_neg]
    ring

/-- The matrix of the mutation at `i` acts on exponent vectors as the exponent map. -/
theorem mutationE_mulVec (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) :
    mutationE S.B i *ᵥ α = S.mutE i α := by
  funext j
  have key : ∀ l : ι, mutationE S.B i j l * α l =
      (if l = i then (if j = i then -1 else max (S.B j i) 0) * α i else 0) +
        (if j = l then (if j = i then 0 else α j) else 0) := by
    intro l
    by_cases hl : l = i
    · subst hl
      by_cases hj : j = i <;> simp [mutationE, hj]
    · by_cases hjl : j = l
      · subst hjl
        simp [mutationE, hl]
      · simp [mutationE, hl, hjl]
  simp only [mulVec, dotProduct, key, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hj : j = i
  · subst hj
    simp [mutE, S.ePlus_self i]
  · simp [mutE, ePlus, hj, mul_comm, add_comm]

/-- The compatibility matrix of the mutation at `i` gives the old form transported by the
exponent map. -/
theorem dotProduct_mutationE (S : QuantumSeed v F ex) (i : ex) (α β : ι → ℤ) :
    α ⬝ᵥ ((mutationE S.B i)ᵀ * S.Λ * mutationE S.B i) *ᵥ β =
      S.form (S.mutE i α) (S.mutE i β) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, S.mutationE_mulVec, S.mutationE_mulVec]
  rfl

/-- The compatibility matrix of the mutation at `i` is skew-symmetric. -/
theorem mutationE_skew (S : QuantumSeed v F ex) (i : ex) (j l : ι) :
    ((mutationE S.B i)ᵀ * S.Λ * mutationE S.B i) j l =
      -((mutationE S.B i)ᵀ * S.Λ * mutationE S.B i) l j := by
  have hΛ : S.Λᵀ = -S.Λ := by
    ext a b
    exact S.Λ_skew b a
  have h : ((mutationE S.B i)ᵀ * S.Λ * mutationE S.B i)ᵀ =
      -((mutationE S.B i)ᵀ * S.Λ * mutationE S.B i) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΛ]
    simp [Matrix.mul_assoc]
  exact congrFun (congrFun h l) j

/-- The exponent map fixes the vectors that vanish at `i`. -/
theorem mutE_of_eq_zero (S : QuantumSeed v F ex) (i : ex) {α : ι → ℤ} (h : α i = 0) :
    S.mutE i α = α := by
  rw [mutE, h, zero_smul, add_zero, ← h]
  exact Function.update_eq_self _ _

/-- The entry at `i` of the image of a vector under the exponent map. -/
theorem mutE_apply_self (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) :
    S.mutE i α i = -α i := by
  simp [mutE, S.ePlus_self i]

/-- The entries away from `i` of the image of a vector under the exponent map. -/
theorem mutE_apply_of_ne (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) {j : ι} (hj : j ≠ i) :
    S.mutE i α j = α j + α i * max (S.B j i) 0 := by
  simp [mutE, ePlus, hj]

/-- The exponent map sends the column of `l` of the mutated exchange matrix to the old column
of `l` plus a multiple of the column of `i`, and the column of `i` to its opposite. -/
theorem mutE_matrixMutation (S : QuantumSeed v F ex) (i l : ex) :
    S.mutE i (fun m => matrixMutation (fun j : ex => (j : ι)) S.B i m l) =
      if l = i then -S.col i else S.col l + max (-S.B i l) 0 • S.col i := by
  funext j
  by_cases hl : l = i
  · subst hl
    rw [if_pos rfl]
    by_cases hj : j = l
    · subst hj
      simp [S.mutE_apply_self, S.matrixMutation_apply_of_eq, col, S.B_self l]
    · rw [S.mutE_apply_of_ne l _ hj]
      simp [S.matrixMutation_apply_of_eq, col, S.B_self l]
  · rw [if_neg hl]
    by_cases hj : j = i
    · subst hj
      simp [S.mutE_apply_self, S.matrixMutation_apply_of_eq, col, S.B_self i]
    · rw [S.mutE_apply_of_ne i _ hj, S.matrixMutation_apply_of_ne i j l hj hl,
        S.matrixMutation_apply_of_eq i i l (Or.inl rfl)]
      simp only [col, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- The transported form pairs any vector with the column of `l` of the mutated exchange matrix
to its entry at `l` times `D l`, for the same `D` as before the mutation. -/
theorem form_mutE_matrixMutation (S : QuantumSeed v F ex) (i : ex) (D : ι → ℤ)
    (hD : ∀ (α : ι → ℤ) (l : ex), S.form α (S.col l) = α l * D l) (α : ι → ℤ) (l : ex) :
    S.form (S.mutE i α)
      (S.mutE i (fun m => matrixMutation (fun j : ex => (j : ι)) S.B i m l)) = α l * D l := by
  rw [S.mutE_matrixMutation]
  by_cases hl : l = i
  · subst hl
    rw [if_pos rfl, S.form_neg_right, hD, S.mutE_apply_self]
    ring
  · rw [if_neg hl, S.form_add_right, S.form_smul_right, hD, hD, S.mutE_apply_self,
      S.mutE_apply_of_ne i α (fun h => hl (Subtype.ext h))]
    have h1 : S.B i l * D i = S.B i l * D l := by
      have h2 := hD (S.col l) i
      have h3 := hD (S.col i) l
      rw [S.form_skew, h3] at h2
      simp only [col] at h2
      rw [S.principal_skew l i] at h2
      linarith
    have h4 : max (-S.B i l) 0 * D i = max (-S.B i l) 0 * D l := by
      rcases le_total 0 (-S.B i l) with h | h
      · rw [max_eq_left h]
        linarith
      · rw [max_eq_right h]
        simp
    rw [S.principal_skew l i]
    linear_combination (-α i) * h4

/-- The mutation of a quantum seed at an exchangeable index: the mutated exchange matrix, the
compatibility matrix transported by the matrix of Berenstein and Zelevinsky, and the frame
built from the exchange binomial. -/
noncomputable def mutate (S : QuantumSeed v F ex) (i : ex) : QuantumSeed v F ex where
  B := matrixMutation (fun j : ex => (j : ι)) S.B i
  Λ := (mutationE S.B i)ᵀ * S.Λ * mutationE S.B i
  M := S.mutM i
  principal_skew := S.matrixMutation_principal_skew i
  Λ_skew := S.mutationE_skew i
  compatible := by
    obtain ⟨D, hD, hform⟩ := S.exists_form_col
    refine ⟨D, hD, (compatible_iff_form _ _ D).mpr fun α l => ?_⟩
    rw [S.dotProduct_mutationE]
    exact S.form_mutE_matrixMutation i D hform α l
  M_mul := fun α β => by
    rw [S.dotProduct_mutationE]
    exact S.mutM_mul i α β
  M_linearIndependent := S.mutM_linearIndependent i
  M_fractions := S.mutM_fractions i

/-- The constructed seed is a mutation of the given one. -/
theorem isMutation_mutate (S : QuantumSeed v F ex) (i : ex) : S.IsMutation i (S.mutate i) :=
  ⟨rfl, rfl, fun _ h => S.mutM_of_eq_zero i h, S.mutM_single i⟩

/-- Every quantum seed has a mutation at every exchangeable index. -/
theorem exists_isMutation (S : QuantumSeed v F ex) (i : ex) : ∃ S', S.IsMutation i S' :=
  ⟨S.mutate i, S.isMutation_mutate i⟩

/-- The form of a mutated seed is the old form transported by the exponent map. -/
theorem IsMutation.form_eq {S S' : QuantumSeed v F ex} {i : ex} (h : S.IsMutation i S')
    (α β : ι → ℤ) : S'.form α β = S.form (S.mutE i α) (S.mutE i β) := by
  rw [form, h.2.1, S.dotProduct_mutationE]

/-- The toric frame of a mutated seed is the frame built from the exchange binomial. -/
theorem IsMutation.M_eq {S S' : QuantumSeed v F ex} {i : ex} (h : S.IsMutation i S')
    (α : ι → ℤ) : S'.M α = S.mutM i α := by
  have hα : α = Function.update α (i : ι) 0 + α i • (Pi.single (i : ι) 1 : ι → ℤ) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have h0 : Function.update α (i : ι) 0 i = 0 := Function.update_self _ _ _
  have h1 : S.mutE i (Pi.single (i : ι) 1) = S.ePlus i := by
    have h2 : Function.update (Pi.single (i : ι) 1 : ι → ℤ) (i : ι) 0 = 0 := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    simp [mutE, h2]
  conv_lhs => rw [hα]
  rw [S'.M_add, ← S'.M_zpow, h.2.2.1 _ h0, h.2.2.2, S'.form_smul_right, h.form_eq,
    S.mutE_of_eq_zero i h0, h1, mutM]
  rfl

/-- The mutation of a quantum seed at an exchangeable index is unique. -/
theorem IsMutation.unique {S S₁ S₂ : QuantumSeed v F ex} {i : ex} (h₁ : S.IsMutation i S₁)
    (h₂ : S.IsMutation i S₂) : S₁ = S₂ :=
  QuantumSeed.ext (h₁.1.trans h₂.1.symm) (h₁.2.1.trans h₂.2.1.symm)
    (funext fun α => (h₁.M_eq α).trans (h₂.M_eq α).symm)

/-- A mutation of a quantum seed is the constructed one. -/
theorem IsMutation.eq_mutate {S S' : QuantumSeed v F ex} {i : ex} (h : S.IsMutation i S') :
    S' = S.mutate i :=
  h.unique (S.isMutation_mutate i)

/-- Two integer matrices with the same bilinear form are equal. -/
theorem matrix_eq_of_dotProduct_eq {A A' : Matrix ι ι ℤ}
    (h : ∀ α β : ι → ℤ, α ⬝ᵥ A *ᵥ β = α ⬝ᵥ A' *ᵥ β) : A = A' := by
  ext j l
  have h1 := h (Pi.single j 1) (Pi.single l 1)
  simpa using h1

/-- The first exponent vector of the exchange relation of the mutated seed at `i` is the
second one of the old seed. -/
theorem ePlus_mutate (S : QuantumSeed v F ex) (i : ex) : (S.mutate i).ePlus i = S.eMinus i := by
  funext j
  simp [ePlus, eMinus, mutate, S.matrixMutation_apply_of_eq i j i (Or.inr rfl)]

/-- The second exponent vector of the exchange relation of the mutated seed at `i` is the
first one of the old seed. -/
theorem eMinus_mutate (S : QuantumSeed v F ex) (i : ex) : (S.mutate i).eMinus i = S.ePlus i := by
  funext j
  simp [ePlus, eMinus, mutate, S.matrixMutation_apply_of_eq i j i (Or.inr rfl)]

/-- The exponent maps of a seed and of its mutation at `i` compose to the shear along the
column of `i`. -/
theorem mutE_mutE_mutate (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) :
    S.mutE i ((S.mutate i).mutE i α) = α - α i • S.col i := by
  have h1 : (S.mutate i).mutE i α = Function.update α (i : ι) 0 + α i • S.eMinus i := by
    rw [mutE, S.ePlus_mutate]
  funext j
  by_cases hj : j = i
  · subst hj
    rw [S.mutE_apply_self, h1]
    simp [S.eMinus_self i, S.col_self i]
  · rw [S.mutE_apply_of_ne i _ hj, h1]
    have h2 := max_zero_sub_max_neg_zero (S.B j i)
    have e1 : (Function.update α (i : ι) 0 + α i • S.eMinus i) j =
        α j + α i * max (-S.B j i) 0 := by
      simp [eMinus, hj]
    have e2 : (Function.update α (i : ι) 0 + α i • S.eMinus i) i = -α i := by
      simp [S.eMinus_self i]
    rw [e1, e2]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, col]
    linear_combination (-α i) * h2

/-- The shear along the column of `i` preserves the form. -/
theorem form_sub_smul_col (S : QuantumSeed v F ex) (i : ex) (α β : ι → ℤ) :
    S.form (α - α i • S.col i) (β - β i • S.col i) = S.form α β := by
  obtain ⟨D, -, hD⟩ := S.exists_form_col
  rw [S.form_sub_left, S.form_sub_right, S.form_sub_right, S.form_smul_left, S.form_smul_left,
    S.form_smul_right, S.form_smul_right, S.form_self, hD, S.form_skew (S.col i) β, hD]
  ring

/-- The part away from `i` of the first exponent vector of the exchange relation. -/
theorem update_ePlus (S : QuantumSeed v F ex) (i : ex) :
    Function.update (S.ePlus i) (i : ι) 0 = Pi.single (i : ι) 1 + S.ePlus i := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [S.ePlus_self i]
  · simp [hj]

/-- The part away from `i` of the second exponent vector of the exchange relation. -/
theorem update_eMinus (S : QuantumSeed v F ex) (i : ex) :
    Function.update (S.eMinus i) (i : ι) 0 = Pi.single (i : ι) 1 + S.eMinus i := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [S.eMinus_self i]
  · simp [hj]

/-- The old cluster variable at `i` in terms of the mutated frame: the exchange relation read
backwards. -/
theorem M_single_eq_mutM (S : QuantumSeed v F ex) (i : ex) :
    S.M (Pi.single (i : ι) 1) = S.mutM i (S.eMinus i) + S.mutM i (S.ePlus i) := by
  obtain ⟨D, -, hD⟩ := S.exists_form_col
  have hX := S.exch_ne_zero i
  have h1 : S.form (S.ePlus i) (S.eMinus i) = D i := by
    have h2 := hD (S.ePlus i) i
    rw [← S.ePlus_sub_eMinus, S.form_sub_right, S.form_self, S.ePlus_self] at h2
    linarith
  have h3 : S.form (Pi.single (i : ι) 1) (S.ePlus i) -
      S.form (Pi.single (i : ι) 1) (S.eMinus i) = D i := by
    have h2 := hD (Pi.single (i : ι) 1) i
    rw [← S.ePlus_sub_eMinus, S.form_sub_right] at h2
    simpa using h2
  have key : S.M (Pi.single (i : ι) 1) * S.exch i =
      (S.mutM i (S.eMinus i) + S.mutM i (S.ePlus i)) * S.exch i := by
    rw [add_mul, mutM, mutM, S.eMinus_self, S.ePlus_self, smul_mul_assoc, smul_mul_assoc,
      mul_assoc, mul_assoc, zpow_neg_one, inv_mul_cancel₀ hX, mul_one, mul_one, S.update_ePlus,
      S.update_eMinus, exch, mul_add, S.M_mul_M, S.M_mul_M, add_comm]
    congr 2
    · rw [S.form_add_left, S.form_skew (S.eMinus i) (S.ePlus i), h1]
      congr 1
      linarith
    · rw [S.form_add_left, S.form_self]
      congr 1
      ring
  exact mul_right_cancel₀ hX key

/-- Mutation of quantum seeds is symmetric: mutating the mutated seed at the same index gives
the old seed back. -/
theorem IsMutation.symm {S S' : QuantumSeed v F ex} {i : ex} (h : S.IsMutation i S') :
    S'.IsMutation i S := by
  obtain rfl := h.eq_mutate
  refine ⟨(matrixMutation_matrixMutation _ S.B i).symm, ?_,
    fun α hα => (S.mutM_of_eq_zero i hα).symm, ?_⟩
  · refine matrix_eq_of_dotProduct_eq fun α β => ?_
    rw [(S.mutate i).dotProduct_mutationE, (S.isMutation_mutate i).form_eq,
      S.mutE_mutE_mutate, S.mutE_mutE_mutate, S.form_sub_smul_col]
    rfl
  · change S.M _ = (S.mutate i).M ((S.mutate i).ePlus i) + (S.mutate i).M ((S.mutate i).eMinus i)
    rw [S.ePlus_mutate, S.eMinus_mutate]
    exact S.M_single_eq_mutM i

/-- Mutating twice at the same index gives the seed back. -/
theorem mutate_mutate (S : QuantumSeed v F ex) (i : ex) : (S.mutate i).mutate i = S :=
  ((S.isMutation_mutate i).symm.eq_mutate).symm

/-- A toric frame is determined by its compatibility matrix and its values on the basis
vectors. -/
theorem M_eq_of_single {S S' : QuantumSeed v F ex} (hΛ : S.Λ = S'.Λ)
    (h : ∀ l : ι, S.M (Pi.single l 1) = S'.M (Pi.single l 1)) (α : ι → ℤ) :
    S.M α = S'.M α := by
  have hform : ∀ α β : ι → ℤ, S.form α β = S'.form α β := fun α β => by
    rw [form, form, hΛ]
  let G : AddSubgroup (ι → ℤ) :=
    { carrier := {α | S.M α = S'.M α}
      zero_mem' := by
        change S.M 0 = S'.M 0
        rw [S.M_zero, S'.M_zero]
      add_mem' := by
        intro a b ha hb
        change S.M (a + b) = S'.M (a + b)
        rw [S.M_add, S'.M_add, hform, ha, hb]
      neg_mem' := by
        intro a ha
        change S.M (-a) = S'.M (-a)
        rw [S.M_neg, S'.M_neg, ha] }
  have hα : α = ∑ l, α l • (Pi.single l 1 : ι → ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hmem : α ∈ G := by
    rw [hα]
    exact G.sum_mem fun l _ => G.zsmul_mem (h l) _
  exact hmem

/-- The column of `j` of the exchange matrix does not change under the mutation at another
index `i` with vanishing entry at `i`, `j`. -/
theorem mutate_B_of_eq_zero (S : QuantumSeed v F ex) {i j : ex} (hne : j ≠ i)
    (hij : S.B i j = 0) (a : ι) : (S.mutate i).B a j = S.B a j := by
  change matrixMutation _ S.B i a j = S.B a j
  by_cases ha : a = i
  · rw [S.matrixMutation_apply_of_eq i a j (Or.inl ha), ha, hij, neg_zero]
  · rw [S.matrixMutation_apply_of_ne i a j ha hne, hij]
    simp

/-- The exponent maps of the mutations at two indices with vanishing entry commute. -/
theorem mutE_comm (S : QuantumSeed v F ex) {i j : ex} (hne : j ≠ i) (hij : S.B i j = 0)
    (α : ι → ℤ) : S.mutE i (S.mutE j α) = S.mutE j (S.mutE i α) := by
  have hji : S.B j i = 0 := by rw [S.principal_skew, hij, neg_zero]
  have hne' : (j : ι) ≠ i := fun h => hne (Subtype.ext h)
  funext a
  by_cases hai : a = i
  · subst hai
    rw [S.mutE_apply_self, S.mutE_apply_of_ne j _ (Ne.symm hne'),
      S.mutE_apply_of_ne j _ (Ne.symm hne'),
      S.mutE_apply_self, hij]
    simp
  by_cases haj : a = j
  · subst haj
    rw [S.mutE_apply_self, S.mutE_apply_of_ne i _ hne', S.mutE_apply_of_ne i _ hne',
      S.mutE_apply_self, hji]
    simp
  · rw [S.mutE_apply_of_ne i _ hai, S.mutE_apply_of_ne j _ haj, S.mutE_apply_of_ne j _ haj,
      S.mutE_apply_of_ne i _ hai, S.mutE_apply_of_ne j α (Ne.symm hne'),
      S.mutE_apply_of_ne i α hne', hij, hji]
    simp only [max_self, mul_zero, add_zero]
    ring

/-- The row of `j` of the exchange matrix does not change under the mutation at another index
`i` with vanishing entry at `j`, `i`. -/
theorem mutate_B_row_of_eq_zero (S : QuantumSeed v F ex) {i j : ex} (hne : j ≠ i)
    (hji : S.B j i = 0) (l : ex) : (S.mutate i).B j l = S.B j l := by
  have hne' : (j : ι) ≠ i := fun h => hne (Subtype.ext h)
  change matrixMutation _ S.B i j l = S.B j l
  by_cases hl : l = i
  · rw [S.matrixMutation_apply_of_eq i j l (Or.inr hl), hl, hji, neg_zero]
  · rw [S.matrixMutation_apply_of_ne i j l hne' hl, hji]
    simp

/-- The first exponent vector of the exchange relation at `j` does not change under the
mutation at another index `i` with vanishing entry at `i`, `j`. -/
theorem ePlus_mutate_of_eq_zero (S : QuantumSeed v F ex) {i j : ex} (hne : j ≠ i)
    (hij : S.B i j = 0) : (S.mutate i).ePlus j = S.ePlus j := by
  funext a
  simp only [ePlus, S.mutate_B_of_eq_zero hne hij]

/-- The second exponent vector of the exchange relation at `j` does not change under the
mutation at another index `i` with vanishing entry at `i`, `j`. -/
theorem eMinus_mutate_of_eq_zero (S : QuantumSeed v F ex) {i j : ex} (hne : j ≠ i)
    (hij : S.B i j = 0) : (S.mutate i).eMinus j = S.eMinus j := by
  funext a
  simp only [eMinus, S.mutate_B_of_eq_zero hne hij]

/-- The exponent map of the mutation at `j` does not change under the mutation at another index
`i` with vanishing entry at `i`, `j`. -/
theorem mutE_mutate_of_eq_zero (S : QuantumSeed v F ex) {i j : ex} (hne : j ≠ i)
    (hij : S.B i j = 0) (α : ι → ℤ) : (S.mutate i).mutE j α = S.mutE j α := by
  rw [mutE, mutE, S.ePlus_mutate_of_eq_zero hne hij]

/-- The exchange matrix after the mutations at `i` and then at another index `j`, when the
entry at `i`, `j` vanishes: a formula symmetric in the two indices. -/
theorem mutate_mutate_B (S : QuantumSeed v F ex) {i j : ex} (hne : j ≠ i) (hij : S.B i j = 0)
    (a : ι) (l : ex) : ((S.mutate i).mutate j).B a l =
      if a = i ∨ l = i ∨ a = j ∨ l = j then -S.B a l
      else S.B a l + (max (S.B a i) 0 * S.B i l + S.B a i * max (-S.B i l) 0) +
        (max (S.B a j) 0 * S.B j l + S.B a j * max (-S.B j l) 0) := by
  have hji : S.B j i = 0 := by rw [S.principal_skew, hij, neg_zero]
  have hne' : (j : ι) ≠ i := fun h => hne (Subtype.ext h)
  change matrixMutation _ (S.mutate i).B j a l = _
  by_cases hj : a = j ∨ l = j
  · rw [(S.mutate i).matrixMutation_apply_of_eq j a l hj]
    have hc : a = i ∨ l = i ∨ a = j ∨ l = j := by tauto
    rw [if_pos hc]
    rcases hj with rfl | rfl
    · rw [S.mutate_B_row_of_eq_zero hne hji]
    · rw [S.mutate_B_of_eq_zero hne hij]
  · rw [not_or] at hj
    rw [(S.mutate i).matrixMutation_apply_of_ne j a l hj.1 hj.2, S.mutate_B_of_eq_zero hne hij,
      S.mutate_B_row_of_eq_zero hne hji]
    change matrixMutation _ S.B i a l + _ + _ = _
    by_cases hi : a = i ∨ l = i
    · have hc : a = i ∨ l = i ∨ a = j ∨ l = j := by tauto
      rw [if_pos hc, S.matrixMutation_apply_of_eq i a l hi]
      rcases hi with rfl | rfl
      · rw [hij]
        simp
      · rw [hji]
        simp
    · rw [not_or] at hi
      have hc : ¬ (a = i ∨ l = i ∨ a = j ∨ l = j) := by tauto
      rw [if_neg hc, S.matrixMutation_apply_of_ne i a l hi.1 hi.2]
      ring

/-- Mutations at two exchangeable indices commute when the entry of the exchange matrix at
these indices vanishes. -/
theorem mutate_mutate_comm (S : QuantumSeed v F ex) {i j : ex} (hij : S.B i j = 0) :
    (S.mutate i).mutate j = (S.mutate j).mutate i := by
  by_cases hne : j = i
  · rw [hne]
  have hji : S.B j i = 0 := by rw [S.principal_skew, hij, neg_zero]
  have hne' : (j : ι) ≠ i := fun h => hne (Subtype.ext h)
  have hΛ : ((S.mutate i).mutate j).Λ = ((S.mutate j).mutate i).Λ := by
    refine matrix_eq_of_dotProduct_eq fun α β => ?_
    change ((S.mutate i).mutate j).form α β = ((S.mutate j).mutate i).form α β
    rw [((S.mutate i).isMutation_mutate j).form_eq, (S.isMutation_mutate i).form_eq,
      ((S.mutate j).isMutation_mutate i).form_eq, (S.isMutation_mutate j).form_eq,
      S.mutE_mutate_of_eq_zero hne hij, S.mutE_mutate_of_eq_zero hne hij,
      S.mutE_mutate_of_eq_zero (Ne.symm hne) hji, S.mutE_mutate_of_eq_zero (Ne.symm hne) hji,
      S.mutE_comm hne hij α, S.mutE_comm hne hij β]
  have hsingle : ∀ {a b : ι}, a ≠ b → (Pi.single a 1 : ι → ℤ) b = 0 := fun {a b} h =>
    Pi.single_eq_of_ne (Ne.symm h) _
  -- the new variable at one index after both mutations, in either order
  have key : ∀ (T : QuantumSeed v F ex) {i j : ex}, j ≠ i → T.B i j = 0 →
      ((T.mutate i).mutate j).M (Pi.single (i : ι) 1) = T.exch i ∧
      ((T.mutate j).mutate i).M (Pi.single (i : ι) 1) = T.exch i := by
    intro T i j hne hij
    have hji : T.B j i = 0 := by rw [T.principal_skew, hij, neg_zero]
    have hne' : (j : ι) ≠ i := fun h => hne (Subtype.ext h)
    constructor
    · change (T.mutate i).mutM j _ = _
      rw [(T.mutate i).mutM_of_eq_zero j (hsingle (Ne.symm hne'))]
      exact T.mutM_single i
    · change (T.mutate j).mutM i _ = _
      rw [(T.mutate j).mutM_single i, exch, T.ePlus_mutate_of_eq_zero (Ne.symm hne) hji,
        T.eMinus_mutate_of_eq_zero (Ne.symm hne) hji]
      change T.mutM j _ + T.mutM j _ = _
      rw [T.mutM_of_eq_zero j, T.mutM_of_eq_zero j]
      · rfl
      · simp [eMinus, hji, hne']
      · simp [ePlus, hji, hne']
  refine QuantumSeed.ext ?_ hΛ (funext fun α => M_eq_of_single hΛ (fun l => ?_) α)
  · ext a l
    rw [S.mutate_mutate_B hne hij, S.mutate_mutate_B (Ne.symm hne) hji]
    by_cases hc : a = i ∨ l = i ∨ a = j ∨ l = j
    · rw [if_pos hc, if_pos (by tauto)]
    · rw [if_neg hc, if_neg (by tauto)]
      ring
  · by_cases hli : l = i
    · rw [hli, (key S hne hij).1, (key S hne hij).2]
    by_cases hlj : l = j
    · rw [hlj, (key S (Ne.symm hne) hji).1, (key S (Ne.symm hne) hji).2]
    · change (S.mutate i).mutM j _ = (S.mutate j).mutM i _
      rw [(S.mutate i).mutM_of_eq_zero j (hsingle hlj),
        (S.mutate j).mutM_of_eq_zero i (hsingle hli)]
      change S.mutM i _ = S.mutM j _
      rw [S.mutM_of_eq_zero i (hsingle hli), S.mutM_of_eq_zero j (hsingle hlj)]

/-- Mutations at two exchangeable indices commute when the entry of the exchange matrix at
these indices vanishes: the two seeds obtained by mutating at the two indices in the two orders
are equal. -/
theorem IsMutation.comm {S S₁ S₂ S₁₂ S₂₁ : QuantumSeed v F ex} {i j : ex}
    (hij : S.B i j = 0) (h₁ : S.IsMutation i S₁) (h₁₂ : S₁.IsMutation j S₁₂)
    (h₂ : S.IsMutation j S₂) (h₂₁ : S₂.IsMutation i S₂₁) : S₁₂ = S₂₁ := by
  obtain rfl := h₁.eq_mutate
  obtain rfl := h₂.eq_mutate
  rw [h₁₂.eq_mutate, h₂₁.eq_mutate]
  exact S.mutate_mutate_comm hij

/-- The matrix `E` of the opposite sign for the mutation at `i`, which is the matrix `E` of the
opposite exchange matrix, is the matrix `E` of the mutated seed. -/
theorem mutationE_neg (S : QuantumSeed v F ex) (i : ex) :
    mutationE (-S.B) i = mutationE (S.mutate i).B i := by
  ext a l
  have h : (S.mutate i).B a i = -S.B a i := S.matrixMutation_apply_of_eq i a i (Or.inr rfl)
  simp only [mutationE, Matrix.of_apply, Matrix.neg_apply, h]

/-- The compatibility matrix of the mutated seed does not depend on the sign in the matrix `E`
of Berenstein and Zelevinsky: the matrix `E` of the opposite sign, which is the matrix `E` of
the opposite exchange matrix, gives the same matrix. -/
theorem mutationE_neg_transpose_mul_mul (S : QuantumSeed v F ex) (i : ex) :
    (mutationE (-S.B) i)ᵀ * S.Λ * mutationE (-S.B) i =
      (mutationE S.B i)ᵀ * S.Λ * mutationE S.B i := by
  refine matrix_eq_of_dotProduct_eq fun α β => ?_
  have key : ∀ γ : ι → ℤ, S.mutE i γ =
      (S.mutate i).mutE i γ - (S.mutate i).mutE i γ i • S.col i := by
    intro γ
    rw [(S.mutate i).mutE_apply_self, mutE, mutE, S.ePlus_mutate, ← S.ePlus_sub_eMinus]
    funext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [S.dotProduct_mutationE, S.mutationE_neg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, (S.mutate i).mutationE_mulVec,
    (S.mutate i).mutationE_mulVec, key α, key β, S.form_sub_smul_col]
  rfl

omit [Fintype ι] in
/-- The matrix `E` of Berenstein and Zelevinsky is the identity plus a matrix of rank one. -/
theorem mutationE_eq_one_add_vecMulVec (B : Matrix ι ex ℤ) (i : ex) :
    mutationE B i =
      1 + vecMulVec (fun a => if a = (i : ι) then -2 else max (B a i) 0) (Pi.single (i : ι) 1) := by
  ext j l
  by_cases hl : l = i
  · subst hl
    by_cases hj : j = i
    · subst hj
      simp [mutationE, vecMulVec_apply]
    · simp [mutationE, vecMulVec_apply, hj]
  · simp [mutationE, vecMulVec_apply, hl, Matrix.one_apply]

/-- The matrix `E` of Berenstein and Zelevinsky is an involution. -/
theorem mutationE_mul_self (B : Matrix ι ex ℤ) (i : ex) : mutationE B i * mutationE B i = 1 := by
  rw [mutationE_eq_one_add_vecMulVec]
  exact one_add_vecMulVec_mul_self _ _ (by simp)

/-- The formula `B' = E * B * F` of Berenstein and Zelevinsky for the mutated exchange matrix
of a seed, with the matrix `E` that also mutates the compatibility matrix. The matrix `F` is the
identity except in the row of `i`, which holds `-1` on the diagonal and `max (-B i l) 0` in
every other column `l`. -/
theorem matrixMutation_eq_mutationE_mul_mul (S : QuantumSeed v F ex) (i : ex) :
    matrixMutation (fun j : ex => (j : ι)) S.B i = mutationE S.B i * S.B *
      (1 + vecMulVec (Pi.single i 1) fun b => if b = i then -2 else max (-S.B i b) 0) := by
  rw [mutationE_eq_one_add_vecMulVec]
  exact matrixMutation_eq_mul_mul _ S.B i (S.B_self i)

end QuantumSeed

end Cluster
