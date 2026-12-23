import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.TensorCoherence

universe u v w x

open scoped TensorProduct

namespace Algebra

section ParityInvolution

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- `σ a = a` for even `a`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityAlgHom_of_mem_zero {a : A} (ha : a ∈ 𝒜 0) : parityAlgHom 𝒜 a = a := by
  rw [parityAlgHom_of_mem 𝒜 ha, if_pos rfl]

/-- `σ a = −a` for odd `a`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityAlgHom_of_mem_one {a : A} (ha : a ∈ 𝒜 1) : parityAlgHom 𝒜 a = -a := by
  rw [parityAlgHom_of_mem 𝒜 ha, if_neg (by decide)]

/--
See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityAlgHom_mem {i : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) : parityAlgHom 𝒜 a ∈ 𝒜 i := by
  rw [parityAlgHom_of_mem 𝒜 ha]
  split_ifs
  · exact ha
  · exact neg_mem ha

/--
See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityAlgHom_parityAlgHom (a : A) : parityAlgHom 𝒜 (parityAlgHom 𝒜 a) = a := by
  have h0 : (GradedAlgebra.proj 𝒜 0 a : A) ∈ 𝒜 0 := SetLike.coe_mem _
  have h1 : (GradedAlgebra.proj 𝒜 1 a : A) ∈ 𝒜 1 := SetLike.coe_mem _
  conv_lhs => rw [← SuperOpposite.proj_zero_add_proj_one 𝒜 a]
  rw [map_add, parityAlgHom_of_mem_zero 𝒜 h0, parityAlgHom_of_mem_one 𝒜 h1, map_add, map_neg,
    parityAlgHom_of_mem_zero 𝒜 h0, parityAlgHom_of_mem_one 𝒜 h1, neg_neg]
  exact SuperOpposite.proj_zero_add_proj_one 𝒜 a

end ParityInvolution

end Algebra

namespace GradedTensorProduct

section OneTmul

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B]
  (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- `includeRight b = 1 ⊗ b` has the degree of `b` (over any commutative ring `k`).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem includeRight_mem_tensorGrading {j : ZMod 2} {b : B} (hb : b ∈ ℬ j) :
    includeRight 𝒜 ℬ b ∈ TenfoldWay.tensorGrading 𝒜 ℬ j := by
  have h := tmul_mem_tensorGrading 𝒜 ℬ (SetLike.GradedOne.one_mem (A := 𝒜)) hb
  rwa [zero_add] at h

/--
See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityAlgHom_one_tmul (b : B) :
    Algebra.parityAlgHom (TenfoldWay.tensorGrading 𝒜 ℬ) ((1 : A) ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) =
      (1 : A) ᵍ⊗ₜ[k] Algebra.parityAlgHom ℬ b := by
  have e : ∀ (j : ZMod 2) (c : B), c ∈ ℬ j →
      Algebra.parityAlgHom (TenfoldWay.tensorGrading 𝒜 ℬ) (includeRight 𝒜 ℬ c) =
        includeRight 𝒜 ℬ (Algebra.parityAlgHom ℬ c) := by
    intro j c hc
    have hc' := includeRight_mem_tensorGrading 𝒜 ℬ hc
    rw [Algebra.parityAlgHom_of_mem _ hc', Algebra.parityAlgHom_of_mem ℬ hc]
    split_ifs
    · rfl
    · rw [map_neg]
  have h0 : (GradedAlgebra.proj ℬ 0 b : B) ∈ ℬ 0 := SetLike.coe_mem _
  have h1 : (GradedAlgebra.proj ℬ 1 b : B) ∈ ℬ 1 := SetLike.coe_mem _
  change Algebra.parityAlgHom (TenfoldWay.tensorGrading 𝒜 ℬ) (includeRight 𝒜 ℬ b) =
    includeRight 𝒜 ℬ (Algebra.parityAlgHom ℬ b)
  rw [← Algebra.SuperOpposite.proj_zero_add_proj_one ℬ b, map_add, map_add, e 0 _ h0, e 1 _ h1,
    map_add, map_add]

end OneTmul

end GradedTensorProduct

namespace Matrix

section GradedTensorMatrix

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B]
  (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {n : Type x} [Fintype n] [DecidableEq n] (ε : n → ZMod 2)

/-- The Koszul rule between `Mat_ε(A)` (carried into `Mat_n(A ⊗̂ B)` entrywise by `a ↦ a ⊗ 1`)
and `b ↦ diag(σ^{ε p}(1 ⊗ b))`: for `M` of parity `i` and `b ∈ ℬ j`, the two commute up to
`(−1)^{ji}`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem mapMatrix_includeLeft_mul_twistDiag ⦃i j : ZMod 2⦄ (M : parityGrading 𝒜 ε i)
    (b : ℬ j) :
    (GradedTensorProduct.includeLeft 𝒜 ℬ).mapMatrix (M : Matrix n n A) *
        ((twistDiag (TenfoldWay.tensorGrading 𝒜 ℬ) ε).comp
          (GradedTensorProduct.includeRight 𝒜 ℬ)) (b : B) =
      (-1 : ℤˣ) ^ (j * i) • (((twistDiag (TenfoldWay.tensorGrading 𝒜 ℬ) ε).comp
          (GradedTensorProduct.includeRight 𝒜 ℬ)) (b : B) *
        (GradedTensorProduct.includeLeft 𝒜 ℬ).mapMatrix (M : Matrix n n A)) := by
  have hb : ((1 : A) ᵍ⊗ₜ[k] (b : B) : 𝒜 ᵍ⊗[k] ℬ) ∈ TenfoldWay.tensorGrading 𝒜 ℬ j :=
    GradedTensorProduct.includeRight_mem_tensorGrading 𝒜 ℬ b.2
  have ht := twistDiag_of_mem (TenfoldWay.tensorGrading 𝒜 ℬ) ε hb
  change _ * twistDiag (TenfoldWay.tensorGrading 𝒜 ℬ) ε ((1 : A) ᵍ⊗ₜ[k] (b : B)) =
    _ • (twistDiag (TenfoldWay.tensorGrading 𝒜 ℬ) ε ((1 : A) ᵍ⊗ₜ[k] (b : B)) * _)
  rw [ht]
  ext p q
  rw [smul_apply, mul_diagonal, diagonal_mul]
  change ((M : Matrix n n A) p q ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ) * _ =
    _ • (_ * ((M : Matrix n n A) p q ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ))
  have key := GradedTensorProduct.tmul_one_mul_one_tmul_eq_smul 𝒜 ℬ (M.2 p q) b.2
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  generalize ((M : Matrix n n A) p q ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ) = y at key ⊢
  generalize ((1 : A) ᵍ⊗ₜ[k] (b : B) : 𝒜 ᵍ⊗[k] ℬ) = z at key ⊢
  generalize ε p = e₁ at key ⊢
  generalize ε q = e₂ at key ⊢
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i <;>
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j <;>
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) e₁ <;>
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) e₂ <;>
    simp_all [uzpow_zero, uzpow_one]

/-- The algebra map `Mat_ε(A) ⊗̂ B → Mat_n(A ⊗̂ B)`, `M ⊗ b ↦ (M ⊗ 1) · diag(σ^{ε p}(1 ⊗ b))`,
built by `GradedTensorProduct.lift`; its entry `(p, q)` on `M ⊗ b` is `M_pq ⊗ σ^{ε q} b`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def gradedTensorToMatrix :
    (parityGrading 𝒜 ε ᵍ⊗[k] ℬ) →ₐ[k] Matrix n n (𝒜 ᵍ⊗[k] ℬ) :=
  GradedTensorProduct.lift _ ℬ (GradedTensorProduct.includeLeft 𝒜 ℬ).mapMatrix
    ((twistDiag (TenfoldWay.tensorGrading 𝒜 ℬ) ε).comp (GradedTensorProduct.includeRight 𝒜 ℬ))
    (mapMatrix_includeLeft_mul_twistDiag 𝒜 ℬ ε)

/-- The entries of `gradedTensorToMatrix (M ⊗ b)`: `M_pq ⊗ b` for `ε q = 0`, `M_pq ⊗ σ b`
otherwise.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem gradedTensorToMatrix_tmul (M : Matrix n n A) (b : B) (p q : n) :
    gradedTensorToMatrix 𝒜 ℬ ε (M ᵍ⊗ₜ[k] b) p q =
      M p q ᵍ⊗ₜ[k] (if ε q = 0 then b else Algebra.parityAlgHom ℬ b) := by
  change ((GradedTensorProduct.includeLeft 𝒜 ℬ).mapMatrix M * diagonal fun p =>
    (if ε p = 0 then AlgHom.id k (𝒜 ᵍ⊗[k] ℬ)
      else Algebra.parityAlgHom (TenfoldWay.tensorGrading 𝒜 ℬ)) ((1 : A) ᵍ⊗ₜ[k] b)) p q = _
  rw [mul_diagonal]
  change (M p q ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ) * _ = _
  by_cases h : ε q = 0
  · rw [if_pos h, if_pos h, AlgHom.id_apply, GradedTensorProduct.tmul_one_mul_one_tmul]
  · rw [if_neg h, if_neg h, GradedTensorProduct.parityAlgHom_one_tmul,
      GradedTensorProduct.tmul_one_mul_one_tmul]

/-- The inverse of `gradedTensorToMatrix`, as a linear map: a matrix whose entry `(p, q)` is
`a ⊗ b` goes to `E_pq(a) ⊗ σ^{ε q} b`, summed over the entries.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def matrixToGradedTensor :
    Matrix n n (𝒜 ᵍ⊗[k] ℬ) →ₗ[k] (parityGrading 𝒜 ε ᵍ⊗[k] ℬ) :=
  ∑ p : n, ∑ q : n,
    (GradedTensorProduct.of k (parityGrading 𝒜 ε) ℬ).toLinearMap ∘ₗ
      TensorProduct.map (singleLinearMap k p q)
        (if ε q = 0 then LinearMap.id else (Algebra.parityAlgHom ℬ).toLinearMap) ∘ₗ
      (GradedTensorProduct.of k 𝒜 ℬ).symm.toLinearMap ∘ₗ entryLinearMap k (𝒜 ᵍ⊗[k] ℬ) p q

omit [Fintype n] [DecidableEq n] in
/-- The twist of the entry `(p, q)` as a value: `b` for `ε q = 0`, `σ b` otherwise.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem twist_apply (q : n) (b : B) :
    (if ε q = 0 then LinearMap.id else (Algebra.parityAlgHom ℬ).toLinearMap) b =
      if ε q = 0 then b else Algebra.parityAlgHom ℬ b := by
  split_ifs <;> rfl

/-- `matrixToGradedTensor (E_pq(a ⊗ b)) = E_pq(a) ⊗ σ^{ε q} b`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem matrixToGradedTensor_single_tmul (p q : n) (a : A) (b : B) :
    matrixToGradedTensor 𝒜 ℬ ε (single p q (a ᵍ⊗ₜ[k] b)) =
      single p q a ᵍ⊗ₜ[k] (if ε q = 0 then b else Algebra.parityAlgHom ℬ b) := by
  rw [matrixToGradedTensor, LinearMap.sum_apply, Finset.sum_eq_single p, LinearMap.sum_apply,
    Finset.sum_eq_single q]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, entryLinearMap_apply,
      single_apply_same]
    change GradedTensorProduct.of k (parityGrading 𝒜 ε) ℬ
      (single p q a ⊗ₜ[k] (if ε q = 0 then LinearMap.id
        else (Algebra.parityAlgHom ℬ).toLinearMap) b) = _
    rw [twist_apply]
  · intro q' _ hq'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, entryLinearMap_apply,
      single_apply_of_ne _ _ _ _ _ (fun h => hq' h.2.symm), map_zero, map_zero, map_zero]
  · intro h; exact absurd (Finset.mem_univ q) h
  · intro p' _ hp'
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, entryLinearMap_apply,
      single_apply_of_ne _ _ _ _ _ (fun h => hp' h.1.symm), map_zero, map_zero, map_zero]
  · intro h; exact absurd (Finset.mem_univ p) h

omit [Fintype n] [DecidableEq n] in
/-- The twist of an entry is an involution.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem twist_twist (q : n) (b : B) :
    (if ε q = 0 then (if ε q = 0 then b else Algebra.parityAlgHom ℬ b)
      else Algebra.parityAlgHom ℬ (if ε q = 0 then b else Algebra.parityAlgHom ℬ b)) = b := by
  by_cases h : ε q = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Algebra.parityAlgHom_parityAlgHom]

/-- `matrixToGradedTensor` is a left inverse of `gradedTensorToMatrix`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem matrixToGradedTensor_gradedTensorToMatrix (z : parityGrading 𝒜 ε ᵍ⊗[k] ℬ) :
    matrixToGradedTensor 𝒜 ℬ ε (gradedTensorToMatrix 𝒜 ℬ ε z) = z := by
  obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k (parityGrading 𝒜 ε) ℬ).surjective z
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | tmul M b =>
    change matrixToGradedTensor 𝒜 ℬ ε (gradedTensorToMatrix 𝒜 ℬ ε (M ᵍ⊗ₜ[k] b)) = M ᵍ⊗ₜ[k] b
    have hM : gradedTensorToMatrix 𝒜 ℬ ε (M ᵍ⊗ₜ[k] b) =
        ∑ p : n, ∑ q : n, single p q
          (M p q ᵍ⊗ₜ[k] (if ε q = 0 then b else Algebra.parityAlgHom ℬ b)) := by
      conv_lhs => rw [matrix_eq_sum_single (gradedTensorToMatrix 𝒜 ℬ ε (M ᵍ⊗ₜ[k] b))]
      simp only [gradedTensorToMatrix_tmul]
    rw [hM, map_sum]
    simp only [map_sum, matrixToGradedTensor_single_tmul, twist_twist]
    conv_rhs => rw [matrix_eq_sum_single M]
    simp only [GradedTensorProduct.tmul, TensorProduct.sum_tmul, map_sum]

/-- `matrixToGradedTensor` is a right inverse of `gradedTensorToMatrix`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem gradedTensorToMatrix_matrixToGradedTensor (N : Matrix n n (𝒜 ᵍ⊗[k] ℬ)) :
    gradedTensorToMatrix 𝒜 ℬ ε (matrixToGradedTensor 𝒜 ℬ ε N) = N := by
  induction N using Matrix.induction_on' with
  | h_zero => rw [map_zero, map_zero]
  | h_add N N' h h' => rw [map_add, map_add, h, h']
  | h_std_basis p q x =>
    obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k 𝒜 ℬ).surjective x
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, single_zero, map_zero, map_zero]
    | add s t hs ht => rw [map_add, single_add, map_add, map_add, hs, ht]
    | tmul a b =>
      change gradedTensorToMatrix 𝒜 ℬ ε (matrixToGradedTensor 𝒜 ℬ ε (single p q (a ᵍ⊗ₜ[k] b))) =
        single p q (a ᵍ⊗ₜ[k] b)
      rw [matrixToGradedTensor_single_tmul]
      ext p' q'
      rw [gradedTensorToMatrix_tmul]
      by_cases h : p = p' ∧ q = q'
      · obtain ⟨rfl, rfl⟩ := h
        rw [single_apply_same, single_apply_same, twist_twist]
      · rw [single_apply_of_ne _ _ _ _ _ h, single_apply_of_ne _ _ _ _ _ h,
          GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero]

/-- *`Mat_ε(A) ⊗̂ B ≅ Mat_ε(A ⊗̂ B)`*: the algebra isomorphism `gradedTensorToMatrix`,
`M ⊗ b ↦ (M_pq ⊗ σ^{ε q} b)_{pq}` (graded: `gradedTensorEquiv_mem`).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def gradedTensorEquiv :
    (parityGrading 𝒜 ε ᵍ⊗[k] ℬ) ≃ₐ[k] Matrix n n (𝒜 ᵍ⊗[k] ℬ) :=
  AlgEquiv.ofBijective (gradedTensorToMatrix 𝒜 ℬ ε)
    ⟨Function.LeftInverse.injective (matrixToGradedTensor_gradedTensorToMatrix 𝒜 ℬ ε),
      Function.RightInverse.surjective (gradedTensorToMatrix_matrixToGradedTensor 𝒜 ℬ ε)⟩

/-- `gradedTensorEquiv` is `gradedTensorToMatrix`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem gradedTensorEquiv_apply (z : parityGrading 𝒜 ε ᵍ⊗[k] ℬ) :
    gradedTensorEquiv 𝒜 ℬ ε z = gradedTensorToMatrix 𝒜 ℬ ε z :=
  rfl

/-- `gradedTensorToMatrix` carries degree `d` of the tensor grading of `Mat_ε(A) ⊗̂ B` into
parity `d` of `Mat_ε(A ⊗̂ B)`: `M_pq ⊗ σ^{ε q} b` has degree `(|M| + ε p + ε q) + |b|`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem gradedTensorToMatrix_mem {d : ZMod 2} {z : parityGrading 𝒜 ε ᵍ⊗[k] ℬ}
    (hz : z ∈ TenfoldWay.tensorGrading (parityGrading 𝒜 ε) ℬ d) :
    gradedTensorToMatrix 𝒜 ℬ ε z ∈ parityGrading (TenfoldWay.tensorGrading 𝒜 ℬ) ε d := by
  refine GradedTensorProduct.tensorGrading_induction (parityGrading 𝒜 ε) ℬ
    (motive := fun z =>
      gradedTensorToMatrix 𝒜 ℬ ε z ∈ parityGrading (TenfoldWay.tensorGrading 𝒜 ℬ) ε d) hz
    (fun j M b hM hb => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun z z' h h' => by rw [map_add]; exact add_mem h h')
  refine (mem_parityGrading (TenfoldWay.tensorGrading 𝒜 ℬ) ε).mpr fun p q => ?_
  rw [gradedTensorToMatrix_tmul, show d + ε p + ε q = (j + ε p + ε q) + (d - j) by ring]
  refine GradedTensorProduct.tmul_mem_tensorGrading 𝒜 ℬ (hM p q) ?_
  split_ifs
  · exact hb
  · exact Algebra.parityAlgHom_mem ℬ hb

/-- `gradedTensorEquiv` is graded, in the form of `GradedTensorProduct.symm_mem`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem gradedTensorEquiv_mem :
    ∀ d, ∀ z ∈ TenfoldWay.tensorGrading (parityGrading 𝒜 ε) ℬ d,
      gradedTensorEquiv 𝒜 ℬ ε z ∈ parityGrading (TenfoldWay.tensorGrading 𝒜 ℬ) ε d :=
  fun _ _ hz => gradedTensorToMatrix_mem 𝒜 ℬ ε hz

end GradedTensorMatrix

end Matrix

namespace FermionicTopologicalOrder

variable {k : Type u} [Field k]

/-- Super Brauer equivalence is carried across graded algebra isomorphisms on either side:
`A ≅ A₀ ∼ B₀ ≅ B` gives `A ∼ B` (entrywise `AlgEquiv.mapMatrix`).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem IsSuperBrauerEquivalent.of_algEquiv_of_algEquiv
    {A A₀ B₀ B : FermionicTopologicalOrder.{u, v} k}
    (f : A.carrier ≃ₐ[k] A₀.carrier) (hf : ∀ i, ∀ a ∈ A.grading i, f a ∈ A₀.grading i)
    (h : A₀.IsSuperBrauerEquivalent B₀)
    (g : B₀.carrier ≃ₐ[k] B.carrier) (hg : ∀ i, ∀ b ∈ B₀.grading i, g b ∈ B.grading i) :
    A.IsSuperBrauerEquivalent B := by
  obtain ⟨n, m, ε, δ, e, hn, hm, he⟩ := h
  exact ⟨n, m, ε, δ, f.mapMatrix.trans (e.trans g.mapMatrix), hn, hm, fun d M hM i j =>
    hg _ _ (he d (f.mapMatrix M) (fun p q => hf _ _ (hM p q)) i j)⟩

/-- *Compatibility of `⊗̂` with super Brauer equivalence in the left factor*: `A ∼ A'` gives
`A ⊗̂ B ∼ A' ⊗̂ B`, by `Mat_ε(A ⊗̂ B) ≅ Mat_ε(A) ⊗̂ B ≅ Mat_δ(A') ⊗̂ B ≅ Mat_δ(A' ⊗̂ B)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem IsSuperBrauerEquivalent.gradedTensor_left {A A' : FermionicTopologicalOrder.{u, v} k}
    (h : A.IsSuperBrauerEquivalent A') (B : FermionicTopologicalOrder.{u, v} k) :
    (A.gradedTensor B).IsSuperBrauerEquivalent (A'.gradedTensor B) := by
  obtain ⟨n, m, ε, δ, e, hn, hm, he⟩ := isSuperBrauerEquivalent_iff.mp h
  refine isSuperBrauerEquivalent_iff.mpr ⟨n, m, ε, δ,
    (Matrix.gradedTensorEquiv A.grading B.grading ε).symm.trans
      ((GradedTensorProduct.congr _ B.grading _ B.grading e AlgEquiv.refl he
        (fun _ _ h => h)).trans (Matrix.gradedTensorEquiv A'.grading B.grading δ)),
    hn, hm, fun d M hM => ?_⟩
  change M ∈ Matrix.parityGrading (TenfoldWay.tensorGrading A.grading B.grading) ε d at hM
  exact Matrix.gradedTensorEquiv_mem A'.grading B.grading δ d _
    (GradedTensorProduct.congr_mem _ _ _ _ e AlgEquiv.refl he (fun _ _ h => h)
      (GradedTensorProduct.symm_mem _ _ (Matrix.gradedTensorEquiv A.grading B.grading ε)
        (Matrix.gradedTensorEquiv_mem A.grading B.grading ε) d M hM))

/-- *Compatibility of `⊗̂` with super Brauer equivalence in the right factor*: `B ∼ B'` gives
`A ⊗̂ B ∼ A ⊗̂ B'`, from the left factor and the braiding `A ⊗̂ B ≅ B ⊗̂ A`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem IsSuperBrauerEquivalent.gradedTensor_right (A : FermionicTopologicalOrder.{u, v} k)
    {B B' : FermionicTopologicalOrder.{u, v} k} (h : B.IsSuperBrauerEquivalent B') :
    (A.gradedTensor B).IsSuperBrauerEquivalent (A.gradedTensor B') := by
  obtain ⟨f, hf⟩ := exists_gradedTensor_comm A B
  obtain ⟨g, hg⟩ := exists_gradedTensor_comm B' A
  exact IsSuperBrauerEquivalent.of_algEquiv_of_algEquiv f hf (h.gradedTensor_left A) g hg

end FermionicTopologicalOrder

namespace Module.End

section ParityGrading

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- The *parity grading* of `End_k(A)`: degree `i` holds the `k`-linear maps carrying `𝒜 j`
into `𝒜 (i + j)` for every `j`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
def parityGrading (i : ZMod 2) : Submodule k (Module.End k A) where
  carrier := {f | ∀ j, ∀ a ∈ 𝒜 j, f a ∈ 𝒜 (i + j)}
  add_mem' hf hg j a ha := add_mem (hf j a ha) (hg j a ha)
  zero_mem' _ _ _ := Submodule.zero_mem _
  smul_mem' r _ hf j a ha := Submodule.smul_mem _ r (hf j a ha)

omit [GradedAlgebra 𝒜] in
/-- Membership in the parity grading of `End_k(A)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem mem_parityGrading {i : ZMod 2} {f : Module.End k A} :
    f ∈ parityGrading 𝒜 i ↔ ∀ j, ∀ a ∈ 𝒜 j, f a ∈ 𝒜 (i + j) :=
  Iff.rfl

/-- The projection of `End_k(A)` onto parity `i`: `f ↦ π_i f π_0 + π_{i+1} f π_1`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def parityProj (i : ZMod 2) : Module.End k A →ₗ[k] Module.End k A where
  toFun f := GradedAlgebra.proj 𝒜 i ∘ₗ f ∘ₗ GradedAlgebra.proj 𝒜 0 +
    GradedAlgebra.proj 𝒜 (i + 1) ∘ₗ f ∘ₗ GradedAlgebra.proj 𝒜 1
  map_add' f g := by
    ext x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    abel
  map_smul' r f := by
    ext x
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, map_smul,
      RingHom.id_apply, smul_add]

/-- On `a ∈ 𝒜 j`, `parityProj i f a` is the component of `f a` of degree `i + j`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityProj_apply_of_mem (i : ZMod 2) (f : Module.End k A) {j : ZMod 2} {a : A}
    (ha : a ∈ 𝒜 j) : parityProj 𝒜 i f a = GradedAlgebra.proj 𝒜 (i + j) (f a) := by
  change GradedAlgebra.proj 𝒜 i (f (GradedAlgebra.proj 𝒜 0 a)) +
    GradedAlgebra.proj 𝒜 (i + 1) (f (GradedAlgebra.proj 𝒜 1 a)) = _
  rw [Algebra.SuperOpposite.proj_of_mem 𝒜 ha, Algebra.SuperOpposite.proj_of_mem 𝒜 ha]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · rw [if_pos rfl, if_neg (by decide), map_zero, map_zero, add_zero, add_zero]
  · rw [if_neg (by decide), if_pos rfl, map_zero, map_zero, zero_add]

/-- `parityProj i f` has parity `i`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityProj_mem (i : ZMod 2) (f : Module.End k A) :
    parityProj 𝒜 i f ∈ parityGrading 𝒜 i := fun _ _ ha => by
  rw [parityProj_apply_of_mem 𝒜 i f ha]
  exact SetLike.coe_mem _

/-- The two parity projections of `f` add up to `f`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem sum_parityProj (f : Module.End k A) : ∑ d, parityProj 𝒜 d f = f := by
  refine DirectSum.decompose_lhom_ext 𝒜 fun j => LinearMap.ext fun a => ?_
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply]
  refine (Fin.sum_univ_two (fun c : ZMod 2 => parityProj 𝒜 c f (a : A))).trans ?_
  change parityProj 𝒜 0 f (a : A) + parityProj 𝒜 1 f (a : A) = f a
  rw [parityProj_apply_of_mem 𝒜 0 f a.2, parityProj_apply_of_mem 𝒜 1 f a.2]
  obtain ⟨a, ha⟩ := a
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · rw [add_zero, add_zero]
    exact Algebra.SuperOpposite.proj_zero_add_proj_one 𝒜 (f a)
  · rw [zero_add, show (1 + 1 : ZMod 2) = 0 by decide, add_comm]
    exact Algebra.SuperOpposite.proj_zero_add_proj_one 𝒜 (f a)

/-- On a map of parity `d`, `parityProj d'` is the identity for `d' = d` and `0` otherwise.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityProj_of_mem {d d' : ZMod 2} {f : Module.End k A} (hf : f ∈ parityGrading 𝒜 d) :
    parityProj 𝒜 d' f = if d' = d then f else 0 := by
  refine DirectSum.decompose_lhom_ext 𝒜 fun j => LinearMap.ext fun a => ?_
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  rw [parityProj_apply_of_mem 𝒜 d' f a.2, Algebra.SuperOpposite.proj_of_mem 𝒜 (hf j a a.2)]
  by_cases h : d' = d
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg (fun h' => h (by simpa only [add_left_inj] using h')), if_neg h,
      LinearMap.zero_apply]

/-- The parity grading of `End_k(A)` is multiplicative (composition adds parities) and the
identity is even.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
instance parityGrading.gradedMonoid : SetLike.GradedMonoid (parityGrading 𝒜) where
  one_mem j a ha := by rw [zero_add]; exact ha
  mul_mem d d' f g hf hg j a ha := by
    rw [add_assoc]
    exact hf _ _ (hg j a ha)

/-- `End_k(A)` with the parity grading is a superalgebra (`GradedAlgebra`), the decomposition
given by the projections `parityProj`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable instance parityGrading.gradedAlgebra : GradedAlgebra (parityGrading 𝒜) :=
  { (inferInstance : SetLike.GradedMonoid (parityGrading 𝒜)),
    DirectSum.Decomposition.ofLinearMap _
      (∑ d, DirectSum.lof k (ZMod 2) (fun d => parityGrading 𝒜 d) d ∘ₗ
        LinearMap.codRestrict _ (parityProj 𝒜 d) (parityProj_mem 𝒜 d))
      (LinearMap.ext fun f => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, DirectSum.lof_eq_of,
          DirectSum.coeLinearMap_of, LinearMap.codRestrict_apply, LinearMap.id_apply]
        exact sum_parityProj 𝒜 f)
      (DirectSum.linearMap_ext _ fun d => LinearMap.ext fun f => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, DirectSum.lof_eq_of,
          DirectSum.coeLinearMap_of, LinearMap.id_apply]
        rw [Finset.sum_eq_single d (fun d' _ hd' => by
          convert map_zero (DirectSum.of (fun d => parityGrading 𝒜 d) d')
          exact Subtype.ext (by
            rw [LinearMap.codRestrict_apply, parityProj_of_mem 𝒜 f.2, if_neg hd']; rfl))
          (by simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff])]
        congr 1
        exact Subtype.ext (by
          rw [LinearMap.codRestrict_apply, parityProj_of_mem 𝒜 f.2, if_pos rfl])) with }

/-- The *signed right multiplication* of a superalgebra on itself: `b ↦ (x ↦ x b₀ + σ(x) b₁)`,
i.e.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def superMulRight : A →ₗ[k] Module.End k A where
  toFun b := LinearMap.mulRight k (GradedAlgebra.proj 𝒜 0 b) +
    LinearMap.mulRight k (GradedAlgebra.proj 𝒜 1 b) ∘ₗ (Algebra.parityAlgHom 𝒜).toLinearMap
  map_add' b c := by
    ext x
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      mul_add]
    abel
  map_smul' r b := by
    ext x
    simp only [map_smul, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.smul_apply, RingHom.id_apply, mul_smul_comm, smul_add]

/-- On homogeneous `b`: `superMulRight b x = x b` for `b` even, `σ(x) b` for `b` odd.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem superMulRight_of_mem {j : ZMod 2} {b : A} (hb : b ∈ 𝒜 j) (x : A) :
    superMulRight 𝒜 b x = if j = 0 then x * b else Algebra.parityAlgHom 𝒜 x * b := by
  change x * GradedAlgebra.proj 𝒜 0 b + Algebra.parityAlgHom 𝒜 x * GradedAlgebra.proj 𝒜 1 b = _
  rw [Algebra.SuperOpposite.proj_of_mem 𝒜 hb, Algebra.SuperOpposite.proj_of_mem 𝒜 hb]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · rw [if_pos rfl, if_neg (by decide), if_pos rfl, mul_zero, add_zero]
  · rw [if_neg (by decide), if_pos rfl, if_neg (by decide), mul_zero, zero_add]

/-- `superMulRight` is multiplicative for the super-opposite product on homogeneous elements.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem superMulRight_superMul_of_mem {i j : ZMod 2} {b c : A} (hb : b ∈ 𝒜 i) (hc : c ∈ 𝒜 j) :
    superMulRight 𝒜 (Algebra.superMul 𝒜 b c) = superMulRight 𝒜 b * superMulRight 𝒜 c := by
  have hcb := SetLike.GradedMul.mul_mem hc hb
  rw [Algebra.SuperOpposite.superMul_of_mem 𝒜 hb hc, map_smul]
  ext x
  rw [LinearMap.smul_apply, Module.End.mul_apply, superMulRight_of_mem 𝒜 hcb,
    superMulRight_of_mem 𝒜 hc, superMulRight_of_mem 𝒜 hb]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i <;>
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · simp [mul_assoc]
  · simp [mul_assoc]
  · simp (config := { decide := true }) [mul_assoc, map_mul,
      Algebra.parityAlgHom_of_mem_zero 𝒜 hc]
  · simp (config := { decide := true }) [mul_assoc, map_mul,
      Algebra.parityAlgHom_of_mem_one 𝒜 hc, Algebra.parityAlgHom_parityAlgHom]

/-- `superMulRight` is multiplicative for the super-opposite product.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem superMulRight_superMul (b c : A) :
    superMulRight 𝒜 (Algebra.superMul 𝒜 b c) = superMulRight 𝒜 b * superMulRight 𝒜 c := by
  have hb0 : (GradedAlgebra.proj 𝒜 0 b : A) ∈ 𝒜 0 := SetLike.coe_mem _
  have hb1 : (GradedAlgebra.proj 𝒜 1 b : A) ∈ 𝒜 1 := SetLike.coe_mem _
  have hc0 : (GradedAlgebra.proj 𝒜 0 c : A) ∈ 𝒜 0 := SetLike.coe_mem _
  have hc1 : (GradedAlgebra.proj 𝒜 1 c : A) ∈ 𝒜 1 := SetLike.coe_mem _
  rw [← Algebra.SuperOpposite.proj_zero_add_proj_one 𝒜 b,
    ← Algebra.SuperOpposite.proj_zero_add_proj_one 𝒜 c]
  rw [Algebra.add_superMul, Algebra.superMul_add, Algebra.superMul_add, map_add, map_add,
    map_add, map_add, map_add, add_mul, mul_add, mul_add,
    superMulRight_superMul_of_mem 𝒜 hb0 hc0, superMulRight_superMul_of_mem 𝒜 hb0 hc1,
    superMulRight_superMul_of_mem 𝒜 hb1 hc0, superMulRight_superMul_of_mem 𝒜 hb1 hc1]

/-- The signed right multiplication as an algebra map `Aˢᵒᵖ → End_k(A)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def superMulRightAlgHom : Algebra.SuperOpposite 𝒜 →ₐ[k] Module.End k A :=
  AlgHom.ofLinearMap
    (superMulRight 𝒜 ∘ₗ (Algebra.SuperOpposite.toSuperOpposite 𝒜).symm.toLinearMap)
    (by
      ext x
      change superMulRight 𝒜 (1 : A) x = x
      rw [superMulRight_of_mem 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜)), if_pos rfl, mul_one])
    (fun b c => superMulRight_superMul 𝒜 b c)

/-- The Koszul rule between left multiplication and the signed right multiplication: for
`a ∈ 𝒜 i`, `b ∈ 𝒜 j`, `L_a ∘ R^s_b = (−1)^{ji} R^s_b ∘ L_a`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem lmul_mul_superMulRightAlgHom ⦃i j : ZMod 2⦄ (a : 𝒜 i)
    (b : Algebra.SuperOpposite.grading 𝒜 j) :
    Algebra.lmul k A (a : A) * superMulRightAlgHom 𝒜 (b : Algebra.SuperOpposite 𝒜) =
      (-1 : ℤˣ) ^ (j * i) •
        (superMulRightAlgHom 𝒜 (b : Algebra.SuperOpposite 𝒜) * Algebra.lmul k A (a : A)) := by
  have hb : (Algebra.SuperOpposite.toSuperOpposite 𝒜).symm (b : Algebra.SuperOpposite 𝒜) ∈
      𝒜 j := b.2
  ext x
  change (a : A) * superMulRight 𝒜
      ((Algebra.SuperOpposite.toSuperOpposite 𝒜).symm (b : Algebra.SuperOpposite 𝒜)) x =
    ((-1 : ℤˣ) ^ (j * i) • (superMulRightAlgHom 𝒜 (b : Algebra.SuperOpposite 𝒜) *
      Algebra.lmul k A (a : A))) x
  rw [Units.smul_def, LinearMap.smul_apply, Module.End.mul_apply]
  change _ = _ • superMulRight 𝒜
    ((Algebra.SuperOpposite.toSuperOpposite 𝒜).symm (b : Algebra.SuperOpposite 𝒜)) ((a : A) * x)
  rw [superMulRight_of_mem 𝒜 hb, superMulRight_of_mem 𝒜 hb]
  have ha := a.2
  generalize (a : A) = a' at ha ⊢
  generalize (Algebra.SuperOpposite.toSuperOpposite 𝒜).symm (b : Algebra.SuperOpposite 𝒜) = b'
    at hb ⊢
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i <;>
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · simp [mul_assoc]
  · simp [mul_assoc, Algebra.parityAlgHom_of_mem_zero 𝒜 ha]
  · simp [mul_assoc]
  · simp [mul_assoc, Algebra.parityAlgHom_of_mem_one 𝒜 ha]

end ParityGrading

end Module.End

namespace GradedTensorProduct

section EndMap

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- The algebra map `A ⊗̂ Aˢᵒᵖ → End_k(A)`, `a ⊗ b ↦ (x ↦ (−1)^{|b||x|} a x b)`, built by
`GradedTensorProduct.lift` from left multiplication and the signed right multiplication: the
map of `A ⊗̂ Aˢᵒᵖ ≅ End_k(A)`, bijective for a fermionic order (`toEnd_bijective`).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def toEnd : (𝒜 ᵍ⊗[k] Algebra.SuperOpposite.grading 𝒜) →ₐ[k] Module.End k A :=
  lift 𝒜 (Algebra.SuperOpposite.grading 𝒜) (Algebra.lmul k A)
    (Module.End.superMulRightAlgHom 𝒜) (Module.End.lmul_mul_superMulRightAlgHom 𝒜)

/-- `toEnd (a ⊗ b) x = a (superMulRight b x)`: `a x b` for `b` even, `a σ(x) b` for `b` odd.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem toEnd_tmul (a : A) (b : Algebra.SuperOpposite 𝒜) (x : A) :
    toEnd 𝒜 (a ᵍ⊗ₜ[k] b) x =
      a * Module.End.superMulRight 𝒜 ((Algebra.SuperOpposite.toSuperOpposite 𝒜).symm b) x :=
  rfl

/-- `toEnd` carries degree `d` of the tensor grading into parity `d` of `End_k(A)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem toEnd_mem {d : ZMod 2} {z : 𝒜 ᵍ⊗[k] Algebra.SuperOpposite.grading 𝒜}
    (hz : z ∈ TenfoldWay.tensorGrading 𝒜 (Algebra.SuperOpposite.grading 𝒜) d) :
    toEnd 𝒜 z ∈ Module.End.parityGrading 𝒜 d := by
  refine tensorGrading_induction 𝒜 (Algebra.SuperOpposite.grading 𝒜)
    (motive := fun z => toEnd 𝒜 z ∈ Module.End.parityGrading 𝒜 d) hz
    (fun j a b ha hb => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun z z' h h' => by rw [map_add]; exact add_mem h h')
  intro l x hx
  have hb : ((Algebra.SuperOpposite.toSuperOpposite 𝒜).symm b : A) ∈ 𝒜 (d - j) := hb
  rw [toEnd_tmul, Module.End.superMulRight_of_mem 𝒜 hb,
    show d + l = j + (l + (d - j)) by ring]
  refine SetLike.GradedMul.mul_mem ha ?_
  split_ifs
  · exact SetLike.GradedMul.mul_mem hx hb
  · exact SetLike.GradedMul.mul_mem (Algebra.parityAlgHom_mem 𝒜 hx) hb

end EndMap

end GradedTensorProduct

namespace Module.End

section HomBasis

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- The matrix of a map of parity `d` in a homogeneous basis has parity `d` for the parity vector
of the basis: its entry `(β, γ)`, the `β`-coordinate of `f (e_γ) ∈ 𝒜 (d + |γ|)`, vanishes unless
`|β| = d + |γ|`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem toMatrixAlgEquiv_homBasis_mem
    [Fintype (Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (𝒜 i))]
    [DecidableEq (Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (𝒜 i))]
    {d : ZMod 2} {f : Module.End k A} (hf : f ∈ parityGrading 𝒜 d) :
    LinearMap.toMatrixAlgEquiv (GradedTensorProduct.homBasis 𝒜) f ∈
      Matrix.parityGrading (TenfoldWay.pureEvenGrading k k)
        (fun β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (𝒜 i) => β.1) d := by
  intro β γ
  rw [LinearMap.toMatrixAlgEquiv_apply]
  have hfγ := hf γ.1 _ (GradedTensorProduct.homBasis_mem 𝒜 γ)
  by_cases h : d + β.1 + γ.1 = 0
  · rw [h, TenfoldWay.pureEvenGrading, if_pos rfl]
    exact Submodule.mem_top
  · have hne : β.1 ≠ d + γ.1 := fun h' => h (by
      rw [h']
      exact (show ∀ a b : ZMod 2, a + (a + b) + b = 0 by decide) d γ.1)
    rw [GradedTensorProduct.homBasis_repr_of_mem 𝒜 hfγ β hne]
    exact Submodule.zero_mem _

/-- *`End_k(A) ≅ Mat_δ(k)` as superalgebras* for a finite-dimensional superalgebra `A`: the
matrix in a homogeneous basis (`GradedTensorProduct.homBasis`), reindexed by `Fin (dim A)`,
with `δ` the parities of the basis vectors.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem exists_algEquiv_matrix [FiniteDimensional k A] :
    ∃ (δ : Fin (Module.finrank k A) → ZMod 2)
      (e : Module.End k A ≃ₐ[k] Matrix (Fin (Module.finrank k A)) (Fin (Module.finrank k A)) k),
      ∀ d, ∀ f ∈ parityGrading 𝒜 d,
        e f ∈ Matrix.parityGrading (TenfoldWay.pureEvenGrading k k) δ d := by
  classical
  let _ := FiniteDimensional.fintypeBasisIndex (GradedTensorProduct.homBasis 𝒜)
  let σ := (Fintype.equivFin (Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (𝒜 i))).trans
    (finCongr (Module.finrank_eq_card_basis (GradedTensorProduct.homBasis 𝒜)).symm)
  refine ⟨fun i => (σ.symm i).1,
    (LinearMap.toMatrixAlgEquiv (GradedTensorProduct.homBasis 𝒜)).trans
      (Matrix.reindexAlgEquiv k k σ), fun d f hf i j => ?_⟩
  exact toMatrixAlgEquiv_homBasis_mem 𝒜 hf (σ.symm i) (σ.symm j)

end HomBasis

end Module.End

namespace FermionicTopologicalOrder

variable {k : Type u} [Field k]

/-- The inverse law from the bijectivity of `A ⊗̂ Aˢᵒᵖ → End_k(A)` (`GradedTensorProduct.toEnd`):
for `A` finite-dimensional, `A ⊗̂ Aˢᵒᵖ` is then super Brauer equivalent to the unit order, by
`Mat₁(A ⊗̂ Aˢᵒᵖ) ≅ A ⊗̂ Aˢᵒᵖ ≅ End_k(A) ≅ Mat_δ(k)`. The bijectivity is `toEnd_bijective`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isSuperBrauerEquivalent_gradedTensor_superOpposite_of_bijective
    (A : FermionicTopologicalOrder.{u, max u v} k) [FiniteDimensional k A.carrier]
    (h : Function.Bijective (GradedTensorProduct.toEnd A.grading)) :
    (A.gradedTensor A.superOpposite).IsSuperBrauerEquivalent (unitOrder.{u, v} k) := by
  obtain ⟨δ, e, he⟩ := Module.End.exists_algEquiv_matrix A.grading
  have : Nontrivial A.carrier :=
    Function.Injective.nontrivial A.isFermionicTopologicalOrder.2.1
  let u : Matrix (Fin 1) (Fin 1) (A.gradedTensor A.superOpposite).carrier ≃ₐ[k]
      (A.gradedTensor A.superOpposite).carrier :=
    { toFun := fun M => M 0 0
      invFun := fun x => Matrix.of fun _ _ => x
      left_inv := fun M => by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun _ => rfl
      map_mul' := fun M N => by simp [Matrix.mul_apply]
      map_add' := fun _ _ => rfl
      commutes' := fun r => by simp [Matrix.algebraMap_eq_diagonal] }
  refine ⟨1, Module.finrank k A.carrier, 0, δ,
    u.trans ((AlgEquiv.ofBijective _ h).trans
      (e.trans (ULift.algEquiv (R := k) (A := k) : ULift.{v} k ≃ₐ[k] k).symm.mapMatrix)),
    one_ne_zero,
    Module.finrank_pos.ne', fun d M hM i j => ?_⟩
  have h0 : M 0 0 ∈
      TenfoldWay.tensorGrading A.grading (Algebra.SuperOpposite.grading A.grading) d := by
    have := hM 0 0
    simp only [Pi.zero_apply, add_zero] at this
    exact this
  have h1 := he d _ (GradedTensorProduct.toEnd_mem A.grading h0) i j
  change (ULift.algEquiv (R := k) (A := k) : ULift.{v} k ≃ₐ[k] k).symm
    ((e (GradedTensorProduct.toEnd A.grading (M 0 0))) i j) ∈
      TenfoldWay.pureEvenGrading k (ULift.{v} k) (d + δ i + δ j)
  by_cases hc : d + δ i + δ j = 0
  · rw [hc, TenfoldWay.pureEvenGrading, if_pos rfl]
    exact Submodule.mem_top
  · rw [TenfoldWay.pureEvenGrading, if_neg hc, Submodule.mem_bot] at h1 ⊢
    rw [h1, map_zero]

end FermionicTopologicalOrder

namespace Algebra

section Simplicity

variable {k : Type u} [Field k] {B : Type v} [Ring B] [Algebra k B]
  (ℬ : ZMod 2 → Submodule k B) [GradedAlgebra ℬ] {C : Type w} [Ring C] [Algebra k C]

/-- An algebra map out of a fermionic order whose kernel is graded (closed under the even
projection) into a nonzero algebra is injective: a fermionic order is graded simple. The
separability idempotent averages a linear projection onto the kernel into a central idempotent
`c` with `x = x c` on the kernel; its even part is a scalar in the kernel, hence `0`, and then
`c = c²` is both odd and even, hence `0`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem IsFermionicTopologicalOrder.injective_of_ker_proj
    (hB : IsFermionicTopologicalOrder k ℬ) [Nontrivial C] (φ : B →ₐ[k] C)
    (hφ : ∀ x, φ x = 0 → φ (GradedAlgebra.proj ℬ 0 x) = 0) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  have hIl : ∀ a x, φ x = 0 → φ (a * x) = 0 := fun a x h => by rw [map_mul, h, mul_zero]
  have hIr : ∀ a x, φ x = 0 → φ (x * a) = 0 := fun a x h => by rw [map_mul, h, zero_mul]
  obtain ⟨e, hc, hm⟩ := hB.1
  have hc' : ∀ b : B, (b ⊗ₜ[k] (1 : B)) * e = e * ((1 : B) ⊗ₜ[k] b) := hc
  let I : Submodule k B := LinearMap.ker φ.toLinearMap
  obtain ⟨J, hIJ⟩ := Submodule.exists_isCompl I
  let q : B →ₗ[k] I := Submodule.projectionOnto I J hIJ
  let p : B →ₗ[k] B := I.subtype ∘ₗ q
  have hp_mem : ∀ x, φ (p x) = 0 := fun x => LinearMap.mem_ker.mp (q x).2
  have hp_id : ∀ x, φ x = 0 → p x = x := fun x hx => by
    change ((q x : I) : B) = x
    rw [Submodule.projectionOnto_apply_left hIJ ⟨x, LinearMap.mem_ker.mpr hx⟩]
  let Φ : B → B ⊗[k] B →ₗ[k] B := fun w =>
    LinearMap.mul' k B ∘ₗ _root_.TensorProduct.map LinearMap.id (p ∘ₗ LinearMap.mulRight k w)
  let Ψ : B → B ⊗[k] B →ₗ[k] B := fun w =>
    LinearMap.mul' k B ∘ₗ _root_.TensorProduct.map (p ∘ₗ LinearMap.mulLeft k w) LinearMap.id
  have Φt : ∀ w x y, Φ w (x ⊗ₜ[k] y) = x * p (y * w) := fun _ _ _ => rfl
  have Ψt : ∀ w x y, Ψ w (x ⊗ₜ[k] y) = p (w * x) * y := fun _ _ _ => rfl
  have Φ1 : ∀ w t, φ (Φ w t) = 0 := fun w t => by
    induction t using _root_.TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul x y => rw [Φt]; exact hIl _ _ (hp_mem _)
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
  have Ψ1 : ∀ w t, φ (Ψ w t) = 0 := fun w t => by
    induction t using _root_.TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul x y => rw [Ψt]; exact hIr _ _ (hp_mem _)
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
  have Φ2 : ∀ b w t, Φ w ((b ⊗ₜ[k] (1 : B)) * t) = b * Φ w t := fun b w t => by
    induction t using _root_.TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul, Φt, Φt, one_mul, mul_assoc]
    | add s t hs ht => rw [mul_add, map_add, map_add, hs, ht, mul_add]
  have Φ3 : ∀ b w t, Φ w (t * ((1 : B) ⊗ₜ[k] b)) = Φ (b * w) t := fun b w t => by
    induction t using _root_.TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, map_zero]
    | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul, Φt, Φt, mul_one, mul_assoc]
    | add s t hs ht => rw [add_mul, map_add, map_add, hs, ht]
  have Ψ2 : ∀ b w t, Ψ w ((b ⊗ₜ[k] (1 : B)) * t) = Ψ (w * b) t := fun b w t => by
    induction t using _root_.TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, map_zero]
    | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul, Ψt, Ψt, one_mul, mul_assoc]
    | add s t hs ht => rw [mul_add, map_add, map_add, hs, ht]
  have Ψ3 : ∀ b w t, Ψ w (t * ((1 : B) ⊗ₜ[k] b)) = Ψ w t * b := fun b w t => by
    induction t using _root_.TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul, Ψt, Ψt, mul_one, mul_assoc]
    | add s t hs ht => rw [add_mul, map_add, map_add, hs, ht, add_mul]
  have Φ4 : ∀ w t, φ w = 0 → Φ w t = LinearMap.mul' k B t * w := fun w t hw => by
    induction t using _root_.TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, zero_mul]
    | tmul x y => rw [Φt, hp_id _ (hIl _ _ hw), LinearMap.mul'_apply, mul_assoc]
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_mul]
  have Ψ4 : ∀ w t, φ w = 0 → Ψ w t = w * LinearMap.mul' k B t := fun w t hw => by
    induction t using _root_.TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, mul_zero]
    | tmul x y => rw [Ψt, hp_id _ (hIr _ _ hw), LinearMap.mul'_apply, mul_assoc]
    | add s t hs ht => rw [map_add, map_add, hs, ht, mul_add]
  set c := Φ 1 e with hcdef
  set d := Ψ 1 e with hddef
  have hright : ∀ x, φ x = 0 → x = x * c := fun x hx => by
    have h := Φ4 x e hx
    rw [hm, one_mul] at h
    calc x = Φ x e := h.symm
      _ = Φ (x * 1) e := by rw [mul_one]
      _ = Φ 1 (e * ((1 : B) ⊗ₜ[k] x)) := (Φ3 x 1 e).symm
      _ = Φ 1 ((x ⊗ₜ[k] (1 : B)) * e) := by rw [hc']
      _ = x * c := Φ2 x 1 e
  have hleft : ∀ x, φ x = 0 → x = d * x := fun x hx => by
    have h := Ψ4 x e hx
    rw [hm, mul_one] at h
    calc x = Ψ x e := h.symm
      _ = Ψ (1 * x) e := by rw [one_mul]
      _ = Ψ 1 ((x ⊗ₜ[k] (1 : B)) * e) := (Ψ2 x 1 e).symm
      _ = Ψ 1 (e * ((1 : B) ⊗ₜ[k] x)) := by rw [hc']
      _ = d * x := Ψ3 x 1 e
  have hcI : φ c = 0 := Φ1 1 e
  have hdI : φ d = 0 := Ψ1 1 e
  have hcd : c = d := by
    rw [hleft c hcI, ← hright d hdI]
  have hcentral : ∀ b, b * c = c * b := fun b => by
    have h1 := hleft (b * c) (hIl b c hcI)
    have h2 := hright (c * b) (hIr b c hcI)
    rw [← hcd] at h1
    rw [h1, h2, mul_assoc]
  have hidem : c = c * c := hright c hcI
  have hc0 : (GradedAlgebra.proj ℬ 0 c : B) ∈ ℬ 0 := SetLike.coe_mem _
  have hc1 : (GradedAlgebra.proj ℬ 1 c : B) ∈ ℬ 1 := SetLike.coe_mem _
  have hsplit := SuperOpposite.proj_zero_add_proj_one ℬ c
  have hsc : IsSupercentral ℬ 0 (GradedAlgebra.proj ℬ 0 c) := by
    refine ⟨hc0, fun j a ha => ?_⟩
    rw [show ((0 : ZMod 2).val * j.val) = 0 by simp, pow_zero, one_smul]
    have h := congrArg (GradedAlgebra.proj ℬ j) (hcentral a)
    rw [← hsplit, mul_add, add_mul, map_add, map_add] at h
    have e1 := SetLike.GradedMul.mul_mem ha hc0
    have e2 := SetLike.GradedMul.mul_mem ha hc1
    have e3 := SetLike.GradedMul.mul_mem hc0 ha
    have e4 := SetLike.GradedMul.mul_mem hc1 ha
    rw [add_zero] at e1
    rw [zero_add] at e3
    have hne1 : j ≠ j + 1 := fun h' => by
      have := congrArg (· - j) h'
      simp at this
    have hne2 : j ≠ 1 + j := fun h' => hne1 (h'.trans (add_comm 1 j))
    rw [SuperOpposite.proj_of_mem ℬ e1, SuperOpposite.proj_of_mem ℬ e2,
      SuperOpposite.proj_of_mem ℬ e3, SuperOpposite.proj_of_mem ℬ e4, if_pos rfl, if_pos rfl,
      if_neg hne1, if_neg hne2, add_zero, add_zero] at h
    exact h.symm
  obtain ⟨r, hr⟩ := hB.2.2 0 _ hsc
  have hr0 : r = 0 := by
    have h := hφ c hcI
    rw [← hr, AlgHom.commutes] at h
    exact (algebraMap k C).injective (h.trans (map_zero _).symm)
  rw [hr0, map_zero] at hr
  have hcodd : c = GradedAlgebra.proj ℬ 1 c := by
    have h := hsplit
    rw [← hr, zero_add] at h
    exact h.symm
  have hceven : c ∈ ℬ 0 := by
    have h := SetLike.GradedMul.mul_mem hc1 hc1
    rw [show (1 + 1 : ZMod 2) = 0 by decide, ← hcodd, ← hidem] at h
    exact h
  have hczero : c = 0 := by
    have h := SuperOpposite.proj_of_mem ℬ (j := 1) hceven
    rw [if_neg (by decide), ← hcodd] at h
    exact h
  intro x hx
  rw [hright x hx, hczero, mul_zero]

end Simplicity

end Algebra

namespace FermionicTopologicalOrder

variable {k : Type u} [Field k]

/-- `A ⊗̂ Aˢᵒᵖ → End_k(A)` is injective for every fermionic order `A`: its source is an order
(graded simple) and the map is graded.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem toEnd_injective (A : FermionicTopologicalOrder.{u, v} k) :
    Function.Injective (GradedTensorProduct.toEnd A.grading) := by
  have : Nontrivial A.carrier :=
    Function.Injective.nontrivial A.isFermionicTopologicalOrder.2.1
  refine Algebra.IsFermionicTopologicalOrder.injective_of_ker_proj
    (TenfoldWay.tensorGrading A.grading (Algebra.SuperOpposite.grading A.grading))
    (A.gradedTensor A.superOpposite).isFermionicTopologicalOrder _ fun z hz => ?_
  rw [GradedTensorProduct.map_proj
    (TenfoldWay.tensorGrading A.grading (Algebra.SuperOpposite.grading A.grading))
    (Module.End.parityGrading A.grading) (GradedTensorProduct.toEnd A.grading)
    (fun _ _ h => GradedTensorProduct.toEnd_mem A.grading h) 0 z, hz, map_zero]

/-- For a finite-dimensional fermionic order, `A ⊗̂ Aˢᵒᵖ → End_k(A)` is bijective: injective, and
both sides have dimension `(dim A)²`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem toEnd_bijective (A : FermionicTopologicalOrder.{u, v} k)
    [FiniteDimensional k A.carrier] :
    Function.Bijective (GradedTensorProduct.toEnd A.grading) := by
  have : FiniteDimensional k (Algebra.SuperOpposite A.grading) :=
    Module.Finite.equiv (Algebra.SuperOpposite.toSuperOpposite A.grading)
  have : FiniteDimensional k (A.grading ᵍ⊗[k] Algebra.SuperOpposite.grading A.grading) :=
    Module.Finite.equiv
      (GradedTensorProduct.of k A.grading (Algebra.SuperOpposite.grading A.grading))
  have hdom : Module.finrank k (A.grading ᵍ⊗[k] Algebra.SuperOpposite.grading A.grading) =
      Module.finrank k A.carrier * Module.finrank k A.carrier := by
    rw [← (GradedTensorProduct.of k A.grading
        (Algebra.SuperOpposite.grading A.grading)).finrank_eq,
      Module.finrank_tensorProduct,
      ← (Algebra.SuperOpposite.toSuperOpposite A.grading).finrank_eq]
  have hcod : Module.finrank k (Module.End k A.carrier) =
      Module.finrank k A.carrier * Module.finrank k A.carrier :=
    Module.finrank_linearMap k k A.carrier A.carrier
  refine ⟨toEnd_injective A, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (GradedTensorProduct.toEnd A.grading).toLinearMap) (hdom.trans hcod.symm)).mp
    (toEnd_injective A)

/-- *The inverse law*: for a finite-dimensional fermionic order `A`, `A ⊗̂ Aˢᵒᵖ` is super Brauer
equivalent to the unit order `[k]`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isSuperBrauerEquivalent_gradedTensor_superOpposite
    (A : FermionicTopologicalOrder.{u, max u v} k) [FiniteDimensional k A.carrier] :
    (A.gradedTensor A.superOpposite).IsSuperBrauerEquivalent (unitOrder.{u, v} k) :=
  isSuperBrauerEquivalent_gradedTensor_superOpposite_of_bijective A (toEnd_bijective A)

end FermionicTopologicalOrder

namespace Algebra

/-- A separable algebra over a field (a multifusion `0`-category) is finite-dimensional: writing
the separability idempotent as `∑ xᵢ ⊗ yᵢ` and choosing coordinate functionals `gⱼ` dual to a
basis `bⱼ` of the span of the `xᵢ`, every `a = ∑ xᵢ yᵢ a = ∑ⱼ bⱼ ((∑ᵢ gⱼ(xᵢ) yᵢ) a)`, and
centrality puts `(∑ᵢ gⱼ(xᵢ) yᵢ) a` in the span of the `yᵢ`. So every fermionic order is
finite-dimensional.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem IsMultifusion.finiteDimensional {k : Type u} [Field k] {A : Type v} [Ring A]
    [Algebra k A] (h : IsMultifusion k A) : FiniteDimensional k A := by
  classical
  obtain ⟨e, hc, hm⟩ := h
  have hc' : ∀ b : A, (b ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] b) := hc
  obtain ⟨S, hS⟩ := _root_.TensorProduct.exists_finset e
  let X : Submodule k A := Submodule.span k (S.image Prod.fst : Set A)
  let V : Submodule k A := Submodule.span k (S.image Prod.snd : Set A)
  have hXfin : FiniteDimensional k X :=
    FiniteDimensional.span_finset k (S.image Prod.fst)
  let b := Module.Basis.ofVectorSpace k X
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex k X) := FiniteDimensional.fintypeBasisIndex b
  choose g hg using fun j => LinearMap.exists_extend (b.coord j)
  have hx : ∀ p ∈ S, p.1 = ∑ j, g j p.1 • (b j : A) := fun p hp => by
    have hmem : p.1 ∈ X := Submodule.subset_span (Finset.mem_image_of_mem _ hp)
    have h1 := b.sum_repr ⟨p.1, hmem⟩
    have h2 := congrArg Subtype.val h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    conv_lhs => rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← Module.Basis.coord_apply, ← hg j]
    rfl
  have key : ∀ (f : A →ₗ[k] k) (a : A), (∑ p ∈ S, f p.1 • p.2) * a ∈ V := by
    intro f a
    let G : A ⊗[k] A →ₗ[k] A :=
      _root_.TensorProduct.lid k A ∘ₗ _root_.TensorProduct.map f LinearMap.id
    have hG : ∀ x y, G (x ⊗ₜ[k] y) = f x • y := fun _ _ => rfl
    have h := congrArg G (hc' a)
    rw [hS, Finset.mul_sum, Finset.sum_mul, map_sum, map_sum] at h
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hG] at h
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [← h]
    exact Submodule.sum_mem _ fun p hp =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hp))
  let M : Submodule k A := ⨆ j, Submodule.map (LinearMap.mulLeft k (b j : A)) V
  have hMtop : M = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun a => ?_
    have ha : a = ∑ j, (b j : A) * ((∑ p ∈ S, g j p.1 • p.2) * a) := by
      have h1 : a = LinearMap.mul' k A e * a := by rw [hm, one_mul]
      rw [hS, map_sum, Finset.sum_mul] at h1
      simp only [LinearMap.mul'_apply] at h1
      conv_lhs => rw [h1]
      rw [Finset.sum_congr rfl fun p hp => by rw [hx p hp]]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc]
      rw [Finset.sum_comm]
    rw [ha]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j
      (Submodule.mem_map_of_mem (key (g j) a))
  have hVfg : V.FG := Submodule.fg_span (Finset.finite_toSet _)
  have hMfg : M.FG := Submodule.fg_iSup _ fun j => hVfg.map _
  refine Module.finite_def.mpr ?_
  rw [← hMtop]
  exact hMfg

end Algebra
