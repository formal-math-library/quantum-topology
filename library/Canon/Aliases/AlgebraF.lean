import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

namespace Aliases.AlgebraF

open TensorProduct Matrix

/-- A pairing `V ⊗ W → k` is the same as a bilinear map `V →ₗ W →ₗ k`, via `TensorProduct.lift`.
The source statement says that a linear map `V ⊗ W → k`
corresponds to a unique bilinear map `β` with `lift β = φ` and `φ (v ⊗ₜ w) = β v w`.
Catalogue: qt-def-bilinear-pairing. -/
theorem bilinearPairing_agreement {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (φ : V ⊗[k] W →ₗ[k] k) :
    ∃! β : V →ₗ[k] W →ₗ[k] k,
      TensorProduct.lift β = φ ∧ ∀ v w, φ (v ⊗ₜ w) = β v w := by
  refine ⟨(TensorProduct.mk k V W).compr₂ φ, ⟨TensorProduct.ext' fun v w => ?_, fun v w => ?_⟩,
    fun β hβ => ?_⟩
  · simp
  · simp
  · ext v w
    simp [hβ.2]

/-- Mathlib's `IsLinearMap R f` and bundled `M →ₗ[R] M'` are exactly the source's two clauses:
an additive-group homomorphism commuting with scalars.
The source statement defines a linear map as an additive
homomorphism `ρ` with `ρ (c • α) = c • ρ α`; both Mathlib forms are shown equivalent to this.
Catalogue: nt-def-linear-map. -/
theorem linearMap_agreement {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (ρ : M → M') :
    ((∃ g : M →ₗ[R] M', ⇑g = ρ) ↔
      (∃ g : M →+ M', ⇑g = ρ) ∧ ∀ (c : R) (α : M), ρ (c • α) = c • ρ α) ∧
    (IsLinearMap R ρ ↔
      (∃ g : M →+ M', ⇑g = ρ) ∧ ∀ (c : R) (α : M), ρ (c • α) = c • ρ α) := by
  have key : (∃ g : M →ₗ[R] M', ⇑g = ρ) ↔
      (∃ g : M →+ M', ⇑g = ρ) ∧ ∀ (c : R) (α : M), ρ (c • α) = c • ρ α := by
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.toAddMonoidHom, rfl⟩, g.map_smul⟩
    · rintro ⟨⟨g, rfl⟩, h⟩
      exact ⟨{ g with map_smul' := h }, rfl⟩
  refine ⟨key, ?_⟩
  rw [← key]
  constructor
  · intro h
    exact ⟨h.mk' ρ, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.map_add, g.map_smul⟩

/-- Textbook values: `x ↦ 3x` is a `ℤ`-module homomorphism `ℤ → ℤ`, while `x ↦ x + 1` is not.
Catalogue: nt-def-linear-map. -/
theorem linearMap_value :
    IsLinearMap ℤ (fun x : ℤ => 3 * x) ∧ ¬ IsLinearMap ℤ (fun x : ℤ => x + 1) := by
  refine ⟨⟨fun x y => by ring, fun c x => by simp only [smul_eq_mul]; ring⟩, fun h => ?_⟩
  have := h.map_add 0 0
  norm_num at this

/-- Mathlib's `BilinForm.IsSymm` and `SeparatingLeft`, read on the pairing `R ⊗_C R → C`, are the
source's symmetry and nondegeneracy; for symmetric forms this is Mathlib's `Nondegenerate`.
The source statement defines symmetry by
`T (r ⊗ s) = T (s ⊗ r)` and nondegeneracy by: for each `r ≠ 0` some `s` has `T (r ⊗ s) ≠ 0`.
Catalogue: qt-def-nondegenerate-symmetric-bilinear-pairing. -/
theorem symmNondegPairing_agreement {C R : Type*} [CommRing C] [Ring R] [Algebra C R]
    (T : LinearMap.BilinForm C R) :
    (T.IsSymm ↔ ∀ r s : R, TensorProduct.lift T (r ⊗ₜ s) = TensorProduct.lift T (s ⊗ₜ r)) ∧
    (LinearMap.SeparatingLeft T ↔
      ∀ r : R, r ≠ 0 → ∃ s : R, TensorProduct.lift T (r ⊗ₜ s) ≠ 0) ∧
    (T.IsSymm → (LinearMap.SeparatingLeft T ↔ T.Nondegenerate)) := by
  refine ⟨?_, ?_, fun hT => ?_⟩
  · simp only [TensorProduct.lift.tmul]
    exact LinearMap.BilinForm.isSymm_def
  · simp only [TensorProduct.lift.tmul, LinearMap.SeparatingLeft]
    constructor
    · intro h r hr
      by_contra hc
      push Not at hc
      exact hr (h r hc)
    · intro h r hr
      by_contra hc
      obtain ⟨s, hs⟩ := h r hc
      exact hs (hr s)
  · refine ⟨fun h => ⟨h, fun s hs => h s fun r => ?_⟩, fun h => h.1⟩
    rw [LinearMap.BilinForm.isSymm_def.mp hT]
    exact hs r

/-- Mathlib's `lieInvariant` is the source's ad-invariance, in both of its forms.
The source statement gives ad-invariance both as
`Φ ⁅z, x⁆ y + Φ x ⁅z, y⁆ = 0` and as `Φ ⁅x, z⁆ y = Φ x ⁅z, y⁆`.
Catalogue: qt-def-ad-invariant-bilinear-form. -/
theorem lieInvariant_agreement {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (Φ : LinearMap.BilinForm R L) :
    (Φ.lieInvariant L ↔ ∀ x y z : L, Φ ⁅z, x⁆ y + Φ x ⁅z, y⁆ = 0) ∧
    (Φ.lieInvariant L ↔ ∀ x y z : L, Φ ⁅x, z⁆ y = Φ x ⁅z, y⁆) := by
  unfold LinearMap.BilinForm.lieInvariant
  refine ⟨⟨fun h x y z => by rw [h z x y]; ring, fun h z x y => ?_⟩,
    ⟨fun h x y z => ?_, fun h z x y => ?_⟩⟩
  · exact eq_neg_of_add_eq_zero_left (h x y z)
  · rw [← lie_skew, map_neg, LinearMap.neg_apply, h z x y, neg_neg]
  · rw [← lie_skew, map_neg, LinearMap.neg_apply, h x y z]

/-- Textbook value: the Killing form is ad-invariant.
Catalogue: qt-def-ad-invariant-bilinear-form. -/
theorem lieInvariant_value {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [Module.Free R L] [Module.Finite R L] :
    (killingForm R L).lieInvariant L :=
  LieModule.traceForm_lieInvariant R L L

/-- A multiplication on `ℝⁿ` underlies a `LinearMap.BilinMap` exactly when it satisfies the
source's distributivity and scalar-associativity laws.
The source statement defines an algebra over a field by
left and right distributivity and compatibility `α • (a * b) = (α • a) * b = a * (α • b)`.
Catalogue: ht-def-algebra-over-a-field. -/
theorem bilinMap_agreement (n : ℕ) (mul : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    (∃ μ : LinearMap.BilinMap ℝ (Fin n → ℝ) (Fin n → ℝ), ∀ a b, μ a b = mul a b) ↔
      (∀ a b c, mul a (b + c) = mul a b + mul a c) ∧
      (∀ a b c, mul (a + b) c = mul a c + mul b c) ∧
      (∀ (α : ℝ) a b, α • mul a b = mul (α • a) b ∧ α • mul a b = mul a (α • b)) := by
  constructor
  · rintro ⟨μ, hμ⟩
    simp only [← hμ]
    exact ⟨fun a b c => map_add _ _ _, fun a b c => by simp,
      fun α a b => ⟨by simp, by simp⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨LinearMap.mk₂ ℝ mul h2 (fun α a b => (h3 α a b).1.symm) h1
      (fun α a b => (h3 α a b).2.symm), fun a b => rfl⟩

/-- Textbook value: the cross product is a bilinear multiplication on `ℝ³` with no identity.
Catalogue: ht-def-algebra-over-a-field. -/
theorem bilinMap_value :
    ∃ μ : LinearMap.BilinMap ℝ (Fin 3 → ℝ) (Fin 3 → ℝ),
      (∀ a b, μ a b = a ⨯₃ b) ∧ ¬ ∃ e, ∀ a, μ e a = a := by
  refine ⟨crossProduct, fun _ _ => rfl, ?_⟩
  rintro ⟨e, he⟩
  have h0 : e = 0 := by rw [← he e, cross_self]
  have h1 := he (Pi.single 0 1)
  rw [h0, map_zero, LinearMap.zero_apply] at h1
  have := congr_fun h1 0
  simp at this

/-- Mathlib's convolution product on `WithConv (U →ₗ[K] K)` is the source's product on `U*`:
`(fg)(u) = (f ⊗ g)(Δu) = Σ f(u₁) g(u₂)`, with unit the counit.
The statement below checks that `(f * g) u` is `f ⊗ g` applied to `Coalgebra.comul u`, and that
it equals the sum `Σ f(u₁) g(u₂)` over any representation of `Δu`.
Catalogue: qt-def-convolution-algebra-structure-on-the-linear-dual-of-a-hopf-a. -/
theorem convMul_agreement {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Coalgebra K U] (f g : WithConv (U →ₗ[K] K)) (u : U) :
    (f * g) u = TensorProduct.lift ((LinearMap.mul K K).compl₁₂ f.ofConv g.ofConv)
        (Coalgebra.comul u) ∧
    (∀ {ι : Type*} (𝓡 : Coalgebra.Repr K u ι),
      (f * g) u = ∑ i ∈ 𝓡.index, f (𝓡.left i) * g (𝓡.right i)) ∧
    (∀ c : K, algebraMap K (WithConv (U →ₗ[K] K)) c u = c * Coalgebra.counit u) := by
  refine ⟨?_, fun 𝓡 => 𝓡.convMul_apply f g, fun c => by simp⟩
  rw [LinearMap.convMul_apply]
  induction Coalgebra.comul (R := K) u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `Matrix (Fin n) (Fin n) C` carries the ring operations of `Mₙ(C)`: entrywise sum,
row-by-column product, identity matrix.
The statement below checks these three formulas entrywise.
Catalogue: qt-not-ring-of-n-n-matrices-over-a-commutative-ring. -/
theorem matrix_agreement {C : Type*} [CommRing C] (n : ℕ) (A B : Matrix (Fin n) (Fin n) C)
    (i j : Fin n) :
    (A + B) i j = A i j + B i j ∧ (A * B) i j = ∑ k, A i k * B k j ∧
      (1 : Matrix (Fin n) (Fin n) C) i j = if i = j then 1 else 0 := by
  refine ⟨rfl, Matrix.mul_apply, ?_⟩
  rw [Matrix.one_apply]

/-- Textbook value: `M₂(ℤ)` is not commutative: `E₁₂E₂₁ = E₁₁` while `E₂₁E₁₂ = E₂₂`.
The two products are computed explicitly below.
Catalogue: qt-not-ring-of-n-n-matrices-over-a-commutative-ring. -/
theorem matrix_value :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 1, 0] = !![1, 0; 0, 0] ∧
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 0, 0] = !![0, 0; 0, 1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma transpose_mul_mulVec_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) : A *ᵥ x ⬝ᵥ A *ᵥ y = (Aᵀ * A) *ᵥ y ⬝ᵥ x := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec, dotProduct_comm]

/-- Mathlib's `orthogonalGroup (Fin n) ℝ` is the source's `O(n)`: the matrices with `A Aᵀ = I`,
equivalently the linear maps of `ℝⁿ` preserving the dot product.
Both characterisations of membership are proved below.
Catalogue: ht-def-orthogonal-group. -/
theorem orthogonalGroup_agreement (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (A ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ A * Aᵀ = 1) ∧
    (A ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ ∀ x y : Fin n → ℝ, A *ᵥ x ⬝ᵥ A *ᵥ y = x ⬝ᵥ y) := by
  refine ⟨Matrix.mem_orthogonalGroup_iff _ _, ?_⟩
  rw [Matrix.mem_orthogonalGroup_iff']
  simp only [transpose_mul_mulVec_dotProduct]
  constructor
  · intro h x y
    rw [h, one_mulVec, dotProduct_comm]
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    simpa [mulVec_single_one, dotProduct_single_one, Pi.single_apply, Matrix.one_apply,
      eq_comm] using this

/-- Textbook values: the quarter turn lies in `O(2)`, the scaling `diag(2, 1)` does not.
Catalogue: ht-def-orthogonal-group. -/
theorem orthogonalGroup_value :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∉ Matrix.orthogonalGroup (Fin 2) ℝ := by
  simp only [Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have := congr_fun₂ h 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    norm_num at this

/-- `SL(2, ℤ)` is the source's modular group: the integer `2 × 2` matrices with `ad − bc = 1`;
it is generated by `ModularGroup.S`, `ModularGroup.T`, which act on `ℍ` by `z ↦ −1/z`, `z ↦ z+1`.
The statement below identifies the elements by their determinant, gives the matrices of `S` and
`T`, and concerns the subgroup they generate.
Catalogue: nt-def-modular-group. -/
theorem modularGroup_agreement (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ((∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, (γ : Matrix (Fin 2) (Fin 2) ℤ) = A) ↔
      A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) ∧
    ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] ∧
      (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1]) ∧
    Subgroup.closure {ModularGroup.S, ModularGroup.T} = ⊤ ∧
    (∀ z : UpperHalfPlane, ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = -(z : ℂ)⁻¹ ∧
      ((ModularGroup.T • z : UpperHalfPlane) : ℂ) = z + 1) := by
  refine ⟨⟨?_, fun h => ⟨⟨A, by rw [Matrix.det_fin_two]; exact h⟩, rfl⟩⟩,
    ⟨ModularGroup.coe_S, ModularGroup.coe_T⟩, SpecialLinearGroup.SL2Z_generators,
    fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨γ, rfl⟩
    rw [← Matrix.det_fin_two]
    exact γ.2
  · rw [UpperHalfPlane.modular_S_smul]
    simp [inv_neg]
  · rw [UpperHalfPlane.modular_T_smul]
    simp [add_comm]

/-- Mathlib's `specialOrthogonalGroup (Fin n) ℝ` is the kernel of `det` on `O(n)`; `det` takes
values `±1` on `O(n)`, is onto `{±1}` for `n ≥ 1`, and the `det = −1` matrices form one coset.
Catalogue: ht-def-special-orthogonal-group. -/
theorem specialOrthogonalGroup_agreement (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ↔
      A ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ A.det = 1) ∧
    (∀ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, A.det = 1 ∨ A.det = -1) ∧
    (0 < n → ∃ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, A.det = -1) ∧
    (∀ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ B ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      A.det = -1 → B.det = -1 → Bᵀ * A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  refine ⟨fun A => Matrix.mem_specialOrthogonalGroup_iff, fun A hA => ?_, fun hn => ?_,
    fun A hA B hB hAd hBd => ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff] at hA
    have h := congr_arg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have : (A.det - 1) * (A.det + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl (by linear_combination h1)
    · exact Or.inr (by linear_combination h1)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let d : Fin (m + 1) → ℝ := fun i => if i = 0 then -1 else 1
    refine ⟨Matrix.diagonal d, ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]
      congr 1
      ext i
      simp only [d]
      split_ifs <;> norm_num
    · rw [Matrix.det_diagonal, Fin.prod_univ_succ]
      simp [d]
  · rw [Matrix.mem_orthogonalGroup_iff] at hA
    rw [Matrix.mem_orthogonalGroup_iff'] at hB
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc, ← Matrix.mul_assoc A, hA, Matrix.one_mul, hB]
    · rw [Matrix.det_mul, Matrix.det_transpose, hAd, hBd]
      norm_num

end Aliases.AlgebraF
