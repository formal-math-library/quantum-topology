import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Operators with eigenvalues at least zero on tensor products

The energy `L_0` of a unitary conformal field theory has a basis of eigenvectors with eigenvalues at
least zero. So a state of a tensor product has energy zero if and only if both factors have.
-/

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalCFT

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The coordinates of `A x` in a basis of eigenvectors of `A`. -/
theorem repr_apply_of_eigenbasis {κ : Type*} (b : Module.Basis κ ℂ M) {A : Module.End ℂ M} {w : κ → ℂ}
    (h : ∀ i, A (b i) = w i • b i) (x : M) (i : κ) : b.repr (A x) i = w i * b.repr x i := by
  have : b.coord i ∘ₗ A = w i • b.coord i := b.ext fun j => by
    rw [LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply, b.repr_self]
    by_cases hij : j = i
    · rw [hij]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hij), smul_zero, smul_zero]
  exact LinearMap.congr_fun this x

/-- The operator `A` has a basis of eigenvectors with eigenvalues at least zero. -/
def IsNonneg (A : Module.End ℂ M) : Prop :=
  ∃ (κ : Type) (b : Module.Basis κ ℂ M) (w : κ → ℝ), ∀ i, 0 ≤ w i ∧ A (b i) = (w i : ℂ) • b i

/-- If eigenvectors with eigenvalues at least zero span the space, then some of them are a basis. -/
theorem isNonneg_of_span {M : Type} [AddCommGroup M] [Module ℂ M] {A : Module.End ℂ M} {s : Set M}
    (hs : Submodule.span ℂ s = ⊤) (h : ∀ x ∈ s, ∃ w : ℝ, 0 ≤ w ∧ A x = (w : ℂ) • x) :
    IsNonneg A := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℂ s
  choose! w hw using h
  refine ⟨b, Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, hs]), fun i => w i, fun i => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hw i (hb i.2)

/-- The sum of two such operators on a tensor product is such an operator, and kills only the vectors
that both kill. -/
theorem IsNonneg.tensor {A : Module.End ℂ M} {B : Module.End ℂ N} (hA : IsNonneg A)
    (hB : IsNonneg B) : IsNonneg (A.rTensor N + B.lTensor M) ∧
      ∀ t, A.rTensor N t + B.lTensor M t = 0 → A.rTensor N t = 0 ∧ B.lTensor M t = 0 := by
  obtain ⟨κ, b, w, hw⟩ := hA
  obtain ⟨κ', b', w', hw'⟩ := hB
  have h1 (p : κ × κ') : A.rTensor N (b.tensorProduct b' p) = (w p.1 : ℂ) • b.tensorProduct b' p := by
    rw [Module.Basis.tensorProduct_apply', LinearMap.rTensor_tmul, (hw _).2, ← smul_tmul']
  have h2 (p : κ × κ') : B.lTensor M (b.tensorProduct b' p) = (w' p.2 : ℂ) • b.tensorProduct b' p := by
    rw [Module.Basis.tensorProduct_apply', LinearMap.lTensor_tmul, (hw' _).2, tmul_smul]
  refine ⟨⟨κ × κ', b.tensorProduct b', fun p => w p.1 + w' p.2, fun p =>
    ⟨add_nonneg (hw _).1 (hw' _).1, ?_⟩⟩, fun t ht => ?_⟩
  · rw [LinearMap.add_apply, h1, h2, ← add_smul, Complex.ofReal_add]
  · have h3 (p : κ × κ') : (b.tensorProduct b').repr t p = 0 ∨ w p.1 = 0 ∧ w' p.2 = 0 := by
      have h4 := congrArg (fun x => (b.tensorProduct b').repr x p) ht
      simp only [map_add, Finsupp.add_apply, repr_apply_of_eigenbasis _ h1,
        repr_apply_of_eigenbasis _ h2, ← add_mul, map_zero, Finsupp.zero_apply, mul_eq_zero] at h4
      refine h4.symm.imp id fun h5 => ?_
      have h6 : w p.1 + w' p.2 = 0 := by exact_mod_cast h5
      have := (hw p.1).1
      have := (hw' p.2).1
      constructor <;> linarith
    constructor <;> refine (b.tensorProduct b').repr.injective (Finsupp.ext fun p => ?_) <;>
      rcases h3 p with h | h
    · simp [repr_apply_of_eigenbasis _ h1, h]
    · simp [repr_apply_of_eigenbasis _ h1, h.1]
    · simp [repr_apply_of_eigenbasis _ h2, h]
    · simp [repr_apply_of_eigenbasis _ h2, h.2]

/-- The tensor product of two nonzero vectors is not zero. -/
theorem tmul_ne_zero {x : M} {y : N} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  intro h
  have h1 := congrArg (fun t => TensorProduct.lid ℂ _ (f.rTensor N t)) h
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hf, one_smul, map_zero] at h1
  exact hy h1

variable {M' N' : Type*} [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N'] [Module ℂ N']

/-- If `A` kills only the multiples of `v`, then `A ⊗ 1` kills only the tensors `v ⊗ y`. -/
theorem exists_tmul_of_rTensor_eq_zero {A : M →ₗ[ℂ] M'} {v : M}
    (hA : ∀ x, A x = 0 → ∃ a : ℂ, x = a • v) {t : M ⊗[ℂ] N} (ht : A.rTensor N t = 0) :
    ∃ y, t = v ⊗ₜ y := by
  obtain ⟨s, rfl⟩ := (Module.Flat.rTensor_exact N (LinearMap.exact_subtype_ker_map A) t).1 ht
  clear ht
  induction s with
  | zero => exact ⟨0, by simp⟩
  | tmul x y =>
    obtain ⟨a, ha⟩ := hA x x.2
    exact ⟨a • y, by rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, ha, smul_tmul]⟩
  | add s s' hs hs' =>
    obtain ⟨y, hy⟩ := hs
    obtain ⟨y', hy'⟩ := hs'
    exact ⟨y + y', by rw [map_add, hy, hy', tmul_add]⟩

/-- If `A ⊗ 1` and `B ⊗ 1` kill a tensor, then so does the pair of `A` and `B`. -/
theorem rTensor_prod_eq_zero {A : M →ₗ[ℂ] M'} {B : M →ₗ[ℂ] N'} {t : M ⊗[ℂ] N}
    (hA : A.rTensor N t = 0) (hB : B.rTensor N t = 0) : (A.prod B).rTensor N t = 0 := by
  have h : A.prod B = LinearMap.inl ℂ M' N' ∘ₗ A + LinearMap.inr ℂ M' N' ∘ₗ B :=
    LinearMap.ext fun x => by simp
  rw [h, LinearMap.rTensor_add, LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, hA, hB, map_zero, map_zero, add_zero]

/-- If `1 ⊗ A` and `1 ⊗ B` kill a tensor, then so does the pair of `A` and `B`. -/
theorem lTensor_prod_eq_zero {A : M →ₗ[ℂ] M'} {B : M →ₗ[ℂ] N'} {t : N ⊗[ℂ] M}
    (hA : A.lTensor N t = 0) (hB : B.lTensor N t = 0) : (A.prod B).lTensor N t = 0 := by
  have h : A.prod B = LinearMap.inl ℂ M' N' ∘ₗ A + LinearMap.inr ℂ M' N' ∘ₗ B :=
    LinearMap.ext fun x => by simp
  rw [h, LinearMap.lTensor_add, LinearMap.lTensor_comp, LinearMap.lTensor_comp, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, hA, hB, map_zero, map_zero, add_zero]

/-- If `A` kills only the multiples of `v` and `B` those of `w`, then `A ⊗ 1` and `1 ⊗ B` together
kill only the multiples of `v ⊗ w`. -/
theorem eq_smul_tmul {A : M →ₗ[ℂ] M'} {B : N →ₗ[ℂ] N'} {v : M} {w : N}
    (hA : ∀ x, A x = 0 → ∃ a : ℂ, x = a • v) (hB : ∀ y, B y = 0 → ∃ a : ℂ, y = a • w)
    {t : M ⊗[ℂ] N} (h₁ : A.rTensor N t = 0) (h₂ : B.lTensor M t = 0) :
    ∃ a : ℂ, t = a • v ⊗ₜ w := by
  obtain ⟨y, rfl⟩ := exists_tmul_of_rTensor_eq_zero hA h₁
  by_cases hv : v = 0
  · exact ⟨0, by rw [hv, zero_tmul, zero_smul]⟩
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  have h := congrArg (fun t => TensorProduct.lid ℂ _ (f.rTensor N' t)) h₂
  simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hf, one_smul,
    map_zero] at h
  obtain ⟨a, rfl⟩ := hB y h
  exact ⟨a, tmul_smul a v w⟩

end ComplementaryLemmas.RationalCFT
