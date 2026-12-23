import Canon.Algebra.Lie.BracketKernel
import Canon.Lemmas.Algebra.Lie.TensorBracket
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Flat.Basic

/-!
# Tests for the kernel of the bracket map of a free Lie algebra

An element of `H ⊗ L(H)` lies in `D_k(H)` exactly when it is a sum `∑_x a_x ⊗ m_x` with all `m_x`
homogeneous of degree `k` and `∑_x ⁅a_x, m_x⁆ = 0`; `D_k(H)` is the image, under an injective map,
of the kernel of a map from `H ⊗ L_k(H)` to `L_{k+1}(H)`. The symmetric tensors
`a_i ⊗ a_j + a_j ⊗ a_i` and `a_i ⊗ a_i` lie in `D_1(H)` and the Jacobi tensor of three generators
lies in `D_2(H)`, while `a_i ⊗ a_j` for `i ≠ j` does not lie in `D_1(H)`, the tensor `a_i ⊗ a_i`
lies in no `D_k(H)` with `k ≠ 1`, and `D_0(H)` is zero.
-/

noncomputable section

open TensorProduct

namespace FreeLieAlgebra

namespace BracketKernelTest

variable {R : Type*} [CommRing R] {X : Type*}

private theorem generators_single (x : X) (c : R) :
    generators R X (Finsupp.single x c) = c • of R x := by
  simp [generators]

private theorem bracketMap_tmul (M : Submodule R (FreeLieAlgebra R X)) (a : X →₀ R) (y : M) :
    bracketMapB R X M (a ⊗ₜ[R] y) = ⁅generators R X a, (y : FreeLieAlgebra R X)⁆ := by
  simp [bracketMapB]

private theorem bracketMap_eq (M : Submodule R (FreeLieAlgebra R X)) (w : (X →₀ R) ⊗[R] M) :
    bracketMapB R X M w = tensorBracket R X (LinearMap.lTensor (X →₀ R) M.subtype w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => rw [bracketMap_tmul, LinearMap.lTensor_tmul, tensorBracket_tmul]; rfl
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

private theorem tensorBracket_eq_zero {k : ℕ} {z : (X →₀ R) ⊗[R] FreeLieAlgebra R X}
    (hz : z ∈ bracketKernelB R X k) : tensorBracket R X z = 0 := by
  obtain ⟨w, hw, rfl⟩ := hz
  rw [← bracketMap_eq]
  exact hw

private theorem tensorCoord_mem {k : ℕ} {z : (X →₀ R) ⊗[R] FreeLieAlgebra R X}
    (hz : z ∈ bracketKernelB R X k) (x : X) : tensorCoord R X x z ∈ gradedPart R X k := by
  obtain ⟨w, -, rfl⟩ := hz
  exact tensorCoord_lTensor_mem _ x w

/-- An element of `H ⊗ L(H)` lies in `D_k(H)` exactly when it is a sum `∑_x a_x ⊗ m_x` with all
`m_x` in `L_k(H)` whose bracket `∑_x ⁅a_x, m_x⁆` vanishes: `D_k(H)` is the kernel of the bracket
map on `H ⊗ L_k(H)`. -/
theorem mem_bracketKernel_iff (k : ℕ) (z : (X →₀ R) ⊗[R] FreeLieAlgebra R X) :
    z ∈ bracketKernelB R X k ↔ ∃ f : X →₀ gradedPart R X k,
      z = (f.sum fun x m => Finsupp.single x (1 : R) ⊗ₜ[R] (m : FreeLieAlgebra R X)) ∧
      (f.sum fun x m => ⁅of R x, (m : FreeLieAlgebra R X)⁆) = 0 := by
  classical
  have key : ∀ f : X →₀ gradedPart R X k,
      bracketMapB R X (gradedPart R X k)
        (f.sum fun x m => Finsupp.single x (1 : R) ⊗ₜ[R] m) =
        f.sum fun x m => ⁅of R x, (m : FreeLieAlgebra R X)⁆ := by
    intro f
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [bracketMap_tmul, generators_single, one_smul]
  have key2 : ∀ f : X →₀ gradedPart R X k,
      LinearMap.lTensor (X →₀ R) (gradedPart R X k).subtype
        (f.sum fun x m => Finsupp.single x (1 : R) ⊗ₜ[R] m) =
        f.sum fun x m => Finsupp.single x (1 : R) ⊗ₜ[R] (m : FreeLieAlgebra R X) := by
    intro f
    rw [Finsupp.sum, map_sum]
    rfl
  constructor
  · rintro ⟨w, hw, rfl⟩
    set f := finsuppScalarLeft R (gradedPart R X k) X w with hf
    have hwf : w = f.sum fun x m => Finsupp.single x (1 : R) ⊗ₜ[R] m := by
      have h1 : w = (finsuppScalarLeft R (gradedPart R X k) X).symm f := by
        rw [hf, LinearEquiv.symm_apply_apply]
      rw [h1]
      conv_lhs => rw [← Finsupp.sum_single f]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [finsuppScalarLeft_symm_apply_single]
    refine ⟨f, ?_, ?_⟩
    · rw [hwf, key2]
    · rw [← key, ← hwf]
      exact hw
  · rintro ⟨f, rfl, hf⟩
    refine ⟨f.sum fun x m => Finsupp.single x (1 : R) ⊗ₜ[R] m, ?_, key2 f⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, key, hf]

/-- A finite sum `∑_i a_{x_i} ⊗ y_i` with all `y_i` homogeneous of degree `k` lies in `D_k(H)`
exactly when `∑_i ⁅a_{x_i}, y_i⁆ = 0`. -/
theorem sum_tmul_mem_bracketKernel_iff {ι : Type*} (s : Finset ι) (x : ι → X)
    (y : ι → FreeLieAlgebra R X) (k : ℕ) (hy : ∀ i ∈ s, y i ∈ gradedPart R X k) :
    ∑ i ∈ s, Finsupp.single (x i) (1 : R) ⊗ₜ[R] y i ∈ bracketKernelB R X k ↔
      ∑ i ∈ s, ⁅of R (x i), y i⁆ = 0 := by
  constructor
  · intro h
    have h' := tensorBracket_eq_zero h
    rw [map_sum] at h'
    rw [← h']
    exact Finset.sum_congr rfl fun i _ => (tensorBracket_single_tmul _ _).symm
  · intro h
    refine ⟨∑ i ∈ s.attach, Finsupp.single (x i) (1 : R) ⊗ₜ[R]
      (⟨y i, hy i i.2⟩ : gradedPart R X k), ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum, ← h, ← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bracketMap_tmul, generators_single, one_smul]
    · rw [map_sum, ← Finset.sum_attach s]
      exact Finset.sum_congr rfl fun i _ => rfl

/-- The source's form: `D_k(H)` is the image, under the injective map induced by the inclusion
of `L_k(H)`, of the kernel of a linear map from `H ⊗ L_k(H)` to `L_{k+1}(H)` that sends
`a_x ⊗ m` to `⁅a_x, m⁆`. -/
theorem bracketKernel_eq_map_ker (k : ℕ) :
    Function.Injective (LinearMap.lTensor (X →₀ R) (gradedPart R X k).subtype) ∧
    ∃ φ : (X →₀ R) ⊗[R] gradedPart R X k →ₗ[R] gradedPart R X (k + 1),
      (∀ (x : X) (m : gradedPart R X k),
        (φ (Finsupp.single x (1 : R) ⊗ₜ[R] m) : FreeLieAlgebra R X) =
          ⁅of R x, (m : FreeLieAlgebra R X)⁆) ∧
      bracketKernelB R X k =
        (LinearMap.ker φ).map (LinearMap.lTensor (X →₀ R) (gradedPart R X k).subtype) := by
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _), ?_⟩
  have hmem : ∀ w : (X →₀ R) ⊗[R] gradedPart R X k,
      bracketMapB R X (gradedPart R X k) w ∈ gradedPart R X (k + 1) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul a m =>
      rw [bracketMap_tmul, add_comm]
      refine lie_mem_gradedPart ?_ m.2
      induction a using Finsupp.induction_linear with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | single x c =>
        rw [generators_single]
        exact Submodule.smul_mem _ c (of_mem_gradedPart_one x)
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  refine ⟨(bracketMapB R X (gradedPart R X k)).codRestrict _ hmem, fun x m => ?_, ?_⟩
  · rw [LinearMap.codRestrict_apply, bracketMap_tmul, generators_single, one_smul]
  · rw [LinearMap.ker_codRestrict, bracketKernelB]

/-- The symmetric tensor `a_i ⊗ a_j + a_j ⊗ a_i` lies in `D_1(H)`. -/
theorem single_tmul_of_add_mem_bracketKernel_one (i j : X) :
    Finsupp.single i (1 : R) ⊗ₜ[R] of R j + Finsupp.single j (1 : R) ⊗ₜ[R] of R i ∈
      bracketKernelB R X 1 := by
  have h := (sum_tmul_mem_bracketKernel_iff (R := R) (Finset.univ : Finset (Fin 2)) ![i, j]
    ![of R j, of R i] 1 (by
      intro a _
      fin_cases a
      · exact of_mem_gradedPart_one j
      · exact of_mem_gradedPart_one i)).mpr (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← lie_skew (of R j) (of R i), add_neg_cancel])
  rw [Fin.sum_univ_two] at h
  exact h

/-- The tensor `a_i ⊗ a_i` lies in `D_1(H)`. -/
theorem single_tmul_of_self_mem_bracketKernel_one (i : X) :
    Finsupp.single i (1 : R) ⊗ₜ[R] of R i ∈ bracketKernelB R X 1 := by
  have h := (sum_tmul_mem_bracketKernel_iff (R := R) (Finset.univ : Finset (Fin 1)) ![i]
    ![of R i] 1 (by
      intro a _
      fin_cases a
      exact of_mem_gradedPart_one i)).mpr (by
      rw [Fin.sum_univ_one]
      exact lie_self _)
  rw [Fin.sum_univ_one] at h
  exact h

/-- For two different generators the tensor `a_i ⊗ a_j` does not lie in `D_1(H)`: its bracket
`⁅a_i, a_j⁆` is not zero. -/
theorem single_tmul_of_notMem_bracketKernel_one [Nontrivial R] {i j : X} (hij : i ≠ j) :
    Finsupp.single i (1 : R) ⊗ₜ[R] of R j ∉ bracketKernelB R X 1 := by
  intro h
  have h' := tensorBracket_eq_zero h
  rw [tensorBracket_single_tmul] at h'
  exact lie_of_of_ne_zero hij h'

/-- The Jacobi tensor `a_i ⊗ ⁅a_j, a_k⁆ + a_j ⊗ ⁅a_k, a_i⁆ + a_k ⊗ ⁅a_i, a_j⁆` of three generators
lies in `D_2(H)`. -/
theorem jacobi_mem_bracketKernel_two (i j k : X) :
    Finsupp.single i (1 : R) ⊗ₜ[R] ⁅of R j, of R k⁆ +
      Finsupp.single j (1 : R) ⊗ₜ[R] ⁅of R k, of R i⁆ +
      Finsupp.single k (1 : R) ⊗ₜ[R] ⁅of R i, of R j⁆ ∈ bracketKernelB R X 2 := by
  have h := (sum_tmul_mem_bracketKernel_iff (R := R) (Finset.univ : Finset (Fin 3)) ![i, j, k]
    ![⁅of R j, of R k⁆, ⁅of R k, of R i⁆, ⁅of R i, of R j⁆] 2 (by
      intro a _
      fin_cases a
      · exact lie_mem_gradedPart (p := 1) (q := 1) (of_mem_gradedPart_one j)
          (of_mem_gradedPart_one k)
      · exact lie_mem_gradedPart (p := 1) (q := 1) (of_mem_gradedPart_one k)
          (of_mem_gradedPart_one i)
      · exact lie_mem_gradedPart (p := 1) (q := 1) (of_mem_gradedPart_one i)
          (of_mem_gradedPart_one j))).mpr (by
      rw [Fin.sum_univ_three]
      exact lie_jacobi _ _ _)
  rw [Fin.sum_univ_three] at h
  exact h

/-- The degree matters: the tensor `a_i ⊗ a_i`, which lies in `D_1(H)`, lies in no `D_k(H)` with
`k ≠ 1`. -/
theorem single_tmul_of_self_notMem_bracketKernel [Nontrivial R] (i : X) {k : ℕ} (hk : k ≠ 1) :
    Finsupp.single i (1 : R) ⊗ₜ[R] of R i ∉ bracketKernelB R X k := by
  intro h
  have h' := tensorCoord_mem h i
  rw [tensorCoord_single_tmul_self] at h'
  exact of_notMem_gradedPart i hk h'

/-- There are no Lie polynomials of degree zero, so `D_0(H)` is zero. -/
theorem bracketKernel_zero : bracketKernelB R X 0 = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨f, rfl, -⟩ := (mem_bracketKernel_iff 0 z).mp hz
  have hf : f = 0 := by
    ext x
    have h := (Submodule.mem_bot R).mp ((gradedPart_zero (R := R) (X := X)).le (f x).2)
    rw [Finsupp.zero_apply, h]
    rfl
  rw [hf, Finsupp.sum_zero_index]
  exact Submodule.zero_mem _

end BracketKernelTest

end FreeLieAlgebra

end
