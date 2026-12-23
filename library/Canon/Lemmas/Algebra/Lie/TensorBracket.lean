import Canon.Lemmas.Algebra.Lie.FreeGraded
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Generators tensor Lie polynomials: coordinates and the bracket

For the free module `H` on `X` and the free Lie algebra `L` on `X`, an element of `H ⊗ L` has a
coordinate in `L` at every generator, and the bracket `a_x ⊗ y ↦ ⁅a_x, y⁆` is a linear map
`H ⊗ L → L`. The coordinates of an element that comes from `H ⊗ M`, for a submodule `M` of `L`,
lie in `M`; a generator is homogeneous of degree one and of no other degree.

## Main definitions

* `FreeLieAlgebra.tensorCoord R X x`: the coordinate `a ⊗ y ↦ a x • y` at the generator `x`.
* `FreeLieAlgebra.tensorBracket R X`: the bracket `a_x ⊗ y ↦ ⁅a_x, y⁆`.
-/

noncomputable section

open TensorProduct

namespace FreeLieAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

/-- The coordinate of an element of `H ⊗ L` at the generator `x`: the linear map
`a ⊗ y ↦ a x • y`. -/
def tensorCoord (x : X) : (X →₀ R) ⊗[R] FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X :=
  TensorProduct.lift ((LinearMap.lsmul R (FreeLieAlgebra R X)).comp (Finsupp.lapply x))

/-- The bracket `H ⊗ L → L`, the linear map `a_x ⊗ y ↦ ⁅a_x, y⁆`. -/
def tensorBracket : (X →₀ R) ⊗[R] FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X :=
  TensorProduct.lift
    ((LieModule.toEnd R (FreeLieAlgebra R X) (FreeLieAlgebra R X) :
      FreeLieAlgebra R X →ₗ[R] Module.End R (FreeLieAlgebra R X)).comp
        (Finsupp.linearCombination R (of R)))

variable {R X}

@[simp]
theorem tensorCoord_tmul (x : X) (a : X →₀ R) (y : FreeLieAlgebra R X) :
    tensorCoord R X x (a ⊗ₜ[R] y) = a x • y := by
  simp [tensorCoord]

/-- The coordinate of `a_x ⊗ y` at `x` is `y`. -/
theorem tensorCoord_single_tmul_self (x : X) (y : FreeLieAlgebra R X) :
    tensorCoord R X x (Finsupp.single x (1 : R) ⊗ₜ[R] y) = y := by
  rw [tensorCoord_tmul, Finsupp.single_eq_same, one_smul]

/-- The coordinate of `a_x' ⊗ y` at another generator `x` is zero. -/
theorem tensorCoord_single_tmul_of_ne {x x' : X} (h : x' ≠ x) (y : FreeLieAlgebra R X) :
    tensorCoord R X x (Finsupp.single x' (1 : R) ⊗ₜ[R] y) = 0 := by
  rw [tensorCoord_tmul, Finsupp.single_eq_of_ne h.symm, zero_smul]

/-- The coordinates of an element that comes from `H ⊗ M` lie in `M`. -/
theorem tensorCoord_lTensor_mem (M : Submodule R (FreeLieAlgebra R X)) (x : X)
    (w : (X →₀ R) ⊗[R] M) :
    tensorCoord R X x (LinearMap.lTensor (X →₀ R) M.subtype w) ∈ M := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact M.zero_mem
  | tmul a y =>
    rw [LinearMap.lTensor_tmul, tensorCoord_tmul]
    exact M.smul_mem _ y.2
  | add u v hu hv => rw [map_add, map_add]; exact M.add_mem hu hv

@[simp]
theorem tensorBracket_tmul (a : X →₀ R) (y : FreeLieAlgebra R X) :
    tensorBracket R X (a ⊗ₜ[R] y) = ⁅Finsupp.linearCombination R (of R) a, y⁆ := by
  simp [tensorBracket]

/-- The bracket of `a_x ⊗ y` is `⁅a_x, y⁆`. -/
theorem tensorBracket_single_tmul (x : X) (y : FreeLieAlgebra R X) :
    tensorBracket R X (Finsupp.single x (1 : R) ⊗ₜ[R] y) = ⁅of R x, y⁆ := by
  rw [tensorBracket_tmul, Finsupp.linearCombination_single, one_smul]

/-- A generator is not homogeneous of a degree other than one. -/
theorem of_notMem_gradedPart [Nontrivial R] (x : X) {n : ℕ} (hn : n ≠ 1) :
    of R x ∉ gradedPart R X n := by
  intro h
  have h1 := toFreeAlgebra_mem_gradedPart h
  have h2 := toFreeAlgebra_mem_gradedPart (of_mem_gradedPart_one (R := R) x)
  have h3 := FreeAlgebra.eq_zero_of_mem_gradedPart_of_mem_gradedPart hn h1 h2
  rw [toFreeAlgebra_of] at h3
  exact FreeAlgebra.ι_ne_zero x h3

end FreeLieAlgebra

end
