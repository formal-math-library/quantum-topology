/-
Ideals of one factor inside a tensor product of algebras, read off by slices.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# An ideal of one factor of a tensor product

Over a field an element of `X ⊗ Y` lies in `L ⊗ Y` exactly when all its slices along functionals
of `Y` lie in `L`.

## Main statements

* `FloerLinks.Webster.mem_tensorIdeal_iff`: membership by slices.
-/

noncomputable section

namespace FloerLinks.Webster

open scoped TensorProduct

variable {k : Type*} [Field k] {X Y : Type*} [Ring X] [Algebra k X] [Ring Y] [Algebra k Y]

/-- The slice of a tensor along a functional of the second factor. -/
def rightSlice (φ : Y →ₗ[k] k) : X ⊗[k] Y →ₗ[k] X :=
  (TensorProduct.rid k X).toLinearMap.comp (LinearMap.lTensor X φ)

/-- The slice of a pure tensor. -/
@[simp] theorem rightSlice_tmul (φ : Y →ₗ[k] k) (x : X) (y : Y) :
    rightSlice φ (x ⊗ₜ[k] y) = φ y • x := by
  simp [rightSlice]

/-- The tensors of an ideal with the second factor. -/
def tensorIdeal (L : Ideal X) : Submodule k (X ⊗[k] Y) :=
  Submodule.span k {d | ∃ l ∈ L, ∃ y : Y, l ⊗ₜ[k] y = d}

/-- A pure tensor with first factor in the ideal. -/
theorem tmul_mem_tensorIdeal {L : Ideal X} {l : X} (hl : l ∈ L) (y : Y) :
    l ⊗ₜ[k] y ∈ tensorIdeal (k := k) L :=
  Submodule.subset_span ⟨l, hl, y, rfl⟩

/-- **Membership by slices.** -/
theorem mem_tensorIdeal_iff {L : Ideal X} {d : X ⊗[k] Y} :
    d ∈ tensorIdeal L ↔ ∀ φ : Y →ₗ[k] k, rightSlice φ d ∈ L := by
  classical
  refine ⟨fun hd φ => ?_, fun h => ?_⟩
  · induction hd using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l, hl, y, rfl⟩ := hz
      rw [rightSlice_tmul, Algebra.smul_def]
      exact L.mul_mem_left _ hl
    | zero => simp
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul c z _ hz => rw [map_smul, Algebra.smul_def]; exact L.mul_mem_left _ hz
  let b := Module.Basis.ofVectorSpace k Y
  let e := TensorProduct.equivFinsuppOfBasisRight (M := X) b
  have key : ∀ i, rightSlice (b.coord i) d = e d i := fun i => by
    clear h
    induction d using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [e]
    | add z z' hz hz' => simp [hz, hz']
  rw [← e.symm_apply_apply d, TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  exact sum_mem fun i _ => tmul_mem_tensorIdeal (key i ▸ h _) _

/-- Slices take multiplication by a pure tensor on the right to the first factor. -/
theorem rightSlice_mul_tmul (φ : Y →ₗ[k] k) (d : X ⊗[k] Y) (x : X) (y : Y) :
    rightSlice φ (d * (x ⊗ₜ[k] y)) = rightSlice (φ.comp (LinearMap.mulRight k y)) d * x := by
  induction d using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add z z' hz hz' => simp [add_mul, hz, hz']

/-- The tensors of a two-sided ideal are closed under multiplication from the left. -/
theorem mul_mem_tensorIdeal {L : Ideal X} (a : X ⊗[k] Y) {d : X ⊗[k] Y}
    (hd : d ∈ tensorIdeal L) : a * d ∈ tensorIdeal L := by
  induction hd using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, y, rfl⟩ := hz
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul_mem_tensorIdeal (L.mul_mem_left _ hl) _
    | add z z' hz hz' => rw [add_mul]; exact add_mem hz hz'
  | zero => simp
  | add z z' _ _ hz hz' => rw [mul_add]; exact add_mem hz hz'
  | smul c z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz

/-- The tensors of a two-sided ideal are closed under multiplication from the right. -/
theorem tensorIdeal_mul_mem {L : Ideal X} [L.IsTwoSided] {d : X ⊗[k] Y}
    (hd : d ∈ tensorIdeal L) (a : X ⊗[k] Y) : d * a ∈ tensorIdeal L := by
  induction hd using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, y, rfl⟩ := hz
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul_mem_tensorIdeal (L.mul_mem_right _ hl) _
    | add z z' hz hz' => rw [mul_add]; exact add_mem hz hz'
  | zero => simp
  | add z z' _ _ hz hz' => rw [add_mul]; exact add_mem hz hz'
  | smul c z _ hz => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hz

end FloerLinks.Webster

end
