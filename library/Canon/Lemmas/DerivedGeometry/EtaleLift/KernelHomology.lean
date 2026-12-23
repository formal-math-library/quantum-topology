import Canon.DerivedGeometry.DG.Homology
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Homology of the kernel of a map of commutative dg algebras

The homology of the kernel of a map `p : S ⟶ T` is a module over `H₀(S)`.

## Main definitions

* `CommDGAlgCat.KernelHomology p n`: the homology of the kernel in degree `n`.
* `CommDGAlgCat.kernelAction p n`: the action of `H₀(S)` on it.
-/

universe u

open CategoryTheory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {S T : CommDGAlgCat.{u} k} (p : S ⟶ T) (n : ℤ)

/-- The cycles of degree `n` of the kernel. -/
def kernelCycles : Submodule k S.obj.carrier :=
  S.obj.deg n ⊓ LinearMap.ker S.obj.d ⊓ LinearMap.ker p.hom.toAlgHom.toLinearMap

/-- The boundaries of degree `n` of the kernel. -/
def kernelBoundaries : Submodule k S.obj.carrier :=
  (S.obj.deg (n + 1) ⊓ LinearMap.ker p.hom.toAlgHom.toLinearMap).map S.obj.d

/-- The homology of the kernel of `p` in degree `n`. -/
abbrev KernelHomology : Type u :=
  kernelCycles p n ⧸ (kernelBoundaries p n).comap (kernelCycles p n).subtype

variable {p n}

theorem mem_kernelCycles {z : S.obj.carrier} :
    z ∈ kernelCycles p n ↔ z ∈ S.obj.deg n ∧ S.obj.d z = 0 ∧ p.hom.toAlgHom z = 0 := by
  simp [kernelCycles, and_assoc]

theorem mem_kernelBoundaries {z : S.obj.carrier} :
    z ∈ kernelBoundaries p n ↔
      ∃ c ∈ S.obj.deg (n + 1), p.hom.toAlgHom c = 0 ∧ S.obj.d c = z := by
  simp [kernelBoundaries, and_assoc]

/-- A cycle of degree zero times a cycle of the kernel is a cycle of the kernel. -/
theorem mul_mem_kernelCycles (a : S.zeroCycles) {z : S.obj.carrier}
    (hz : z ∈ kernelCycles p n) : a.1 * z ∈ kernelCycles p n := by
  obtain ⟨hz, hdz, hpz⟩ := mem_kernelCycles.1 hz
  refine mem_kernelCycles.2 ⟨by simpa using SetLike.mul_mem_graded a.2.1 hz, ?_, ?_⟩
  · rw [S.obj.d_mul z a.2.1, a.2.2, hdz]
    simp
  · rw [map_mul, hpz, mul_zero]

/-- A cycle of degree zero times a boundary of the kernel is a boundary of the kernel. -/
theorem mul_mem_kernelBoundaries (a : S.zeroCycles) {z : S.obj.carrier}
    (hz : z ∈ kernelBoundaries p n) : a.1 * z ∈ kernelBoundaries p n := by
  obtain ⟨c, hc, hpc, rfl⟩ := mem_kernelBoundaries.1 hz
  refine mem_kernelBoundaries.2 ⟨a.1 * c, by simpa using SetLike.mul_mem_graded a.2.1 hc, ?_, ?_⟩
  · rw [map_mul, hpc, mul_zero]
  · rw [S.obj.d_mul c a.2.1, a.2.2]
    simp

/-- A boundary of degree zero times a cycle of the kernel is a boundary of the kernel. -/
theorem zeroBoundary_mul_mem_kernelBoundaries {a : S.zeroCycles} (ha : a ∈ S.zeroBoundaries)
    {z : S.obj.carrier} (hz : z ∈ kernelCycles p n) : a.1 * z ∈ kernelBoundaries p n := by
  obtain ⟨hz, hdz, hpz⟩ := mem_kernelCycles.1 hz
  obtain ⟨c, hc, hca⟩ := ha
  refine mem_kernelBoundaries.2
    ⟨c * z, by simpa [add_comm] using SetLike.mul_mem_graded hc hz, ?_, ?_⟩
  · rw [map_mul, hpz, mul_zero]
  · rw [S.obj.d_mul z hc, hca, hdz]
    simp

variable (p n) in
/-- Multiplication by cycles of degree zero on the homology of the kernel. -/
noncomputable def kernelMul : S.zeroCycles →ₐ[k] Module.End k (KernelHomology p n) where
  toFun a := Submodule.mapQ _ _
    ((LinearMap.mulLeft k a.1).restrict fun _ hz => mul_mem_kernelCycles a hz)
    fun _ hz => mul_mem_kernelBoundaries a hz
  map_one' := Submodule.linearMap_qext _ <| LinearMap.ext fun z =>
    congrArg Submodule.Quotient.mk (Subtype.ext (one_mul z.1))
  map_mul' a b := Submodule.linearMap_qext _ <| LinearMap.ext fun z =>
    congrArg Submodule.Quotient.mk (Subtype.ext (mul_assoc a.1 b.1 z.1))
  map_zero' := Submodule.linearMap_qext _ <| LinearMap.ext fun z =>
    congrArg Submodule.Quotient.mk (Subtype.ext (zero_mul z.1))
  map_add' a b := Submodule.linearMap_qext _ <| LinearMap.ext fun z =>
    congrArg Submodule.Quotient.mk (Subtype.ext (add_mul a.1 b.1 z.1))
  commutes' c := Submodule.linearMap_qext _ <| LinearMap.ext fun z =>
    congrArg Submodule.Quotient.mk (Subtype.ext
      ((Algebra.smul_def c z.1).symm : algebraMap k S.obj.carrier c * z.1 = c • z.1))

variable (p n) in
/-- The action of `H₀(S)` on the homology of the kernel. -/
noncomputable def kernelAction : S.zeroHomology →ₐ[k] Module.End k (KernelHomology p n) :=
  Ideal.Quotient.liftₐ S.zeroBoundaries (kernelMul p n) fun _ ha =>
    Submodule.linearMap_qext _ <| LinearMap.ext fun z =>
      (Submodule.Quotient.mk_eq_zero _).2 (zeroBoundary_mul_mem_kernelBoundaries ha z.2)

theorem kernelAction_mk (a : S.zeroCycles) (z : kernelCycles p n) :
    kernelAction p n (S.toZeroHomology a) (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨a.1 * z.1, mul_mem_kernelCycles a z.2⟩ :=
  rfl

end CommDGAlgCat
