/-
Commutator actions on an algebra of polynomials and locally finite elements.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Tactic.NoncommRing

/-!
# Locally finite elements and commutator actions

Let linear maps act on an algebra by derivations.  The elements that lie in a finite-dimensional
subspace that all maps keep form a subalgebra.  A typical action is the commutator with elements of
a Lie algebra `L → A` on a subalgebra of `A[X]`.

## Main definitions

* `ComplementaryLemmas.HbarOperators.finiteVectors`: the locally finite elements.
* `ComplementaryLemmas.HbarOperators.commutatorAction`: the commutator with the elements of a Lie algebra.
-/

noncomputable section

open Polynomial

namespace ComplementaryLemmas.HbarOperators

attribute [local instance 100] LieRing.ofAssociativeRing

section Finite

variable {k B ι : Type*} [Field k] [Ring B] [Algebra k B] (D : ι → B →ₗ[k] B)

/-- The elements that lie in a finite-dimensional subspace that all derivations `D i` keep. -/
def finiteVectors (hD : ∀ i a b, D i (a * b) = D i a * b + a * D i b) : Subalgebra k B where
  carrier := {b | ∃ V : Submodule k B, b ∈ V ∧ Module.Finite k V ∧ ∀ i, ∀ v ∈ V, D i v ∈ V}
  mul_mem' := by
    rintro a b ⟨V, ha, hV, hVD⟩ ⟨W, hb, hW, hWD⟩
    refine ⟨V * W, Submodule.mul_mem_mul ha hb, Module.Finite.iff_fg.2
      (Submodule.FG.mul (Module.Finite.iff_fg.1 hV) (Module.Finite.iff_fg.1 hW)), fun i v hv => ?_⟩
    induction hv using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [hD]
      exact add_mem (Submodule.mul_mem_mul (hVD i a ha) hb)
        (Submodule.mul_mem_mul ha (hWD i b hb))
    | add a _ b _ ha hb => rw [map_add]; exact add_mem ha hb
  add_mem' := by
    rintro a b ⟨V, ha, hV, hVD⟩ ⟨W, hb, hW, hWD⟩
    refine ⟨V ⊔ W, add_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb), inferInstance,
      fun i v hv => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (hVD i a ha)) (Submodule.mem_sup_right (hWD i b hb))
  algebraMap_mem' c := by
    refine ⟨Submodule.span k {1}, ?_, inferInstance, fun i v hv => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have h := hD i 1 1
      rw [mul_one, mul_one, one_mul, left_eq_add] at h
      rw [map_smul, h, smul_zero]
      exact zero_mem _

end Finite

section Commutator

variable {k L A : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] [Ring A] [Algebra k A]
  (S : Subalgebra k A[X]) (χ : L →ₗ⁅k⁆ A) (hχ : ∀ x, ∀ d ∈ S, C (χ x) * d - d * C (χ x) ∈ S)

/-- The action of a Lie algebra on a subalgebra of `A[X]` by commutators with constants. -/
def commutatorAction : L →ₗ⁅k⁆ Module.End k S where
  toFun x := (LinearMap.mulLeft k (C (χ x)) - LinearMap.mulRight k (C (χ x))).restrict
    (p := Subalgebra.toSubmodule S) (q := Subalgebra.toSubmodule S) (hχ x)
  map_add' x y := LinearMap.ext fun d => Subtype.ext <| by
    change C (χ (x + y)) * (d : A[X]) - d * C (χ (x + y)) =
      C (χ x) * (d : A[X]) - d * C (χ x) + (C (χ y) * (d : A[X]) - d * C (χ y))
    rw [map_add, C_add, add_mul, mul_add, add_sub_add_comm]
  map_smul' c x := LinearMap.ext fun d => Subtype.ext <| by
    change C (χ (c • x)) * (d : A[X]) - d * C (χ (c • x)) =
      c • (C (χ x) * (d : A[X]) - d * C (χ x))
    rw [map_smul, ← smul_C, smul_mul_assoc, mul_smul_comm, smul_sub]
  map_lie' {x y} := LinearMap.ext fun d => Subtype.ext <| by
    change C (χ ⁅x, y⁆) * (d : A[X]) - d * C (χ ⁅x, y⁆) =
      C (χ x) * (C (χ y) * (d : A[X]) - d * C (χ y)) - (C (χ y) * (d : A[X]) - d * C (χ y)) *
        C (χ x) - (C (χ y) * (C (χ x) * (d : A[X]) - d * C (χ x)) -
          (C (χ x) * (d : A[X]) - d * C (χ x)) * C (χ y))
    rw [LieHom.map_lie, Ring.lie_def, C_sub, C_mul, C_mul]
    noncomm_ring

/-- The Lie algebra acts by derivations. -/
theorem commutatorAction_mul (x : L) (c d : S) : commutatorAction S χ hχ x (c * d) =
    commutatorAction S χ hχ x c * d + c * commutatorAction S χ hχ x d := by
  refine Subtype.ext ?_
  change C (χ x) * ((c : A[X]) * d) - c * d * C (χ x) =
    (C (χ x) * (c : A[X]) - c * C (χ x)) * d + c * (C (χ x) * (d : A[X]) - d * C (χ x))
  noncomm_ring

/-- The actions of two commuting Lie algebras commute. -/
theorem commutatorAction_comm {M : Type*} [LieRing M] [LieAlgebra k M] (ξ : M →ₗ⁅k⁆ A)
    (hξ : ∀ x, ∀ d ∈ S, C (ξ x) * d - d * C (ξ x) ∈ S) (x : L) (y : M)
    (h : Commute (χ x) (ξ y)) (d : S) :
    commutatorAction S χ hχ x (commutatorAction S ξ hξ y d) =
      commutatorAction S ξ hξ y (commutatorAction S χ hχ x d) := by
  have hC : C (χ x) * C (ξ y) = C (ξ y) * C (χ x) := h.map C
  refine Subtype.ext ?_
  change C (χ x) * (C (ξ y) * (d : A[X]) - d * C (ξ y)) - (C (ξ y) * (d : A[X]) - d * C (ξ y)) *
      C (χ x) = C (ξ y) * (C (χ x) * (d : A[X]) - d * C (χ x)) -
        (C (χ x) * (d : A[X]) - d * C (χ x)) * C (ξ y)
  simp only [mul_sub, sub_mul, mul_assoc, ← hC]
  simp only [← mul_assoc, ← hC]
  abel

end Commutator

end ComplementaryLemmas.HbarOperators
