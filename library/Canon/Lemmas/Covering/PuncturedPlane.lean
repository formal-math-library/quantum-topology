/-
The punctured plane is not simply connected.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# The punctured plane is not simply connected

A covering map from a path-connected space onto a simply connected space is injective, because
the monodromy of a simply connected base is trivial. The exponential `ℂ → ℂ ∖ {0}` is a covering
map that is not injective, so the punctured plane is not simply connected, although it is open and
path-connected.

## Main results

* `IsCoveringMap.injective_of_simplyConnectedSpace`: a covering map from a path-connected space
  onto a simply connected space is injective.
* `Complex.not_simplyConnectedSpace_compl_zero`: `ℂ ∖ {0}` is not simply connected.
* `Complex.isPathConnected_compl_zero`: `ℂ ∖ {0}` is path-connected.
-/

open Topology

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Over a simply connected base the monodromy along a class of loops fixes every point of the
fibre. -/
theorem monodromy_eq_self_of_simplyConnectedSpace [SimplyConnectedSpace X] (cov : IsCoveringMap p)
    {x y : X} (hxy : x = y) (c : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    (cov.monodromy c e : E) = e := by
  subst hxy
  rw [Subsingleton.elim c (Path.Homotopic.Quotient.refl x), cov.monodromy_refl]
  rfl

/-- A covering map from a path-connected space onto a simply connected space is injective. -/
theorem injective_of_simplyConnectedSpace [PathConnectedSpace E] [SimplyConnectedSpace X]
    (cov : IsCoveringMap p) : Function.Injective p := by
  intro e₀ e₁ h
  have key := cov.monodromy_eq_self_of_simplyConnectedSpace h
    ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ e₁)).map ⟨p, cov.continuous⟩)
    ⟨e₀, rfl⟩
  rw [cov.monodromy_map] at key
  exact key.symm

end IsCoveringMap

namespace Complex

/-- The punctured plane, as a subtype, is not simply connected: the exponential covers it and is
not injective. -/
theorem not_simplyConnectedSpace_ne_zero : ¬ SimplyConnectedSpace {z : ℂ // z ≠ 0} := by
  intro h
  have hinj := isCoveringMap_exp.injective_of_simplyConnectedSpace
  have h01 : (0 : ℂ) = 2 * Real.pi * I := hinj (Subtype.ext (by simp [exp_two_pi_mul_I]))
  have hre := congrArg Complex.im h01
  simp at hre

/-- The punctured plane `ℂ ∖ {0}`, as a subset, is not simply connected. -/
theorem not_simplyConnectedSpace_compl_zero : ¬ SimplyConnectedSpace (({0}ᶜ : Set ℂ)) :=
  not_simplyConnectedSpace_ne_zero

/-- The punctured plane is path-connected. -/
theorem isPathConnected_compl_zero : IsPathConnected ({0}ᶜ : Set ℂ) :=
  isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0

end Complex
