/-
Strongly continuous one-parameter unitary groups and their generators.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.LinearPMap

/-!
# Strongly continuous one-parameter unitary groups

By Stone's theorem these groups are the exponentials `exp (i t A)` of the self-adjoint operators
`A`, and `A` is recovered as the generator of the group.

## Main definitions

* `UnitaryGroup U`: `U` is a strongly continuous one-parameter group of isometries.
* `UnitaryGroup.generator U`: the operator `A` with `U t = exp (i t A)`.
-/

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A strongly continuous one-parameter unitary group on `H`: a family `U t`, `t` real, of linear
isometries with `U 0 = 1` and `U (s + t) = U s * U t`, continuous at every vector. Each `U t` is
then unitary, with inverse `U (-t)`.

Original citation: Reed, Simon, Methods of Modern Mathematical Physics I.
See more: standard notion (Genoud, Spectral Theory (TU Delft lecture notes, 2017), Definitions 4.1.1, 4.1.2;
Theorem 4.1.3; Hunter, Notes on Partial Differential Equations; Naaijkens, Quantum Spin Systems on
Infinite Lattices, arXiv:1311.2717) -/
structure UnitaryGroup (U : ℝ → H →L[ℂ] H) : Prop where
  /-- The group starts at the identity. -/
  map_zero : U 0 = 1
  /-- The group law. -/
  map_add : ∀ s t, U (s + t) = U s * U t
  /-- Every member is an isometry. -/
  norm_map : ∀ t x, ‖U t x‖ = ‖x‖
  /-- Strong continuity. -/
  continuous : ∀ x, Continuous fun t => U t x

namespace UnitaryGroup

/-- The generator `A` of a one-parameter group `U`, so that `U t = exp (i t A)`: the operator
`x ↦ -i (d/dt) U t x` at `t = 0`, on the vectors for which this derivative exists.

Original citation: Reed, Simon, Methods of Modern Mathematical Physics I.
See more: standard notion (Genoud, Spectral Theory (TU Delft lecture notes, 2017), Definitions 4.1.1, 4.1.2;
Theorem 4.1.3; Hunter, Notes on Partial Differential Equations; Naaijkens, Quantum Spin Systems on
Infinite Lattices, arXiv:1311.2717)
Convention: the sign is that of exp(itA), so the derivative is multiplied by -i. -/
def generator (U : ℝ → H →L[ℂ] H) : H →ₗ.[ℂ] H where
  domain :=
    { carrier := {x | DifferentiableAt ℝ (fun t => U t x) 0}
      add_mem' := fun {x y} hx hy => by
        simpa only [Set.mem_ofPred_eq, _root_.map_add] using hx.fun_add hy
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, _root_.map_zero]
        exact differentiableAt_const (0 : H)
      smul_mem' := fun c {x} hx => by
        simpa only [Set.mem_ofPred_eq, map_smul] using hx.fun_const_smul c }
  toFun :=
    { toFun := fun x => -Complex.I • deriv (fun t => U t (x : H)) 0
      map_add' := fun x y => by
        rw [← smul_add]
        congr 1
        simp only [Submodule.coe_add, _root_.map_add]
        exact (show HasDerivAt (fun t => U t (x : H) + U t (y : H)) _ 0 from
          x.2.hasDerivAt.add y.2.hasDerivAt).deriv
      map_smul' := fun c x => by
        rw [RingHom.id_apply, smul_comm c (-Complex.I)]
        congr 1
        simp only [SetLike.val_smul, map_smul]
        exact deriv_fun_const_smul c x.2 }

end UnitaryGroup
