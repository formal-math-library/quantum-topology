/-
The Wilson loop observable of a connection with group `SL(2,ℂ)` on the 3-sphere along a knot, for
a character given as a function on conjugacy classes of the group.
-/
import Canon.Knot.Basic
import Canon.Manifold.ConnectionHolonomy
import Mathlib.Algebra.Group.Conj
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Instances.Matrix

/-!
# The Wilson loop observable of an `SL(2,ℂ)` connection along a knot

In Chern-Simons theory with the complex gauge group `SL(2,ℂ)` a field is a connection `A` on the
trivial bundle over the 3-sphere: a one-form with values in the Lie algebra `sl(2,ℂ)` of complex
`2 × 2` matrices of trace zero.  Its holonomy `Hol_K(A) = P exp ∮_K A` once around an oriented
knot `K` is a matrix of `SL(2,ℂ)`, determined up to conjugation.  The Wilson loop observable of
`K` for a representation `R` of `SL(2,ℂ)` is the trace of the holonomy in `R`.  For a
representation of infinite dimension this trace need not exist, and `R` enters only through its
character `χ_R`: a complex-valued function, invariant under conjugation, on a part of the group
which is stable under conjugation.  Such a function is the same as a function on a set of
conjugacy classes of the group, and it is taken in this form.  The observable is
`A ↦ χ_R(Hol_K(A))`, defined for the connections whose holonomy lies in the domain of the
character.

## Main definition

* `ChernSimons.IsWilsonLoopValue K D χ l m A w`: the Wilson loop observable `W_(l,m)(K)` of the
  knot `K` of the 3-sphere, for the character `χ l m` on the set `D l m` of conjugacy classes of
  `SL(2,ℂ)` attached to the boundary data `(l, m)`, is defined at the connection `A` and has the
  value `w` there.
-/

open scoped Manifold Real

namespace ChernSimons

/-- The **Wilson loop observable** `W_R(K)` of a knot `K` of the 3-sphere is defined at the
connection `A` and has the value `w` there: `w = χ_R(Hol_K(A))`. Here `A` is a connection with group
`SL(2,ℂ)` on the trivial bundle over the 3-sphere, a one-form with values in complex `2 × 2`
matrices, and `χ = χ_R` is the character through which the representation `R` enters: a
complex-valued function on a part of `SL(2,ℂ)` stable under conjugation, invariant under
conjugation, given as a function on the set of the conjugacy classes of the part. The source
attaches `R = R(l, m)`, of infinite dimension, to the boundary holonomy data: the eigenvalues `l`
and `m` of the longitude and meridian holonomies on the peripheral torus of the complement of `K`.
Its character is thus given as a family, `χ l m` on `D l m`, and the observable `W_{(l,m)}(K)` is
that of the member at `(l, m)`. The holonomy `Hol_K(A) = P exp ∮_K A` of `A` once around `K` is the
value at the time `2π` of the holonomy `U` of `A` along the component of `K` on `[0, 2π]`, one
period of the parametrization, which starts with `U 0 = 1` at the base point `K 0 0` and solves `U'
= A(K') U`: in the ordered exponential the later points of the knot stand to the left, and the gauge
transformations `A ↦ γ A γ⁻¹ + (dγ) γ⁻¹` conjugate the holonomy. The observable is defined at `A`
when this holonomy exists and is a matrix `g` of `SL(2,ℂ)` whose conjugacy class is in `D l m`, and
its value is then that of `χ l m` at the class of `g`. For a fixed `A` at most one `w` is a value.

See more: gukov-a-polynomial p.30
See more: gukov-a-polynomial p.15
See more: gukov-a-polynomial p.3
See more: gukov-a-polynomial p.30
Convention: the source leaves the assignment `(l,m) ↦ R(l,m)` implicit; here any family `χ l m` of invariant functions, as functions on classes. Graph of a partial function: no value if `A` has no holonomy with class in `D l m`. `A`: any field of linear maps into `2 × 2` matrices (trace `0` in the source). `U' = A(K') U`. -/
def IsWilsonLoopValue
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : ℂˣ → ℂˣ → Set (ConjClasses (Matrix.SpecialLinearGroup (Fin 2) ℂ)))
    (χ : ∀ l m, D l m → ℂ) (l m : ℂˣ)
    (A : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : Prop :=
  ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (hg : ConjClasses.mk g ∈ D l m)
    (U : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
    Manifold.IsHolonomy (𝓡 3) A 0 (2 * π) (K 0) U ∧ U (2 * π) = g ∧
      w = χ l m ⟨ConjClasses.mk g, hg⟩

end ChernSimons
