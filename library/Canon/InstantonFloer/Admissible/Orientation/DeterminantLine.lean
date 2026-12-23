/-
The two orientations of the determinant line of an elliptic operator over the cylinder on a closed
3-manifold.
-/
import Canon.InstantonFloer.Admissible.Orientation.SobolevSections

/-!
# Orientations of determinant lines over `ℝ × M`

The determinant line of an elliptic operator over the cylinder on a closed 3-manifold is the top
exterior power of its kernel times the dual of that of its cokernel.  Its two orientations are given
by framings, borders that make the operator invertible.  If the operator is onto, they are those of
its kernel.

## Main definitions

* `InstantonFloer.Admissible.DetOrientation`: the orientations of the determinant line.
* `InstantonFloer.Admissible.DetOrientation.IsGivenBy`: the orientation of a framing.
* `InstantonFloer.Admissible.DetOrientation.IsGivenByKernel`: the orientation of a basis of the
  kernel.
-/

open scoped Topology
open Filter InstantonWeb
open SingularInstanton (Border)

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  (P : BifoldBundle A) (D : (ℝ → FramePair A) → ℝ → FramePair A)

/-- **The orientations of the determinant line** of the operator `D` from `exp (-ε t) L²₁` to
`exp (-ε t) L²` for small `ε > 0`.  On a closed 3-manifold they are the two orientations of the line
`Λ^max (ker D) ⊗ (Λ^max (coker D))^*` for every Fredholm operator `D` of first order, by
`InstantonFloer.Admissible.DetOrientation.existsUnique_equiv_ray_of_fredholm`.  A framing of `D`
orients the line, and two framings orient it in the same way if their relative sign is one.  For the
operators of the source, those of critical connections and of trajectories with a link as singular
set, they are for every small `ε` the orientations of `Λ^max (ker D) ⊗ (Λ^max (coker D))^*`:
`InstantonFloer.Admissible.DetOrientation.exists_equiv_detLine`.

See more: kronheimer-mrowka-unknot-detector p.63 ; kronheimer-mrowka-knots-sutures-excision p.5
Convention: `D` is any operator, as the source orients several: those of the generators and those along trajectories; a framing adds unknowns and equations that make `D` invertible, for all small weights at once; an operator that is not Fredholm has no orientation. -/
def DetOrientation : Type _ :=
  Quot fun b b' : {b : Border (ℝ → FramePair A) (ℝ → FramePair A) // IsFraming P D b} =>
    HasRelSign P D b b' 1

namespace DetOrientation

variable {P D} (o : DetOrientation P D)

/-- The framing `b` gives the orientation `o`. -/
def IsGivenBy (b : Border (ℝ → FramePair A) (ℝ → FramePair A)) : Prop :=
  ∃ h : IsFraming P D b, Quot.mk _ ⟨b, h⟩ = o

/-- **The orientation given by a basis of the kernel.**  The operator `D` from `exp (-ε t) L²₁` to
`exp (-ε t) L²` is onto for small `ε > 0`, the solutions `v` of `D u = 0` are a basis of its kernel,
and `o` is the orientation that they give the determinant line, which is then the top exterior power
of the kernel: that of the framings by equations alone which are positive on `v`. So `v` gives an
orientation exactly when `D` is onto and `v` is a basis of its kernel for all small weights
(`InstantonFloer.Admissible.DetOrientation.exists_isGivenByKernel_iff`), and another basis gives the
same one exactly when the change of bases has positive determinant
(`InstantonFloer.Admissible.DetOrientation.IsGivenByKernel.iff_det_pos`). In the top exterior power
it is the orientation of the wedge product of `v`
(`InstantonFloer.Admissible.DetOrientation.isGivenByKernel_iff_rayOfNeZero`).

See more: kronheimer-mrowka-unknot-detector p.35 ; standard
Convention: the solutions `v` are smooth and decay exponentially at both ends, as does all of the kernel along a trajectory between non-degenerate critical points. -/
def IsGivenByKernel {k : ℕ} (v : Fin k → ℝ → FramePair A) : Prop :=
  (∀ j, v j ∈ cylinderSections P ∧ D (v j) = 0 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (Submodule.Quotient.mk (v j) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
      extend P ε D (Submodule.Quotient.mk (v j)) = 0) ∧
  ∃ b, o.IsGivenBy b ∧ b.m = 0 ∧
    ∃ h : b.n = k, 0 < (Matrix.of fun i j => b.Q (v j) (Fin.cast h.symm i)).det

end DetOrientation

end InstantonFloer.Admissible
