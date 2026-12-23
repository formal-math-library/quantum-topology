/-
The punctured torus and the holomorphic type D invariant of a manifold with torus boundary.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.TorusPart.Algebra

/-!
# Manifolds with torus boundary

The type D structure of a bordered three-manifold whose boundary is the surface of the pointed
matched circle of the torus is over the algebra of the reversed circle.  Its generators lie in the
idempotents of one pair, so that only diagrams with one strand count and it is a type D structure
over the torus algebra.  This is the invariant `CFD(M, α, β)`: the curves `α` and `β` are, up to
sign, the closed up cores of the two handles.

## Main definitions

* `BorderedFloer.puncturedTorus`: the boundary torus without the base point.
* `BorderedFloer.IsTorusCFD`: the type D invariant of a parametrised manifold, by holomorphic
  curves.
-/

open scoped Manifold ContDiff
open Set BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

namespace BorderedFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The *punctured torus* `T_M` of a three-manifold `M` with torus boundary: the boundary of `M`
without the base point `z`. It is the torus `H₁(∂M; ℝ) / H₁(∂M; ℤ)` without `0`:
`BorderedFloer.exists_homeomorph_image_eq_puncturedTorus`.

See more: hrw-bordered-floer-homology p.3
Convention: the source's torus `H₁(∂M; ℝ)/H₁(∂M; ℤ)` without `0`, in the form it is identified with there, the complement of the point `z` of `∂M`. Meant for a torus `∂M` and a point `z` on it; for other `M` and `z` the value is still `∂M` without `z`. -/
def puncturedTorus (z : M) : Set M :=
  (𝓡∂ 3).boundary M \ {z}

/-- The map `φ` of the plane and the map `ψ` of the surface of the torus circle agree on the cores
of the two handles, closed up through the centre of the marked disc.  The first core, through the
points `0` and `2` of the circle, runs backwards along the vertical axis, the second one, through
the points `1` and `3`, along the horizontal axis. -/
def AgreeOnCores (φ : ℝ × ℝ → M) (ψ : torusCircle.Surface → M) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1,
    ψ (Surface.polar torusCircle r (1 / 8)) = φ (0, -r / 2) ∧
      ψ (Surface.polar torusCircle r (3 / 8)) = φ (r / 2, 0) ∧
      ψ (Surface.polar torusCircle r (5 / 8)) = φ (0, r / 2) ∧
      ψ (Surface.polar torusCircle r (7 / 8)) = φ (-r / 2, 0)

/-- The type D structure `N` over the algebra of the reversed torus circle is the structure `X`
over the torus algebra: a generator in `ι₀` is in the idempotent of the pair `1`, one in `ι₁` in
that of the pair `0`, and the entry at `(i, j)` of a coefficient of `X` is the coefficient of `N`
at the diagram with one strand, from the point `i` to the point `j`. -/
def IsTorusPart (N : TypeDStructure (borderedDGA torusCircle.reverse)) (X : TypeD N.Gen) : Prop :=
  ∀ x, N.idem x = (if X.idem x = 0 then {1} else {0}) ∧
    ∀ y i j, (X.δ x y).1 i j = (N.δ x y).toStrands (TorusPart.oneStrand i j)

/-- The type D structure `N` is the invariant `CFD(M, α, β)` of the parametrised manifold `(M, φ)`
up to homotopy equivalence: it is homotopy equivalent to the structure over the torus algebra that
counts holomorphic curves in a provincially admissible bordered Heegaard diagram of `M`, for a
generic almost complex structure.  That structure is the part with one strand of the type D
invariant of the bordered manifold (`BorderedFloer.isTorusCFD_iff_typeDPart`).  In the diagram the
boundary is parametrised by the surface of the torus circle, preserving orientation, and the closed
up cores of its handles are `-α` and `β`. As the cores cross, this determines the orientation of `M`
(`BorderedFloer.IsTorusCFD.existsUnique_orientation`).  The diagrams with one strand are the torus
algebra (`BorderedFloer.TorusBoundaryTest.existsUnique_isTorusPart`).  The solid torus in which `α`
bounds has a generator in `ι₁` with the arrow `ρ₂₃`
(`BorderedFloer.TorusBoundaryTest.isTorusCFD_longArrow`).

See more: hrw-bordered-floer-homology p.12 ; lot-bordered-heegaard-floer p.79 ; lot-bordered-heegaard-floer p.128
Convention: a relation, as diagrams and invariance are theorems; `α`, `β` are the images of the vertical and the horizontal axis, `M` is oriented so that `φ` respects the boundary orientation; the pairs keep their numbers in the reversed circle, so `ι₀` is the idempotent of the pair `1`. -/
def IsTorusCFD [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] (φ : ℝ × ℝ → M) {G : Type*} [Fintype G]
    [DecidableEq G] (N : TypeD G) : Prop :=
  IsBorderedStructure ((𝓡∂ 3).boundary M) φ ∧
  ∃ (o : Manifold.Orientation (𝓡∂ 3) M) (ψ : torusCircle.Surface → M)
    (N' : TypeDStructure (borderedDGA torusCircle.reverse)) (X : TypeD N'.Gen),
    IsBorderedManifold torusCircle o ψ ∧ AgreeOnCores φ ψ ∧ IsTypeDRepresentative o ψ N' ∧
      IsTorusPart N' X ∧ N.IsHomotopyEquivalent X

end BorderedFloer
