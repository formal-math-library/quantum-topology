/-
The decoration of a surface in the sense of Blanchet, Costantino, Geer and Patureau-Mirand:
base points, coloured framed points, a cohomology class and a Lagrangian subspace.
-/
import Canon.CGP.DecoratedSurface

/-!
# The decoration of a surface

A decorated surface of Blanchet, Costantino, Geer and Patureau-Mirand is a quadruple
`(Σ, {p₁, …, p_k}, ω, L)`: a closed oriented surface whose components are ordered and carry a
base point each, finitely many framed signed points coloured by homogeneous weight modules of
the unrolled quantum group, a class of the complement of these points relative to the base
points with values in `ℂ / 2ℤ`, whose values on the meridians of the points are the degrees of
the colours, and a Lagrangian subspace.  This file states the condition on the quadruple; the
structure `CGP.DecoratedSurface` bundles the quadruples that satisfy it.

## Main definitions

* `CGP.IsDecoratedSurface S base marks w L`: the base points `base`, the marked points `marks`,
  the class `w` and the subspace `L` make the closed oriented surface `S` a decorated surface.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

namespace CGP

variable {r : ℕ}

/-- The quadruple `(S, marks, w, L)`, with the base points `base`, is a **decorated surface** at
level `r`, for a closed oriented surface `S`:

* the connected components of `S` are ordered, and each carries one base point: every component
  contains exactly one of the points `base i`, `i < n`;
* `marks` is a finite set of framed signed points of `S` coloured by homogeneous weight modules
  of the unrolled quantum group at level `r` (`CGP.MarkedPoint`), at pairwise distinct positions,
  none of which is a base point;
* `w` is a class of the first cohomology, with coefficients in `ℂ / 2ℤ`, of the complement of
  the marked points relative to the base points, and every marked point `p`, whose colour has
  the degree `α`, has a meridian, the boundary of a disc around `p` that contains no other marked
  point, on which `w` takes the value `α` when `p` is negative and the meridian is run in the
  positive sense, and when `p` is positive and the meridian is run in the negative sense;
* `L` is a Lagrangian subspace for the intersection form of `S`.

See more: bcgp-non-semisimple-tqft p.10
Convention: the value of `w` on the meridian run in the positive sense is asked to be `-α` at a positive point; one disc is asked for; the Lagrangian subspace of `H₁(S; ℝ)` is given by its Poincaré dual in `H¹(S; ℝ)`, Lagrangian for the form `(a, b) ↦ ⟨a ∪ b, [S]⟩`. -/
def IsDecoratedSurface (S : ClosedOrientedManifold 2) {n : ℕ} (base : Fin n → S.carrier)
    (marks : Set (MarkedPoint r S))
    (w : relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range base) 1)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) : Prop :=
  (∀ x : S.carrier, ∃! i, base i ∈ connectedComponent x) ∧
    marks.Finite ∧ Set.InjOn MarkedPoint.pt marks ∧
    (∀ i, base i ∉ MarkedPoint.pt '' marks) ∧
    (∀ p ∈ marks, ∃ (y : ↥(MarkedPoint.pt '' marks)ᶜ) (γ : Path y y),
      IsPositiveLoopAround S (MarkedPoint.pt '' marks) p.pt γ ∧
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ w =
          if p.positive then -p.degree else p.degree) ∧
    S.IsLagrangianB L

end CGP
