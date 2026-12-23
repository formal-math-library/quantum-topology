import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

universe u

open CategoryTheory Simplicial

namespace SSet

/-- A map of simplicial sets `p : X ⟶ Y` is called an *isofibration* when it is an inner fibration
and, for every vertex `x₀` of `X` and every edge `g : p x₀ ⟶ y₁` of `Y` that is invertible
(its class in the homotopy category `τ₁ Y` is an isomorphism), there is an invertible edge
`f : x₀ ⟶ x₁` of `X` with `p f = g`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.15.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.2.7; Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820.
Catalogue: ht-def-isofibration. -/
class Isofibration {X Y : SSet.{u}} (p : X ⟶ Y) : Prop extends InnerFibration p where
  /-- Every invertible edge `g : p x₀ ⟶ y₁` of the target lifts to an invertible edge of the
  source with domain `x₀`.
  Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.15.
  See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024),
  Definition 6.2.7; Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820.
  Catalogue: ht-def-isofibration. -/
  exists_isIso_lift (x₀ : X _⦋0⦌) {y₁ : Y _⦋0⦌} (g : Edge (p.app _ x₀) y₁) :
    IsIso (Truncated.HomotopyCategory.homMk g.toTruncated) →
      ∃ (x₁ : X _⦋0⦌) (f : Edge x₀ x₁),
        IsIso (Truncated.HomotopyCategory.homMk f.toTruncated) ∧ p.app _ f.edge = g.edge

end SSet
