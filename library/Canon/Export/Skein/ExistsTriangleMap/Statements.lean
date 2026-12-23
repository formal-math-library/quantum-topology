/-
The quantum trace of the ideal triangle on its stated skein algebra.
-/
import Canon.Export.Skein.EndStateSum
import Canon.Export.Skein.TriangleArcValue
import Canon.Skein.ChekhovFock
import Canon.Skein.StatedAlgebra
import Canon.Skein.VerticalArc
import Canon.Surface.IdealTriangle

/-!
# The quantum trace of the ideal triangle

The statement that the stated skein algebra of an ideal triangle maps to the opposite of its
Chekhov–Fock algebra by a homomorphism with the standard values on the corner arcs, which sends
every stated tangle to a multiple of the monomial of its boundary weights.
-/

open scoped Manifold ContDiff
open MulOpposite Skein

noncomputable section

namespace Export

/-- **The quantum trace of the ideal triangle.**  Let `D` with the triangulation `τ` be an ideal
triangle and `w` a unit of `R`.  Then there is an algebra homomorphism `g` from the stated skein
algebra of `D` to the opposite of the Chekhov–Fock algebra of `τ` at `w` with two properties.
A corner arc from the side `k + 1`, with state `ε₁`, to the side `k`, with state `ε₂`, goes to
`0` if `(ε₁, ε₂) = (-, +)` and otherwise to the Weyl ordered monomial with exponents `ε₁` and
`ε₂` at the edges of these two sides.  And every stated tangle `K` goes to a multiple of the
Weyl ordered monomial whose exponent at an edge is the sum of the states of the ends of `K` on
that edge.

Catalogue: qt-thm-w-export-exists-trianglemap
Convention: the parameter w⁻¹ of the stated skein algebra is the square root q^(1/2) of its quantum parameter q = A = w⁻²; the sides 0, 1, 2 follow each other counterclockwise; the monomial property is stated for every stated tangle, simple or not. -/
theorem exists_triangleMap {R : Type*} [CommRing R] (w : Rˣ) {D : Type*} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) D} {τ : Surface.IdealTriangulation D Unit (Fin 3)}
    (hτ : Surface.IsIdealTriangle o τ) :
    ∃ g : StatedSkein o R w⁻¹ →ₐ[R] (ChekhovFock R w τ.side)ᵐᵒᵖ,
      (∀ (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3),
        K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) →
        g (StatedSkein.mk o R w⁻¹ K) = op (triangleArcValue w τ.side () k ε₁ ε₂)) ∧
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) D, ∃ c : R,
        g (StatedSkein.mk o R w⁻¹ K) =
          op (c • ChekhovFock.monomial w τ.side fun e => endStateSum K (τ.edgeSet e)) :=
  sorry

end Export
