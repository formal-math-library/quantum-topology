/-
The quantum trace of marked skein algebras has the counts of normal links as top exponents.
-/
import Canon.Export.Skein.NormalLink
import Canon.Skein.ChekhovFock
import Canon.Skein.MarkedStackingProduct
import Canon.Surface.IdealTriangulation.Smooth
import Mathlib.Topology.Sets.Opens

/-!
# Top terms of quantum traces of normal links

The statement that the marked skein algebra of a triangulated punctured surface maps to the
Chekhov–Fock algebra so that links in normal position have their edge numbers as top exponents.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- Let `U` be a compact surface minus finitely many points, inside or on the boundary, `Δ` an
ideal triangulation of it, smooth and counterclockwise for the orientation `o`, in which no
triangle has two sides identified, and `B` a set with one point on each boundary edge and all
its points on the boundary. For a unit `w` of a field `K`, a commutative ring `R`, a unit `A` and
a ring homomorphism `φ : R → K` with `w⁻² = φ A`, there is a `φ`-semilinear ring homomorphism
`tr` from the skein algebra of the marked surface `(U, B)` at `A`, with the stacking product, to
the Chekhov–Fock algebra of `Δ` at `w` such that, for every link in normal position with numbers `n e` of points on the
edges, the value is a combination of Weyl-ordered monomials in which every exponent other than
`n` is lower, at most `n e` at each edge `e`, and the monomial of exponent `n` is the top term:
its coefficient is `1` when no two ends lie over one marked point, that is, when `n e ≤ 1` on
every boundary edge, as for all multicurves, and in general a power of `w`, since the heights of
ends over one point are free and reordering two of them multiplies the class by such a power.

Catalogue: qt-thm-w-export-exists-hastracetops
Convention: an ear is a triangle with two sides on one edge; trace data exist for every such triangulation, so are not assumed; links may end over the point of B of a boundary edge at any heights; where two ends share a point the top coefficient is a power of w, without which our reading of the text fails in Lean. -/
theorem exists_markedTrace_normalLink_top {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (U : TopologicalSpace.Opens S) (hU : (U : Set S)ᶜ.Finite)
    (o : Manifold.Orientation (𝓡∂ 2) U) (B : Set U) (hB : B ⊆ (𝓡∂ 2).boundary U)
    {F E : Type*} [Fintype F] [Fintype E] (Δ : Surface.IdealTriangulation U F E)
    (hΔ : Δ.IsSmooth (𝓡∂ 2) o) (hear : ∀ f, Function.Injective (Δ.side f))
    (hmark : ∀ e, Δ.IsBoundaryEdge e → ∃! b, b ∈ B ∧ b ∈ Δ.edgeSet e)
    {R K : Type*} [CommRing R] [Field K] (A : Rˣ) (w : Kˣ) (φ : R →+* K)
    (hw : w ^ (-2 : ℤ) = Units.map (φ : R →* K) A) :
    ∃ tr : Skein.MarkedSkeinModule o B R A →+* Skein.ChekhovFock K w Δ.side,
      (∀ (r : R) (x : Skein.MarkedSkeinModule o B R A), tr (r • x) = φ r • tr x) ∧
      (∀ x y : Skein.MarkedSkeinModule o B R A,
        tr (Skein.MarkedSkeinModule.stackingProduct o B R A x y) = tr x * tr y) ∧
      ∀ (L : {L : Set (U × ℝ) // Skein.IsMarkedLink (𝓡∂ 2) B L}) (n : E → ℕ),
        IsNormalLink Δ L n →
        ∃ r : (E → ℤ) →₀ K,
          tr (Submodule.Quotient.mk (Finsupp.single
            (@Quot.mk {L : Set (U × ℝ) // Skein.IsMarkedLink (𝓡∂ 2) B L} _ L :
              Skein.MarkedLinkClass (𝓡∂ 2) B) (1 : R))) =
            r.sum (fun y z => z • Skein.ChekhovFock.monomial w Δ.side y) ∧
          (∃ z : ℤ, r (fun e => (n e : ℤ)) = ((w ^ z : Kˣ) : K)) ∧
          ((∀ e, Δ.IsBoundaryEdge e → n e ≤ 1) → r (fun e => (n e : ℤ)) = 1) ∧
          ∀ y, r y ≠ 0 → ∀ e, y e ≤ n e :=
  sorry

end Export
