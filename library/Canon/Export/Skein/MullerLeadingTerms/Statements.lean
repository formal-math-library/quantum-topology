import Canon.Export.Skein.LeadingTerm
import Canon.Export.Skein.PlusStated
import Canon.Export.Skein.ShiftedLift
import Canon.Export.Skein.SimpleDiagramTangle
import Canon.Export.Skein.VerticalLift
import Canon.Export.Surface.NormalColouring
import Canon.Skein.MarkedSurface
import Canon.Skein.Muller.Cluster
import Canon.Skein.MullerAlgebra
import Canon.Skein.MullerBasis
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The leading-term criterion for Muller's skein algebra

A map of Muller's skein algebra to a quantum torus is injective when its values on crossingless
diagrams are read off, up to units, from an invariant whose values on diagrams in normal position
have the numbers of crossings with the edges as invertible leading exponents.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- Let `S` be a marked surface, `U` the complement of the marked points, `Δ` a triangulation, `k`
a commutative ring and `v` a unit; let `μ` be an algebra map from Muller's skein algebra to the
Chekhov–Fock torus and `Φ` an isotopy invariant of stated tangles in `U`. Assume that `μ` takes
the class of the tangle of a simple diagram to a unit multiple of `Φ` of each of its shifted lifts
against the boundary orientation that is positively ordered, and that `Φ` of every such lift in
normal position has an invertible leading term whose exponent is the vector of its crossing
numbers with the edges. Then `μ` is injective, and the classes of simple multicurves, one ordered
version for each, are linearly independent.

Catalogue: qt-thm-w-export-mulleralgebra-injective-of-shiftvalue
Convention: q = v ^ 2; the opposite torus at v⁻¹ is the torus at v; ideal triangles are Δ's; punctures are boundary marked points, slid against the boundary orientation as in normal position; any order of ends at a marked point replaces simultaneous heights (powers of v); hypotheses weakened to simple diagrams. -/
theorem mullerSkein_injective_of_leadingTerm
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] (U : TopologicalSpace.Opens S)
    (MS : Skein.MarkedSurface S (U : Set S)ᶜ) {F E : Type*} [Fintype F] [Fintype E]
    (Δ : Surface.IdealTriangulation U F E)
    (hΔ : Skein.MullerSkein.IsTriangulation MS.orientation Δ)
    (oU : Manifold.Orientation (𝓡∂ 2) U) (hoU : oU.Preserves MS.orientation Subtype.val)
    (k : Type*) [CommRing k] (v : kˣ)
    (μ : Skein.MullerSkein MS.orientation ((U : Set S)ᶜ) k (v ^ 2) →ₐ[k]
      Skein.ChekhovFock k v Δ.side)
    (Φ : Skein.StatedSurfaceTangle (𝓡∂ 2) U → Skein.ChekhovFock k v Δ.side)
    (hiso : IsIsotopyInvariant Φ)
    (hshift : ∀ (T : Skein.MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ))
      (T' : Skein.StatedSurfaceTangle (𝓡∂ 2) U) (n : ℕ) (loop : Fin n → Bool) (x : Fin n → ℝ → S),
      IsSimpleDiagramTangle T loop x → IsShiftedLift (-MS.orientation) T T' →
      T'.IsPositivelyOrdered oU → ∃ c : k, IsUnit c ∧
        μ (Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) T) = c • Φ T')
    (hlead : ∀ (T' : Skein.StatedSurfaceTangle (𝓡∂ 2) U) (n : ℕ) (loop : Fin n → Bool)
      (y : Fin n → ℝ → U),
      IsVerticalLift T' loop y → IsPlusStated T' → T'.IsPositivelyOrdered oU →
      IsTriangleNormal Δ (tangleShadow T') →
      HasInvertibleLeadingTerm v Δ.side (Φ T') (edgeCrossingNumbers Δ (tangleShadow T'))) :
    Function.Injective μ ∧
      ∀ (m : ℕ) (c : Fin m → Skein.SimpleMulticurveClass (𝓡∂ 2) ((U : Set S)ᶜ))
        (T : Fin m → Skein.MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)),
        Function.Injective c → (∀ j, IsClassLift (T j) (c j)) →
        LinearIndependent k
          fun j => Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) (T j) :=
  sorry

end Export
