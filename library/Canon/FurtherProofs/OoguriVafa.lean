/-
The skein-valued count of the open curves with boundary on a Lagrangian.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count

/-!
# The skein-valued count of the open curves with boundary on a Lagrangian

The curves in a symplectic manifold `X` with boundary on a Lagrangian `L` are counted by their
boundaries in the skein of `L`, for each class in `H₂(X, L)` apart.  Closed components are left out.

## Main definition

* `FurtherProofs.OoguriVafa.IsOpenCurveCount`: the count for a class.
-/

open AlgebraicTopology Set SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}

/-- The bare maps of the class `A` in `H₂(X, L)` without closed components. -/
def IsOpenCurveCount.curves {L : Set X}
    (A : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2) : Set (BareMap L) :=
  {u ∈ BareMap.reduced L | HasClass L u.toFun A}

/-- The element `y` of the skein of the Lagrangian `L` is **the skein-valued count of the open
curves** of the class `A` in `H₂(X, L)`: the sum of `w(u) z ^ (-χ(u)) a ^ (u · L) ⟨∂u⟩` over the
bare curves `u` of this class, connected or not, for which every component of the domain is a curve
with boundary.

In the source this is the coefficient of `Q ^ A` in the reduced invariant, the quotient of the count
of all bare curves by that of the closed ones, if each closed curve has the intersection number zero
with the four-chain.

See more: ekholm-shende-skeins-branes p.43
See more: ekholm-shende-colored-homflypt-counts p.5
Convention: the sum on the right of the source's formula is taken; its quotient equals this sum if no closed curve meets the four-chain. `σ` tames `J` wherever it is used. Only a count that lies in the skein itself is named, not one in its completion; it is determined up to what vanishes there. -/
def IsOpenCurveCount (B : Brane J i 𝔰) (σ : SymplecticForm 𝓘(ℝ, E) X)
    (hJ : IsAlmostComplexStructure J)
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) (y : CountSkein F) : Prop :=
  IsCount B σ hJ (IsOpenCurveCount.curves A) (CompletedSkein.of y)

end FurtherProofs.OoguriVafa
