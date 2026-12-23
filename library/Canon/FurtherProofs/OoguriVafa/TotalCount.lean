/-
The skein-valued count of all curves with boundary on a Lagrangian, closed components included.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count

/-!
# The skein-valued count of all curves

The curves in a symplectic manifold `X` with boundary on a Lagrangian `L` are counted by their
boundaries in the skein of `L`, for each class in `H₂(X, L)` apart.  They may have closed
components.

## Main definition

* `FurtherProofs.OoguriVafa.IsTotalCount`: the count for a class.
-/

open AlgebraicTopology Filter Set SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The product of the signs `(-1) ^ (g - 1)` of the closed components of the bare map `u`, where
`g` is the genus of the component and `2 - 2 * g` its Euler characteristic. -/
def IsTotalCount.closedSign {X : Type} [TopologicalSpace X] {L : Set X} (u : BareMap L) : ℤˣ :=
  ∏ᶠ (K : ConnectedComponents u.carrier)
    (_ : Disjoint (ConnectedComponents.mk ⁻¹' {K}) ((𝓡∂ 2).boundary u.carrier)),
      (-1) ^ (eulerCharacteristic (ConnectedComponents.mk ⁻¹' {K}) / 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}

/-- The element `y` of the skein of the Lagrangian `L` is **the skein-valued count of all curves**
of the class `A` in `H₂(X, L)`: the sum of `w(u) z ^ (-χ(u)) a ^ (u · C) ⟨∂u⟩` over the bare curves
`u` of this class, connected or not, with and without boundary.  It is the same for all small
regular perturbations `Λ` of the almost complex structure, up to higher and higher powers of `z`.

The contribution `SkeinCount.HasTerm` gives a closed component the complex orientation.  Here a
closed component of genus `g` has `(-1) ^ (g - 1)` times this sign, so that it contributes
`(2 sin (ħ / 2)) ^ (2 * g - 2)` for `z = 2 i sin (ħ / 2)`, as in Gromov-Witten theory.  Then a
closed curve that passes through `L` has the weight of the curves with a hole that branch off from
it, as the source asks of the weights (*Skeins on branes*, p. 25), and the count does not depend on
the almost complex structure (`BareCurves.IsLagrangianPath.exists_isTotalSeries`).  Without closed
components it is `SkeinCount.IsCount` (`FurtherProofs.OoguriVafa.isTotalCount_iff_isCount`).

See more: ekholm-shende-skeins-branes p.14
See more: ekholm-shende-skeins-branes p.25
Convention: a closed component of genus `g` has `(-1) ^ (g - 1)` times its complex orientation, as the weights on both sides of an elliptic node must agree (p. 25). Only a count that lies in the skein itself is named, not one in its completion; it is determined up to what vanishes there. -/
def IsTotalCount (B : Brane J i 𝔰) (σ : SymplecticForm 𝓘(ℝ, E) X)
    (hJ : IsAlmostComplexStructure J)
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) (y : CountSkein F) : Prop :=
  IsMaslovZero σ J i ∧ ∀ n : ℤ,
    (∃ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass A) n) ∧
      ∀ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass A) n →
        ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (t : Fin m → CountSkein F),
          IsListOf (solutions Λ (ofClass A) n) u ∧ (∀ k, HasTerm B Λ (u k) hJ (t k)) ∧
            y - ∑ k, IsTotalCount.closedSign (u k) • t k ∈ orderSubgroup F (1 - n)

end FurtherProofs.OoguriVafa
