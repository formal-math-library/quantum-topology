/-
Lemmas only: the sum of the terms of the curves without closed components.
-/
import Canon.Lemmas.BareCurves.Value.Brane

/-!
# The count of open curves

## Main definitions

* `BareCurves.IsOpenCount B σ hJ A x`: the sum of the terms of the curves of the class `A` without
  closed components is `x`.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {J : EndoField E X} {F : Set ℂ}
  [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}

/-- The element `x` of the completed skein is **the sum of the terms** of the solutions of the class
`A` without closed components, for all small regular perturbations.  For these there are finitely
many solutions.  This is the count of `SkeinCount.IsCount` for these curves, for perturbations that
are continuous along nearly holomorphic maps. -/
def IsOpenCount (B : Brane J i 𝔰) (σ : SymplecticForm 𝓘(ℝ, E) X) (hJ : IsAlmostComplexStructure J)
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) (x : CompletedSkein F) :
    Prop :=
  ∀ n : ℤ, ∃ ε > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε →
    (∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u) →
      (∃ (m : ℕ) (u : Fin m → BareMap (range i)), IsListFor (Λ.solutions {A} n ()) u) ∧
      (∃ (m : ℕ) (u : Fin m → BareMap (range i)),
        IsListFor (BareMap.reduced (range i) ∩ Λ.solutions {A} n ()) u) ∧
      ∀ (m : ℕ) (u : Fin m → BareMap (range i)) (w : Fin m → ℚ) (D : Fin m → Homfly.ClosedLink F),
        IsListFor (BareMap.reduced (range i) ∩ Λ.solutions {A} n ()) u →
        (∀ k, HasWeight (spinTest 𝔰) Λ () (u k) (w k) ∧
          IsBoundaryLink i B.field (u k).toFun (D k)) →
            x.1 (1 - n) = (∑ k, (HahnSeries.single (-eulerCharacteristic (u k).carrier)
              (LaurentPolynomial.C (w k) * LaurentPolynomial.T
                (B.chain.linkingNumber hJ (u k).toFun)) : Scalars) • linkClass (D k) : CountSkein F)

end BareCurves
