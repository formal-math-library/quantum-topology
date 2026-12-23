/-
Lemmas only: the value of the terms of a skein-valued count.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Lemmas.BareCurves.CurveValue
import Canon.Lemmas.BareCurves.Value.Basic

/-!
# The value of the terms of a skein-valued count

The skein-valued count of curves with boundary on a brane is the value of a function of curves, up
to a power of `z`.

## Main definitions

* `BareCurves.spinTest 𝔰`: the loops of frames that close up in a spin structure.
* `BareCurves.IsBraneValue B σ hJ A n y`: the value of the terms of the count.
* `BareCurves.IsBraneSeries B σ hJ A x`: the values for all powers of `z`, as one element `x` of the
  completed skein.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The loops of frames that close up in the spin structure `𝔰`. -/
def spinTest {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {p₀ : OrientedFrameBundle o} (𝔰 : SpinStructureB o p₀) (c : C(Circle, OrientedFrameBundle o)) :
    Prop :=
  ∀ g : FundamentalGroup (OrientedFrameBundle o) p₀, FundamentalGroup.RepresentsLoop g c → 𝔰.1 g = 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : EndoField E X} {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  (B : Brane J i 𝔰) (σ : SymplecticForm 𝓘(ℝ, E) X) (hJ : IsAlmostComplexStructure J)

/-- Up to the power `z ^ (1 - n)` the element `y` of the skein is the value of a function `f` of the
curves of the class `A`, which is the term `z ^ (-χ) a ^ (u · C) ⟨∂u⟩` of the count for curves `u`
without closed components that are transverse to the brane, and zero for curves with closed
components. -/
def IsBraneValue (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) (n : ℤ)
    (y : CountSkein F) : Prop :=
  ∃ f : BareMap (range i) → CountSkein F,
    (∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      n ≤ eulerCharacteristic u.carrier → HasClass (range i) u.toFun A → IsClean E u →
      IsEdgeHolomorphic J u.toFun → B.chain.IsTransverse u.toFun →
        (u ∈ BareMap.reduced (range i) → ∀ D, IsBoundaryLink i B.field u.toFun D →
          f u = (HahnSeries.single (-eulerCharacteristic u.carrier)
            (LaurentPolynomial.T (B.chain.linkingNumber hJ u.toFun)) : Scalars) • linkClass D) ∧
        (u ∉ BareMap.reduced (range i) → f u = 0)) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (π : CountSkein F →+ V),
      (∀ x ∈ orderSubgroup F (1 - n), π x = 0) →
        IsValue (spinTest 𝔰) {A} n σ J (fun u => π (f u)) (π y)

/-- The element `x` of the completed skein is **the value of the terms of the count** for the curves
of the class `A`: up to each power of `z` its representatives are the values in the sense of
`BareCurves.IsBraneValue`. -/
def IsBraneSeries (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)
    (x : CompletedSkein F) : Prop :=
  ∀ n y, IsBraneValue B σ hJ A n y ↔ x.1 (1 - n) = (y : CountSkein F)

end BareCurves
