import Canon.Export.Skein.ExistsBracketMap.Statements
import Canon.Lemmas.Export.Skein.BracketMap

/-!
# The bracket map of an interval bundle: proof

## Main results

* `Export.exists_linearMap_eq_kauffmanBracket_proved`: the proof.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

-- the instance paths of the statement, which the larger imports would replace
attribute [local instance 10000] chartedSpaceSelf ChainCompletePartialOrder.toPartialOrder
  ChainCompletePartialOrder.instOfCompleteLattice HeytingAlgebra.toOrderBot

/-- The state sum descends to the skein module.

Route: the diagram map `Skein.Fibred.exists_linearMap_shadow`, read in the basis of multicurves, is
the map; its value on a link that reaches a regular framing with unchanged cores is the state sum
by `Export.exists_linearMap_stateSum`, which rests on the expansion
`Export.loopSkein_mk_eq_stateSum` by the Kauffman relation and on
`Export.isSmoothSimpleClosedCurve_connectedComponentIn` for the circles of a resolution.
The coordinates are then passed from the framing of the surface to that of the basis, the number of
one-sided circles being an isotopy invariant.  A state of the bracket is the complement of the one
of the state sum.  Departure: isotopy invariance is that of the diagram map, not checked on the
Reidemeister moves of the bracket itself. -/
theorem exists_linearMap_eq_kauffmanBracket_proved
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (hE : Module.finrank ℝ E = 3)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation I M) (p : M → F) (s : F → M)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : Skein.SkeinModule o R A →ₗ[R] (Surface.SmoothMulticurveClass F →₀ R),
      ∀ (L : Skein.FramedLink I M) (n : ℕ) (b : Fin n → ℝ × ℝ → M),
        IsRegularProjection o p L b →
          (∃ g, IsKauffmanBracket o p R A L b g) ∧
            ∀ g, IsKauffmanBracket o p R A L b g → f (Skein.SkeinModule.mk o R A L) = g :=
  exists_linearMap_isKauffmanBracket hE o p s hps R A

end Export
