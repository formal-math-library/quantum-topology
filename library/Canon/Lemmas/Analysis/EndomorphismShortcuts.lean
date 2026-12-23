/-
Shortcuts to the products of continuous linear maps.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Shortcuts to the products of endomorphisms

Instance search finds that products and signs of endomorphisms of a normed space are continuous, but
it finds this for the ring of endomorphisms.  The lemmas of this file say the same for the
composition of continuous linear maps and for their own topology, so that both agree at sight.
Files that multiply endomorphisms take them as local instances.
-/

open scoped BoundedContinuousFunction

namespace NormedShortcuts

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Composition of endomorphisms keeps bounded sets. -/
theorem boundedMul : @BoundedMul (E →L[𝕜] E)
    (ContinuousLinearMap.toPseudoMetricSpace (𝕜 := 𝕜) (𝕜₂ := 𝕜) (E := E) (F := E)
      (σ₁₂ := RingHom.id 𝕜)).toBornology ContinuousLinearMap.instMul :=
  inferInstance

/-- Composition of endomorphisms is continuous. -/
theorem continuousMul : @ContinuousMul (E →L[𝕜] E)
    (ContinuousLinearMap.toPseudoMetricSpace (𝕜 := 𝕜) (𝕜₂ := 𝕜) (E := E) (F := E)
      (σ₁₂ := RingHom.id 𝕜)).toUniformSpace.toTopologicalSpace ContinuousLinearMap.instMul :=
  inferInstance

/-- The endomorphisms of a normed space are a topological ring. -/
theorem isTopologicalRing : IsTopologicalRing (E →L[𝕜] E) :=
  inferInstance

set_option maxSynthPendingDepth 3 in
/-- Sums of bounded functions with values in the continuous linear maps are continuous. -/
theorem continuousAddBounded {X : Type*} [TopologicalSpace X] : ContinuousAdd (X →ᵇ E →L[𝕜] F) :=
  inferInstance

/-- The sign of continuous linear maps is continuous. -/
theorem continuousNeg : ContinuousNeg (E →L[𝕜] F) :=
  IsTopologicalAddGroup.toContinuousNeg

section Products

attribute [local instance 10000] boundedMul continuousMul

/-- Products of bounded functions with values in the endomorphisms are continuous. -/
theorem continuous_mul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : Y → X →ᵇ E →L[𝕜] E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => f y * g y :=
  hf.mul hg

end Products

end NormedShortcuts
