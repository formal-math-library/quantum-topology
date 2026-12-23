import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Differentials on the tangent spans of sets

On the linear span of the tangent cone of a set, a differential within the set is determined by
the map, sends vectors into the span of the tangent cone of a set containing the image, and obeys
the chain rule, whether or not the set has unique derivatives.
-/

open Set Filter Topology

namespace CobordismLow

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set V} {t : Set W} {x : V}
  {f : V → W} {f' f₁' : V →L[ℝ] W} {g : W → Z}

/-- A differential of a map from one set into another sends the tangent span of the first set
into that of the second. -/
theorem mapsTo_span_tangentConeAt (hf : HasFDerivWithinAt f f' s x) (hst : MapsTo f s t) {v : V}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ s x)) :
    f' v ∈ Submodule.span ℝ (tangentConeAt ℝ t (f x)) :=
  (Submodule.map_span_le (f' : V →ₗ[ℝ] W) _ _).2
    (fun _ hw ↦ Submodule.subset_span
      (tangentConeAt_mono hst.image_subset (hf.mapsTo_tangent_cone hw))) ⟨v, hv, rfl⟩

/-- Two differentials of a map within a set agree on the tangent span of the set. -/
theorem eqOn_span_tangentConeAt (hf : HasFDerivWithinAt f f' s x)
    (hf₁ : HasFDerivWithinAt f f₁' s x) :
    EqOn f' f₁' (Submodule.span ℝ (tangentConeAt ℝ s x) : Set V) :=
  LinearMap.eqOn_span (f := (f' : V →ₗ[ℝ] W)) (g := (f₁' : V →ₗ[ℝ] W))
    fun _ hv ↦ hf.unique_on hf₁ hv

/-- On the tangent span of a set, `fderivWithin` is any differential of the map within the set. -/
theorem fderivWithin_apply_of_mem_span (hf : HasFDerivWithinAt f f' s x) {v : V}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ s x)) : fderivWithin ℝ f s x v = f' v :=
  eqOn_span_tangentConeAt hf.differentiableWithinAt.hasFDerivWithinAt hf hv

/-- The chain rule for differentials within sets, on the tangent span. -/
theorem fderivWithin_comp_apply (hg : DifferentiableWithinAt ℝ g t (f x))
    (hf : DifferentiableWithinAt ℝ f s x) (hst : MapsTo f s t) {v : V}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ s x)) :
    fderivWithin ℝ (g ∘ f) s x v = fderivWithin ℝ g t (f x) (fderivWithin ℝ f s x v) :=
  fderivWithin_apply_of_mem_span (hg.hasFDerivWithinAt.comp x hf.hasFDerivWithinAt hst) hv

/-- The differential within a set of a map that is the identity near the point of the set fixes
the tangent span. -/
theorem fderivWithin_apply_of_eventuallyEq_id {h : V → V} (hh : h =ᶠ[𝓝[s] x] id) (hx : h x = x)
    {v : V} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ s x)) : fderivWithin ℝ h s x v = v :=
  fderivWithin_apply_of_mem_span ((hasFDerivWithinAt_id x s).congr_of_eventuallyEq hh hx) hv

end CobordismLow
