import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Stability

/-!
# Submodules of flat modules with flat quotient

The kernels in a resolution by finite free modules along the arrows of a groupoid are flat over
the base.

## Main results

* `flat_of_exact_of_flat`: a submodule of a flat module with flat quotient is flat.
-/

universe u

namespace DerivedGeometry.SupportConditions

/-- A submodule of a flat module with flat quotient is flat. -/
theorem flat_of_exact_of_flat {R : Type u} [CommRing R] {K N T : Type u} [AddCommGroup K]
    [Module R K] [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T] [Module.Flat R N]
    [Module.Flat R T] (g : K →ₗ[R] N) (f : N →ₗ[R] T) (hg : Function.Injective g)
    (hf : Function.Surjective f) (H : Function.Exact g f) : Module.Flat R K := by
  refine Module.Flat.iff_lTensor_preserves_injective_linearMapₛ.{u}.2
    fun A A' _ _ _ _ a ha x y hxy => ?_
  let _ := Module.addCommMonoidToAddCommGroup R (M := A)
  let _ := Module.addCommMonoidToAddCommGroup R (M := A')
  have h := LinearMap.lTensor_injective_of_exact_of_flat f hf g hg H
  have key : Function.Injective ((g.rTensor A')∘ₗ (a.lTensor K)) := by
    rw [LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
    refine (Module.Flat.lTensor_preserves_injective_linearMap a ha).comp ?_
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    exact h A
  exact key (congrArg (g.rTensor A') hxy)

end DerivedGeometry.SupportConditions
