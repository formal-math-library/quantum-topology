/-
Componentwise maps read through homeomorphisms.
-/
import Canon.Bordism.Signature

/-!
# Componentwise maps along homeomorphisms

* `BordismB.IsComponentwise.comp_homeomorph`: componentwise maps along homeomorphisms.
-/

open Set

namespace BordismB

/-- A componentwise map stays componentwise along homeomorphisms of both spaces. -/
theorem IsComponentwise.comp_homeomorph {P W P' W' : Type*} [TopologicalSpace P]
    [TopologicalSpace W] [TopologicalSpace P'] [TopologicalSpace W'] {i : P → W}
    (h : IsComponentwise i) (e : P' ≃ₜ P) (f : W ≃ₜ W') :
    IsComponentwise fun x => f (i (e x)) := by
  refine ⟨fun w => ?_, fun x y hxy => ?_⟩
  · obtain ⟨x, hx⟩ := h.1 (f.symm w)
    refine ⟨e.symm x, ?_⟩
    have := mem_image_of_mem f hx
    show f (i (e (e.symm x))) ∈ connectedComponent w
    rw [e.apply_symm_apply]
    have hsub := f.continuous.image_connectedComponent_subset (f.symm w)
    rw [f.apply_symm_apply] at hsub
    exact hsub this
  · have h1 : i (e y) ∈ connectedComponent (i (e x)) := by
      have := f.symm.continuous.image_connectedComponent_subset (f (i (e x)))
        (mem_image_of_mem f.symm hxy)
      rwa [f.symm_apply_apply, f.symm_apply_apply] at this
    have := e.symm.continuous.image_connectedComponent_subset (e x)
      (mem_image_of_mem e.symm (h.2 _ _ h1))
    rwa [e.symm_apply_apply, e.symm_apply_apply] at this

end BordismB
