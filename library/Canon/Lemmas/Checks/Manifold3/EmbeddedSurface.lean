/-
Properly embedded surfaces as injective maps.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.ProperSurface

/-!
# Surfaces that meet the boundary in their own boundary

A compact surface `F` in a 3-manifold `X`, given by a map, is properly embedded when the map is
injective and exactly the points of `∂F` lie on `∂X`.

## Main results

* `Checks.EmbeddedSurface.isProperSurface_range_iff`: the image of an injective map.
* `Checks.EmbeddedSurface.isProperSurface_iff_exists_map`: the properly embedded surfaces are these
  images.
-/

open Function Set TopManifold Topology

namespace Checks.EmbeddedSurface

universe u

variable {F : Type*} [TopologicalSpace F] {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The image of a compact surface `F` under an injective map `f` is properly embedded if and only
if the points that `f` sends to the boundary are the boundary points of `F`. -/
theorem isProperSurface_range_iff [CompactSpace F] (hF : IsTopologicalManifold 2 F) {f : F → X}
    (hf : Continuous f) (hi : Injective f) :
    Manifold3.IsProperSurface (range f) ↔ f ⁻¹' boundary 3 X = boundary 2 F := by
  let e : F ≃ₜ range f := (hf.isClosedEmbedding hi).isEmbedding.toHomeomorph
  have he : f ⁻¹' boundary 3 X = e ⁻¹' (Subtype.val ⁻¹' boundary 3 X) := rfl
  rw [he, ← preimage_boundary e, e.surjective.preimage_injective.eq_iff]
  refine ⟨fun h => h.2.2.2, fun h => ⟨isCompact_range hf, inferInstance, fun p => ?_, h⟩⟩
  obtain ⟨φ, hφ⟩ := hF.exists_halfSpace_chart (e.symm p)
  exact ⟨e.symm.toOpenPartialHomeomorph.trans φ, by simpa using hφ⟩

/-- **Properly embedded surfaces** are the images of compact surfaces under injective maps for which
exactly the boundary points of the surface go to the boundary. -/
theorem isProperSurface_iff_exists_map {S : Set X} :
    Manifold3.IsProperSurface S ↔ ∃ (F : Type u) (_ : TopologicalSpace F) (f : F → X),
      CompactSpace F ∧ IsTopologicalManifold 2 F ∧ Continuous f ∧ Injective f ∧
        f ⁻¹' boundary 3 X = boundary 2 F ∧ range f = S := by
  constructor
  · intro h
    have := isCompact_iff_compactSpace.1 h.1
    exact ⟨S, inferInstance, Subtype.val, this, isTopologicalManifold_of_isProperSurface h,
      continuous_subtype_val, Subtype.val_injective, h.2.2.2, Subtype.range_coe⟩
  · rintro ⟨F, _, f, _, hF, hf, hi, hb, rfl⟩
    exact (isProperSurface_range_iff hF hf hi).2 hb

end Checks.EmbeddedSurface
