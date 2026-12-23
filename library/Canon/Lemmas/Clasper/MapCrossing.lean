/-
Maps of a surface into a manifold that a smooth map undoes.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Maps of a surface that a smooth map undoes

## Main results

* `ComplementaryLemmas.Clasper.meetsOnce_of_leftInvOn`: if a smooth map undoes the map `f` of a surface
  and the image of the surface meets a set `γ` in one point only, then `f` maps only one point of
  the surface into `γ`; near this point the image and the map are as on the whole surface.
-/

namespace ComplementaryLemmas.Clasper

open Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S γ : Set M} {f g : M → M} {x : M}

/-- Let the smooth map `g` undo the map `f` of the surface `S`, and let the image of `S` meet `γ`
only in the image of the point `x` of `S`.  Then `x` is the only point of `S` that `f` maps into
`γ`.  A condition `T` on the image of the surface, say that it crosses `γ` transversely at `f x`,
holds for the image of some neighbourhood of `x` in `S`, on which a smooth map undoes `f`. -/
theorem meetsOnce_of_leftInvOn {T : Set M → Prop} (hx : x ∈ S) (h : f '' S ∩ γ = {f x})
    (hT : T (f '' S)) (hg : ContMDiffOn I I ∞ g (f '' S)) (hgf : ∀ y ∈ S, g (f y) = y) :
    (∀ y ∈ S, f y ∈ γ ↔ y = x) ∧ ∃ U ∈ 𝓝 x, T (f '' (S ∩ U)) ∧
      ∃ g : M → M, ContMDiffOn I I ∞ g (f '' (S ∩ U)) ∧ ∀ y ∈ S ∩ U, g (f y) = y := by
  refine ⟨fun y hy => ⟨fun hyγ => ?_, ?_⟩, univ, Filter.univ_mem, ?_, g, ?_, fun y hy => hgf y hy.1⟩
  · have : f y ∈ f '' S ∩ γ := ⟨mem_image_of_mem f hy, hyγ⟩
    rw [h] at this
    rw [← hgf y hy, mem_singleton_iff.1 this, hgf x hx]
  · rintro rfl
    have : f y ∈ f '' S ∩ γ := by
      rw [h]
      exact mem_singleton _
    exact this.2
  · rwa [inter_univ]
  · rwa [inter_univ]

end ComplementaryLemmas.Clasper
