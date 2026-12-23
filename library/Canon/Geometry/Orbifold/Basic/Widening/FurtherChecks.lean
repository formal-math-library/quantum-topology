import Canon.Geometry.Orbifold.Basic

open Set

universe u w

variable {H : Type w} [TopologicalSpace H] {P : StructureGroupoid H} {X : Type u}
  [TopologicalSpace X]

namespace Orbifold.FurtherChecks

/-- A set `S` of charts whose images are closed under intersection (`U_c ∩ U_d` is the image of
a chart of `S`), with a map of charts over `id` for each inclusion `U_c ⊆ U_d` of images in `S`,
satisfies the field `compatible` of `OrbifoldAtlas`: any two charts of `S` are compatible
through charts of `S`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), pp. 300-301.
Catalogue: qt-def-orbifold-2. -/
theorem compatible_of_thurston (S : Set (OrbifoldChart P X))
    (inter_mem : ∀ c ∈ S, ∀ d ∈ S, ∃ e ∈ S, range e.proj = range c.proj ∩ range d.proj)
    (hom_of_subset : ∀ c ∈ S, ∀ d ∈ S, range c.proj ⊆ range d.proj → Nonempty (c.Hom id d)) :
    ∀ c ∈ S, ∀ d ∈ S, OrbifoldChart.Compatible S c d := by
  intro c hc d hd x hx
  obtain ⟨e, he, hed⟩ := inter_mem c hc d hd
  refine ⟨e, he, hed ▸ hx, hom_of_subset e he c hc ?_, hom_of_subset e he d hd ?_⟩
  · rw [hed]
    exact inter_subset_left
  · rw [hed]
    exact inter_subset_right

end Orbifold.FurtherChecks
