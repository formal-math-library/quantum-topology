/-
The category of bordered fields.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of bordered fields

The bordered fields of a Lie group and their isomorphisms form a category.
-/

open CategoryTheory Set ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The category of bordered fields: its arrows are their isomorphisms. -/
instance category : Category (BorderedField I G) where
  Hom := BorderedField.Iso
  id W :=
    { base := Diffeomorph.refl W.IY W.carrier ∞
      preserves := Manifold.Orientation.Preserves.id _
      map := id
      mem_connectionMaps := ⟨contMDiff_id, fun _ _ => rfl, fun q => by
        rw [mfderiv_id]
        exact ContinuousLinearMap.comp_id _⟩
      proj_map := fun _ => rfl
      image_boundarySection := image_id _ }
  comp h k :=
    { base := h.base.trans k.base
      preserves := h.preserves.diffeomorph_trans k.preserves
      map := k.map ∘ h.map
      mem_connectionMaps :=
        PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps h.mem_connectionMaps
      proj_map := fun q => (k.proj_map _).trans (congrArg k.base (h.proj_map q))
      image_boundarySection := by
        rw [image_comp, h.image_boundarySection, k.image_boundarySection] }

end FurtherTheory.BorderedField
