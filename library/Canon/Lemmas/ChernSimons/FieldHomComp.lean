/-
Composition of maps of fields.
-/
import Canon.Lemmas.ChernSimons.FieldGroupoid

/-!
# Maps of fields compose

* `ChernSimons.SurfaceField.Hom.exists_comp`, `ChernSimons.ThreeManifoldField.Hom.exists_comp`:
  the composites of the maps of bases and of bundles of two maps of fields are a map of fields.
-/

open scoped Manifold ContDiff

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Maps of fields on surfaces compose. -/
theorem SurfaceField.Hom.exists_comp {S'' S' S : SurfaceField I G} (h : SurfaceField.Hom S'' S')
    (k : SurfaceField.Hom S' S) :
    ∃ l : SurfaceField.Hom S'' S, l.base = k.base ∘ h.base ∧ l.map = k.map ∘ h.map :=
  ⟨{ base := k.base ∘ h.base
     contMDiff_base := k.contMDiff_base.comp h.contMDiff_base
     injective_base := k.injective_base.comp h.injective_base
     preserves := k.preserves.comp h.preserves (k.contMDiff_base.mdifferentiable (by simp))
       (h.contMDiff_base.mdifferentiable (by simp))
     map := k.map ∘ h.map
     mem_connectionMaps :=
       PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps h.mem_connectionMaps
     proj_map := fun q => (k.proj_map _).trans (congrArg k.base (h.proj_map q)) }, rfl, rfl⟩

/-- Maps of fields on three-manifolds compose, with their maps of boundary fields. -/
theorem ThreeManifoldField.Hom.exists_comp {W'' W' W : ThreeManifoldField I G}
    (h : ThreeManifoldField.Hom W'' W') (k : ThreeManifoldField.Hom W' W) :
    ∃ l : ThreeManifoldField.Hom W'' W, l.base = k.base ∘ h.base ∧ l.map = k.map ∘ h.map ∧
      l.boundary.base = k.boundary.base ∘ h.boundary.base := by
  obtain ⟨b, hb, hb'⟩ := h.boundary.exists_comp k.boundary
  refine ⟨{ base := k.base ∘ h.base
            contMDiff_base := k.contMDiff_base.comp h.contMDiff_base
            injective_base := k.injective_base.comp h.injective_base
            preserves := k.preserves.comp h.preserves (k.contMDiff_base.mdifferentiable (by simp))
              (h.contMDiff_base.mdifferentiable (by simp))
            map := k.map ∘ h.map
            mem_connectionMaps :=
              PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps h.mem_connectionMaps
            proj_map := fun q => (k.proj_map _).trans (congrArg k.base (h.proj_map q))
            boundary := b
            incl_boundary := ?_
            restriction_boundary := ?_ }, rfl, rfl, hb⟩
  · rw [hb, ← Function.comp_assoc, k.incl_boundary, Function.comp_assoc, h.incl_boundary]
    rfl
  · rw [hb', ← Function.comp_assoc, k.restriction_boundary, Function.comp_assoc,
      h.restriction_boundary]
    rfl

end ChernSimons
