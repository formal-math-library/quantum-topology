import Canon.Lemmas.ComplementaryLemmas.InftyCat.LocalizationVertices

/-!
# Maps out of a localization

A map of a simplicial set to a quasicategory that makes a class of edges invertible extends, on the
nose, to the localization at this class that the relative localization over the point gives.

## Main results

* `ComplementaryLemmas.exists_unit_comp_eq`: the extension.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Opposite SSet InfinityCat
  InfinityCat.LocalizationExistence

namespace ComplementaryLemmas

variable {C E : SSet.{u}} {W : Set (C _⦋1⦌)}

/-- The localization over the point is a quasicategory. -/
theorem quasicategory_relativeLocalization :
    Quasicategory (relativeLocalization (terminal.from C) W) :=
  (isLocalization_unit W).1

/-- The edges of the class are invertible in the localization. -/
theorem isInvertibleEdge_unit {e : C _⦋1⦌} (he : e ∈ W) :
    (relativeLocalization (terminal.from C) W).IsInvertibleEdge
      ((relativeLocalization.unit (terminal.from C) W).app _ e) :=
  invertsEdges_relativeLocalization_unit _ W e
    ⟨he, SSet.yonedaEquiv.symm.injective (terminal.hom_ext _ _)⟩

/-- A map that makes the edges of a class invertible extends to the localization. -/
theorem exists_unit_comp_eq [Quasicategory E] (G : C ⟶ E)
    (hG : ∀ e ∈ W, E.IsInvertibleEdge (G.app _ e)) :
    ∃ H : relativeLocalization (terminal.from C) W ⟶ E,
      relativeLocalization.unit (terminal.from C) W ≫ H = G := by
  have h : LiftsInverting (verticalClass (terminal.from C) W)
      (relativeLocalization.unit (terminal.from C) W) := by
    refine (liftsInverting_withInverses _ W).comp (liftsInverting_of_innerAnodyne (fun _ => False)
      _ ?_) fun _ _ _ _ _ h => h.elim
    rw [innerAnodyneExtensions_eq_llp_rlp]
    exact (relativeLocalizationData _ W).hi
  have hi : IsInitial (∂Δ[0] : SSet.{u}) := boundary_zero.{u} ▸ Subcomplex.isInitialBot
  obtain ⟨w, -, hw⟩ := h E 0 (hi.to _) (SSet.yonedaEquiv.symm (diagramVertex G)) (hi.hom_ext _ _)
    fun k e he => by
      rw [SSet.yonedaEquiv_symm_zero, InitialVertex.const_app_zero, homOfVertex_diagramVertex_eq]
      exact hG e he.1
  refine ⟨homOfVertex (SSet.yonedaEquiv w), ?_⟩
  rw [← homOfVertex_pre_app_vertex, ← SSet.yonedaEquiv_comp, hw, Equiv.apply_symm_apply,
    homOfVertex_diagramVertex_eq]

end ComplementaryLemmas
