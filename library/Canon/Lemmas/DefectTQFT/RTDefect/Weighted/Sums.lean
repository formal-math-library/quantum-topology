/-
Defect surfaces that differ in the triangulation of a disjoint union.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Weighted.Flat

/-!
# All disjoint unions of two defect surfaces agree

A defect surface is a disjoint union of two others when its triangulation restricts to theirs, the
vertices renamed.  The identity carries the triangulation of one such union onto that of every
other, so they are isomorphic by flat cylinders, and so are all defect surfaces without points.

## Main results

* `DefectTQFT.RTDefect.IsFlatHom.of_isSum`, `DefectTQFT.RTDefect.IsFlatHom.of_isEmptySurface`.
-/

open CategoryTheory FurtherTheory.RTDefect FieldTheoryResults.RTDefect AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3} {S T U : DefectSurface D}

/-- The identity of a surface carries the triangulation of one disjoint union onto that of
another. -/
theorem renames_isSum
    {T' : TriangulationB (S.toExtendedSurface.sum T.toExtendedSurface).surface.carrier}
    {v : Fin T'.numVertices → ℕ}
    (h : IsRealisation (S.shape.tensor T.shape).complex T' v
      (S.toExtendedSurface.sum T.toExtendedSurface).surface.orientation 2)
    (h₁ : ∀ (y : Points S)
      (z : ↥(⋃ s ∈ T'.faces, AbstractSimplicialComplex.closedFace s)),
      (∀ i j, v j = 2 * S.vertex i → z.1 j = y.1 i) →
      T'.toHomeomorph z = Sum.inl (S.triangulation.toHomeomorph y))
    (h₂ : ∀ (y : Points T)
      (z : ↥(⋃ s ∈ T'.faces, AbstractSimplicialComplex.closedFace s)),
      (∀ i j, v j = 2 * T.vertex i + 1 → z.1 j = y.1 i) →
      T'.toHomeomorph z = Sum.inr (T.triangulation.toHomeomorph y)) :
    Renames (sumSurface S T)
      { toExtendedSurface := S.toExtendedSurface.sum T.toExtendedSurface,
        shape := S.shape.tensor T.shape, triangulation := T', vertex := v, isRealisation := h }
      id id := fun y' => by
  obtain ⟨z, rfl⟩ := (bijective_readCoords h).2 y'
  set y : Points (sumSurface S T) := readCoords (isRealisation_sum S T) z
  refine ⟨y, ?_, fun i j hij => congrArg z.1 hij⟩
  rcases exists_eq_inl_or_inr S T y with ⟨w, hw⟩ | ⟨w, hw⟩
  · refine Eq.trans ?_ (h₁ w _ fun i j hij => ?_).symm
    · rw [hw]
      exact S.triangulation.sum_toHomeomorph_inl T.triangulation w
    · have hi := congrFun (congrArg Subtype.val hw) (Fin.castAdd T.triangulation.numVertices i)
      refine (congrArg z.1 (hij.trans (sumVertex_castAdd S T i).symm)).trans (hi.trans ?_)
      exact Fin.append_left _ _ i
  · refine Eq.trans ?_ (h₂ w _ fun i j hij => ?_).symm
    · rw [hw]
      exact S.triangulation.sum_toHomeomorph_inr T.triangulation w
    · have hi := congrFun (congrArg Subtype.val hw) (Fin.natAdd S.triangulation.numVertices i)
      refine (congrArg z.1 (hij.trans (sumVertex_natAdd S T i).symm)).trans (hi.trans ?_)
      exact Fin.append_right _ _ i

namespace IsFlatHom

/-- Defect surfaces with one extended surface, one complex and the same points of it. -/
theorem id_of_renames {X : BordismB.ExtendedSurface} {P : DefectObj D}
    {T₁ T₂ : TriangulationB X.surface.carrier}
    {v₁ : Fin T₁.numVertices → ℕ} {v₂ : Fin T₂.numVertices → ℕ}
    (h₁ : IsRealisation P.complex T₁ v₁ X.surface.orientation 2)
    (h₂ : IsRealisation P.complex T₂ v₂ X.surface.orientation 2)
    (h : Renames (D := D) ⟨X, P, T₁, v₁, h₁⟩ ⟨X, P, T₂, v₂, h₂⟩ id id) :
    IsFlatHom (D := D) (S := ⟨X, P, T₁, v₁, h₁⟩) (T := ⟨X, P, T₂, v₂, h₂⟩) (𝟙 P) ∧
      IsFlatHom (D := D) (S := ⟨X, P, T₂, v₂, h₂⟩) (T := ⟨X, P, T₁, v₁, h₁⟩) (𝟙 P) := by
  have hL : X.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      ⟨(Diffeomorph.refl (𝓡 2) X.surface.carrier ∞).symm,
        (Diffeomorph.refl (𝓡 2) X.surface.carrier ∞).symm.continuous⟩) = X.lagrangian := by
    change X.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) = _
    rw [singularCohomologyB.map_id, Submodule.comap_id]
  have e : DefectObj.renameHom id (Set.injOn_id _) StratifiedComplex.map_id.symm = 𝟙 P :=
    DefectObj.renameHom_eq_id fun _ _ => rfl
  rw [← e]
  exact ⟨renameHom (S := ⟨X, P, T₁, v₁, h₁⟩) (T := ⟨X, P, T₂, v₂, h₂⟩) _ _
      (Diffeomorph.refl (𝓡 2) X.surface.carrier ∞) (BordismB.preserves_refl _) h hL,
    renameHom_symm (S := ⟨X, P, T₁, v₁, h₁⟩) (T := ⟨X, P, T₂, v₂, h₂⟩) (Set.injOn_id _)
      StratifiedComplex.map_id.symm (Diffeomorph.refl (𝓡 2) X.surface.carrier ∞)
      (BordismB.preserves_refl _) h hL _ _ fun _ _ => rfl⟩

/-- Two disjoint unions of two defect surfaces. -/
theorem of_isSum (h : DefectSurface.IsSum S T U) :
    IsFlatHom (S := sumSurface S T) (T := U) (eqToHom h.shape_eq.symm) ∧
      IsFlatHom (S := U) (T := sumSurface S T) (eqToHom h.shape_eq) := by
  obtain ⟨T', v, hr, rfl, h₁, h₂⟩ := id h
  exact id_of_renames (isRealisation_sum S T) hr (renames_isSum hr h₁ h₂)

/-- Two defect surfaces without points. -/
theorem of_isEmptySurface (h : U.IsEmptySurface) :
    IsFlatHom (S := emptyDefectSurface D) (T := U) (eqToHom h.shape_eq.symm) ∧
      IsFlatHom (S := U) (T := emptyDefectSurface D) (eqToHom h.shape_eq) := by
  have hs := h.shape_eq
  obtain ⟨X, P, T', v, hr⟩ := U
  obtain rfl : X = BordismB.ExtendedSurface.empty := h
  obtain rfl : P = emptyDefectObj D := hs
  exact id_of_renames (emptyDefectSurface D).isRealisation hr fun y =>
    (BordismB.ExtendedSurface.isEmpty_surface_empty.false (T'.toHomeomorph y)).elim

end IsFlatHom

end DefectTQFT.RTDefect

end
