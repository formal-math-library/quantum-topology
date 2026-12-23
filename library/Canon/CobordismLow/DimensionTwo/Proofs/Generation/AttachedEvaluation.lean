import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Extension

/-!
# Evaluation on an attached cell

Up to a local map, maps out of a diagram with an attached cell are the pairs of a map out of the
diagram and of a cell with the boundary it prescribes.  So evaluation on the maps with cell in
chosen components is a weak equivalence as soon as it is one on these pairs.

## Main results

* `CobordismLow.Local.isWeakEquivalence_eval_of_attached`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {O B X P Y : Diagram N}
  {w : O ⟶ X} {i : O ⟶ B} {a : X ⟶ P} {c : B ⟶ P} {e : P ⟶ Y} {K : SSet.{0}}
  {ev : mapSpace X (model C) ⟶ K}

/-- **Evaluation on an attached cell.** Let `Y` be, up to the local map `e`, the cobase change of
the cell `i` along `w`.  Evaluation on the maps out of `Y` whose cell lies in `U` is a weak
equivalence when it is one on the pairs of a map out of `X` and a cell in `U` with the same
boundary. -/
theorem isWeakEquivalence_eval_of_attached (hC : IsTarget C) [Mono i] (sq : IsPushout w i a c)
    (he : IsLocal e) (U : Set (SSet.π₀ (mapSpace B (model C))))
    (h : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp w (model C))
          (mapSpace.precomp i (model C)))
        (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U)).ι ≫ pullback.fst _ _ ≫ ev)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _ (classesOver (c ≫ e) U)).ι ≫
      mapSpace.precomp (a ≫ e) (model C) ≫ ev) := by
  let Q := pullback (mapSpace.precomp w (model C)) (mapSpace.precomp i (model C))
  let q := (Canon.mapSpace.isPullback_precomp sq (model C)).isoPullback
  have := fibration_precomp_model i hC
  have := kanComplex_mapSpace_model hC X
  have := kanComplex_mapSpace_model hC Y
  have : Fibration (pullback.fst _ _ : Q ⟶ mapSpace X (model C)) :=
    Canon.fibration_pullback_fst _ _
  have : SSet.KanComplex Q := isFibrant_of_fibration (pullback.fst _ _ : Q ⟶ mapSpace X (model C))
  have hg : Canon.IsWeakEquivalence (mapSpace.precomp e (model C) ≫ q.hom) :=
    (he.isWeakEquivalence hC).comp (.of_isIso _)
  have hfst : (mapSpace.precomp e (model C) ≫ q.hom) ≫ pullback.fst _ _ =
      mapSpace.precomp (a ≫ e) (model C) := by
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, Canon.mapSpace.precomp_comp]
  have hsnd : (mapSpace.precomp e (model C) ≫ q.hom) ≫ pullback.snd _ _ =
      mapSpace.precomp (c ≫ e) (model C) := by
    rw [Category.assoc, IsPullback.isoPullback_hom_snd, Canon.mapSpace.precomp_comp]
  have hS : ∀ y, y ∈ classesOver (c ≫ e) U ↔
      SSet.mapπ₀ (mapSpace.precomp e (model C) ≫ q.hom) y ∈
        (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U : Set (SSet.π₀ Q)) := fun y ↦ by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective y
    rw [mk_mem_classesOver, SSet.mapπ₀_mk, Set.mem_preimage, SSet.mapπ₀_mk,
      ← NatTrans.comp_app_apply, hsnd]
  let g : (componentsSubcomplex _ (classesOver (c ≫ e) U) : SSet.{0}) ⟶
      (componentsSubcomplex Q (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U) : SSet.{0}) :=
    componentsLift _ ((componentsSubcomplex _ _).ι ≫ mapSpace.precomp e (model C) ≫ q.hom)
      fun z ↦ by
        rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
        exact (hS _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
  have hg' : Canon.IsWeakEquivalence g :=
    Canon.isWeakEquivalence_componentsLift hg hS (Canon.componentsLift_ι _ _ _)
  have key := hg'.comp h
  rw [← hfst]
  simp only [g, Category.assoc] at key ⊢
  exact key

end CobordismLow.Local
