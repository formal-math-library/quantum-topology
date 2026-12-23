import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Instances
import Canon.CobordismProgram.Noncompact.Proofs.Values.ForcedBirth

/-!
# Theories on births are theories without critical points with a cap

In every symmetric monoidal complete target, with or without duals, maps out of the bordisms
whose critical points are minima, saddles and births of indices zero and one are, up to weak
equivalence, pairs of a map out of those without critical points and a universal cap with the
boundary it prescribes: minima attach the cap, every map has units at the births, and units extend
uniquely over the saddles and births.

## Main results

* `CobordismProgram.Noncompact.exists_isWeakEquivalence_minimumTheories`
* `CobordismProgram.Noncompact.exists_isWeakEquivalence_capTheories`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow CobordismLow.Local CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub minimumSub_le
  saddleSub saddleSub_le birthSub)
open CobordismLow.Sites (birthZeroOneOld cornerCap cornerCapBoundary rotatedFrames)
open CobordismLow.Slices (directionSimplices)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismProgram.Noncompact

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Maps out of an attached cell whose cell lies in `U` are, up to weak equivalence, the pairs of
a map out of the old diagram and a cell in `U` with the same boundary. -/
theorem exists_isWeakEquivalence_componentsPullback {O B X P Y : Local.Diagram 2} {w : O ⟶ X}
    {i : O ⟶ B} {a : X ⟶ P} {c : B ⟶ P} {e : P ⟶ Y} (hC : IsTarget C) [Mono i]
    (sq : IsPushout w i a c) (he : IsLocal e) (U : Set (SSet.π₀ (mapSpace B (model C)))) :
    ∃ g : (componentsSubcomplex _ (classesOver (c ≫ e) U) : SSet.{0}) ⟶
        (componentsSubcomplex (pullback (mapSpace.precomp w (model C))
          (mapSpace.precomp i (model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U) : SSet.{0}),
      Canon.IsWeakEquivalence g ∧ g ≫ (componentsSubcomplex _ _).ι ≫ pullback.fst _ _ =
        (componentsSubcomplex _ (classesOver (c ≫ e) U)).ι ≫
          mapSpace.precomp (a ≫ e) (model C) := by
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
  have hS : ∀ y, y ∈ classesOver (c ≫ e) U ↔
      SSet.mapπ₀ (mapSpace.precomp e (model C) ≫ q.hom) y ∈
        (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U : Set (SSet.π₀ Q)) := fun y ↦ by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective y
    rw [mk_mem_classesOver, SSet.mapπ₀_mk, Set.mem_preimage, SSet.mapπ₀_mk,
      ← NatTrans.comp_app_apply, Category.assoc, IsPullback.isoPullback_hom_snd,
      Canon.mapSpace.precomp_comp]
  refine ⟨componentsLift _ ((componentsSubcomplex _ _).ι ≫
    mapSpace.precomp e (model C) ≫ q.hom) fun z ↦ ?_, ?_, ?_⟩
  · rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
    exact (hS _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
  · exact Canon.isWeakEquivalence_componentsLift hg hS (Canon.componentsLift_ι _ _ _)
  · rw [Canon.componentsLift_ι_assoc, Category.assoc, Category.assoc,
      IsPullback.isoPullback_hom_fst, Canon.mapSpace.precomp_comp]

/-- **Theories on births are theories on minima with a universal cap.**  In every symmetric
monoidal complete target, restriction from the bordisms with minima, saddles and births of
indices zero and one to those with minima is a weak equivalence onto the maps with a universal cap
in one, hence in every, direction. -/
theorem exists_isWeakEquivalence_minimumTheories (hC : IsSymmetricMonoidalComplete C)
    (s : directionSimplices _⦋0⦌) :
    ∃ h, Canon.IsWeakEquivalence (componentsLift (classesOver (cornerCap s) (capClasses hC))
      (mapSpace.precomp (Sub.homOfLE (minimumSub_le.trans saddleSub_le)) (model C)) h) := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  let inc := Sub.homOfLE (minimumSub_le.trans saddleSub_le)
  let T := classesOver birthZeroOneOld (pointClasses (adjunctionClasses hC) directionSimplices)
  have := CobordismLow.Local.mono_whiskerRight (Sub.homOfLE (part_mono pairLong_le))
    directionSimplices
  have hext : ExtendsOver C T inc :=
    (Sites.isPairAttached_birthZeroOneOld Sites.exists_attached_rotatedFrames fun d ↦
      Sites.isWeakEquivalence_attachComparison_rotatedFrames
        (Sites.isWeakEquivalence_homOfLE_starPart_minimum (d := d))
        Sites.isWeakEquivalence_pairReading_valueDirection).extendsOver_family hT
      (extendsOver_pairLong hC) subset_rfl
  have hall : ∀ y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk ((𝟙 _ : mapSpace birthSub.toDiagram (model C) ⟶ _).app (op ⦋0⦌) y) ∈
        classesOver inc T := fun y ↦ by
    have h := mk_mem_classesOver_birthZeroOne hC y
    rw [classesOver_comp] at h
    exact h
  let l := componentsLift (classesOver inc T) (𝟙 (mapSpace birthSub.toDiagram (model C))) hall
  have : IsIso l := ⟨(componentsSubcomplex _ (classesOver inc T)).ι,
    Canon.componentsLift_ι _ _ _, (cancel_mono (componentsSubcomplex _ (classesOver inc T)).ι).1
      ((Category.assoc _ _ _).trans (by simp [l]))⟩
  have hTc : classesOver (cornerCap s) (capClasses hC) = T :=
    (classesOver_birthZeroOneOld hC s).symm
  rw [hTc]
  have e : componentsLift (classesOver inc T) _ hall ≫ restrictOver inc T ≫
      (componentsSubcomplex _ T).ι = mapSpace.precomp inc (model C) := by
    rw [restrictOver_ι, ← Category.assoc, Canon.componentsLift_ι, Category.id_comp]
  refine ⟨fun y ↦ mk_mem_classesOver.1 (hall y), ?_⟩
  refine Eq.subst (motive := fun t ↦ Canon.IsWeakEquivalence t) ?_
    ((Canon.IsWeakEquivalence.of_isIso l).comp ((extendsOver_iff hT inc T).1 hext))
  exact (cancel_mono (componentsSubcomplex _ T).ι).1
    ((Category.assoc _ _ _).trans (e.trans (Canon.componentsLift_ι _ _ _).symm))

/-- **Theories on births are theories without critical points with a universal cap**, for any
symmetric monoidal complete target and any direction of the cap. -/
theorem exists_isWeakEquivalence_capTheories (hC : IsSymmetricMonoidalComplete C)
    (s : directionSimplices _⦋0⦌) :
    ∃ g : mapSpace birthSub.toDiagram (model C) ⟶
        (componentsSubcomplex (pullback (mapSpace.precomp (cornerCapBoundary s) (model C))
          (mapSpace.precomp (Sub.homOfLE (part_mono cornerBoundary_le)) (model C)))
            (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' capClasses hC) : SSet.{0}),
      Canon.IsWeakEquivalence g ∧ g ≫ (componentsSubcomplex _ _).ι ≫ pullback.fst _ _ =
        mapSpace.precomp
          (Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))) (model C) := by
  obtain ⟨hmem, hmin⟩ := exists_isWeakEquivalence_minimumTheories hC s
  obtain ⟨P, a, c, e, sq, he, hae, hce⟩ := Sites.exists_attached_cornerCap s
  obtain ⟨g, hg, hgc⟩ := exists_isWeakEquivalence_componentsPullback
    (isTarget_of_isSymmetricMonoidalComplete hC) sq he (capClasses hC)
  revert g
  rw [hce, hae]
  intro g hg hgc
  refine ⟨_ ≫ g, hmin.comp hg, ?_⟩
  rw [Category.assoc, hgc, ← Category.assoc, Canon.componentsLift_ι,
    ← Canon.mapSpace.precomp_comp]
  rfl

end CobordismProgram.Noncompact
