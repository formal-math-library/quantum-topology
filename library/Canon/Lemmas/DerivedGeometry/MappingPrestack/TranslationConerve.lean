import Canon.InfinityCat.AugmentedCechNerve
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationSlice
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.UnderObjectsOpposite

/-!
# Coproducts with a point preserve Čech conerves

An endomorphism of a quasicategory formed by coproducts with a fixed point carries an augmented
Čech conerve of an edge to one of the image of the edge, as it preserves wide pushouts.

## Main results

* `InfinityCat.LeftLocalization.pointTriples.isAugmentedCechConerve_comp`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization.pointTriples

open mappingFibration

variable {S : SSet.{u}} [SSet.Quasicategory S]

/-- **Coproducts with a point preserve Čech conerves.** -/
theorem isAugmentedCechConerve_comp (s : S _⦋0⦌) (τ : S ⟶ pointTriples s (Over.mk (𝟙 S)))
    (hτ : τ ≫ base s (Over.mk (𝟙 S)) = 𝟙 S)
    (hinit : ∀ a, IsInitialOver (base s (Over.mk (𝟙 S))) (τ.app _ a)) {a b : S _⦋0⦌}
    (f : SSet.Edge a b) {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ S}
    (hX : IsAugmentedCechConerve f X) :
    IsAugmentedCechConerve (f.map (τ ≫ hom s (Over.mk (𝟙 S))))
      (X ≫ τ ≫ hom s (Over.mk (𝟙 S))) := by
  obtain ⟨F, ⟨⟨e, he⟩, hprod⟩, hnat⟩ := hX
  let ψ : S ⟶ S := τ ≫ hom s (Over.mk (𝟙 S))
  obtain ⟨G, hG, hGforget, hGv⟩ :=
    altSliceOver.exists_map (x := (SSet.opObjEquiv.symm a : S.op _⦋0⦌)) (SSet.opFunctor.map ψ)
      (x' := SSet.opObjEquiv.symm (ψ.app _ a)) rfl
  have hv : G.app _ (altSliceOver.coneVertex (SSet.opObjEquiv.symm a : S.op _⦋0⦌)
      (opEdge f).edge (opEdge f).tgt_eq) =
      altSliceOver.coneVertex (SSet.opObjEquiv.symm (ψ.app _ a) : S.op _⦋0⦌)
        (opEdge (f.map ψ)).edge (opEdge (f.map ψ)).tgt_eq :=
    (hGv _ _).trans (altSliceOver.coneVertex_congr rfl _ _)
  refine ⟨F ≫ G, ⟨?_, fun n => ?_⟩, ?_⟩
  · rw [← hv]
    exact ⟨e.map G, he.map G⟩
  · have := isIso_oppositeToUnder a
    have := isIso_oppositeToUnder (ψ.app _ a)
    have hpts : pointsCocone (F ≫ G) n = pointsCocone F n ≫ SSet.opFunctor.map G := by
      simp only [pointsCocone, CategoryTheory.Functor.map_comp, Category.assoc]
    have h := isColimitCocone_postcompTo s τ hτ hinit a
      ((isColimitCocone_comp_iso_iff (oppositeToUnder a) _ _).2 (hprod n))
    have hsq : SSet.opFunctor.map G ≫ oppositeToUnder (ψ.app _ a) =
        oppositeToUnder a ≫ underObjects.postcompTo ψ rfl :=
      opFunctor_map_comp_oppositeToUnder a ψ rfl G hG
    refine (isColimitCocone_comp_iso_iff (oppositeToUnder (ψ.app _ a)) _ _).1 ?_
    rw [hpts, Category.assoc, hsq, ← Category.assoc]
    refine Eq.mpr (congrArg (IsColimitCocone _) ?_) h
    exact congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.opObjEquiv.symm (F.app (op ⦋0⦌)
      (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n)))))) hsq
  · have h₁ := hnat.comp_right (SSet.opFunctor.map ψ)
    have h₂ : augmentedSimplicialPower (F ≫ G) ≫
        altSliceOver.forget (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (ψ.app _ a) : S.op _⦋0⦌)) =
        (augmentedSimplicialPower F ≫
          altSliceOver.forget (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm a : S.op _⦋0⦌))) ≫
            SSet.opFunctor.map ψ := by
      simp only [augmentedSimplicialPower, Category.assoc, hGforget]
    have h₃ : oppositeAugmentedObject (X ≫ ψ) =
        oppositeAugmentedObject X ≫ SSet.opFunctor.map ψ := by
      simp only [oppositeAugmentedObject, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← h₂, ← h₃] at h₁
    exact h₁

end InfinityCat.LeftLocalization.pointTriples
