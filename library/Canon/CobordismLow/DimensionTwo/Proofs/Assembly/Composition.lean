import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Evaluation
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Steps
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Reduction
import Canon.CobordismLow.Powers.Proofs.Framed

/-!
# The composition of the proof in dimension two

Forgetting the labels of framed functions is local, these functions are generated from those
without critical points by a cap and two families of cancelling pairs, and evaluation on the maps
out of the former is known for targets with duals. So evaluation at the point is a weak equivalence
for targets with duals, hence onto the fully dualizable objects for every target, and then the
field theories form an `∞`-groupoid.

## Main results

* `CobordismLow.DimensionTwo.cobordism_hypothesis_framed_dimension_two_of`: both parts of the
  hypothesis from the locality, the attachments and the values on the generators.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord
  HomotopicalAlgebra
open Canon (mapSpace componentsSubcomplex)

namespace CobordismLow.DimensionTwo

open Framed Local Generation

/-- **The hypothesis from the locality, the attachments and the values on the generators.** -/
theorem cobordism_hypothesis_framed_dimension_two_of
    (hP2 : Local.IsLocal (framedSub.ι ≫ forgetLabels))
    {O B : Local.Diagram 2} {v : O ⟶ noCriticalSub.toDiagram} {i : O ⟶ B} [Mono i]
    {cap : B ⟶ minimumSub.toDiagram}
    (hG0 : ∃ (P : Local.Diagram 2) (a : noCriticalSub.toDiagram ⟶ P) (c : B ⟶ P)
      (e : P ⟶ minimumSub.toDiagram), IsPushout v i a c ∧ Local.IsLocal e ∧
        a ≫ e = Sub.homOfLE noCriticalSub_le ∧ c ≫ e = cap)
    {S S' : SSet.{0}} {w : (part pairOld).toDiagram ⋙ tensorRight S ⟶ minimumSub.toDiagram}
    {w' : (part pairOld).toDiagram ⋙ tensorRight S' ⟶ birthSub.toDiagram}
    (hPairs1 : IsPairAttached w
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairOld_le_long)) (tensorRight S))
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairLong_le)) (tensorRight S))
      (Sub.homOfLE (minimumSub_le.trans saddleSub_le)))
    (hPairs2 : IsPairAttached w'
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairOld_le_long)) (tensorRight S'))
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairLong_le)) (tensorRight S'))
      (Sub.homOfLE (birthSub_le.trans maximumSub_le)))
    (U : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2,
      Set (SSet.π₀ (mapSpace B (model C))))
    (T₀ : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2,
      Set (SSet.π₀ (mapSpace (part pairOld).toDiagram (model C))))
    (hA0 : ∀ C, IsSymmetricMonoidalComplete C → HasDuals C → Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp v (model C))
        (mapSpace.precomp i (model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U C)).ι ≫
        pullback.fst _ _ ≫
          mapSpace.precomp (Slices.elementMap (labelledPoint fun _ ↦ False)) (model C)))
    (hA1 : ∀ C, IsSymmetricMonoidalComplete C → HasDuals C →
      ExtendsOver C (classesOver (Sub.homOfLE (part_mono pairOld_le_long)) (T₀ C))
        (Sub.homOfLE (part_mono pairLong_le)))
    (hA2 : ∀ C, IsSymmetricMonoidalComplete C → HasDuals C →
      ∀ y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌,
        SSet.π₀.mk y ∈ classesOver w' (pointClasses (T₀ C) S'))
    (hA3 : ∀ C, IsSymmetricMonoidalComplete C → HasDuals C →
      ∀ y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌,
        SSet.π₀.mk y ∈ classesOver (w ≫ Sub.homOfLE (minimumSub_le.trans saddleSub_le))
          (pointClasses (T₀ C) S))
    (hClasses : ∀ C, IsSymmetricMonoidalComplete C → HasDuals C →
      classesOver w (pointClasses (T₀ C) S) = classesOver cap (U C))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 2 2) C) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 2 2) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint 2 C ∧
          HigherCat.IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 2 2) C) ∧
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint 2 C)) := by
  have h2 : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2),
      IsSymmetricMonoidalComplete C → HasDuals C →
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint 2 C) := fun C hC hd ↦
    isWeakEquivalence_evalPoint_of_classes hP2 C hC
      (isWeakEquivalence_evalAt_labelledPoint (isTarget_of_isSymmetricMonoidalComplete hC) hG0
        (U C) (hA0 C hC hd) (hA1 C hC hd) hPairs1 hPairs2 (hClasses C hC hd) (hA3 C hC hd)
        (hA2 C hC hd))
  have h1 := DualPart.exists_equivalence_fullyDualizableCore h2
  have hconst := isEssentiallyConstant_symmMonoidalFun_pBordFrGamma 2 h1 C hC
  exact ⟨⟨hconst, h1 C hC⟩, fun hd ↦ ⟨hconst, h2 C hC hd⟩⟩

end CobordismLow.DimensionTwo
