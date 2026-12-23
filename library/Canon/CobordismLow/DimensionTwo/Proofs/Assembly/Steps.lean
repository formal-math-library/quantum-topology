import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Comparison
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachedEvaluation
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairAssembly
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Loop

/-!
# Evaluation at the labelled point along the filtration

The bordisms with minima are those without critical points with a cap attached, and both later
steps attach families of cancelling pairs.  So evaluation at the labelled point on maps out of all
framed functions is a weak equivalence as soon as it is one on the pairs of a map out of the
bordisms without critical points and a cap in chosen components with the boundary it prescribes,
maps extend along the configuration of a pair, the maps over the chosen caps are those over the
chosen old data of the first family, and every map restricts to chosen components on both families.

## Main results

* `CobordismLow.Local.elementMap_comp`: maps of vertices compose.
* `CobordismLow.DimensionTwo.Generation.isWeakEquivalence_evalAt_labelledPoint`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open Canon (mapSpace componentsSubcomplex)
open MonoidalCategory

namespace CobordismLow.Local

variable {N : ℕ} {F G : Diagram N} {d : Index N}

/-- The map of a vertex followed by a map of diagrams is the map of the image of the vertex. -/
theorem elementMap_comp (x : (F.obj d) _⦋0⦌) (f : F ⟶ G) :
    Slices.elementMap x ≫ f = Slices.elementMap ((f.app d).app (op ⦋0⦌) x) := by
  ext e l u
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality u) l) _).trans ?_
  exact congrArg ((G.map u).app l) (NatTrans.naturality_apply (f.app d) _ x)

end CobordismLow.Local

namespace CobordismLow.DimensionTwo.Generation

open Framed Local

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Evaluation at the labelled point on framed functions.** Let the bordisms with minima be, up
to a local map, those without critical points with the cap attached, and let the two families of
pairs attach the steps above them.  With `T₀` the chosen components on the old data of a pair and
`U` those of the cap, evaluation at the labelled point is a weak equivalence when it is one on the
pairs with cap in `U`, maps extend along the configuration over `T₀`, the first family sees the
components of the cap, and every map restricts to `T₀` on both families. -/
theorem isWeakEquivalence_evalAt_labelledPoint (hC : Local.IsTarget C)
    {O B : Local.Diagram 2} {v : O ⟶ noCriticalSub.toDiagram} {i : O ⟶ B} [Mono i]
    {cap : B ⟶ minimumSub.toDiagram}
    (hattach : ∃ (P : Local.Diagram 2) (a : noCriticalSub.toDiagram ⟶ P) (c : B ⟶ P)
      (e : P ⟶ minimumSub.toDiagram), IsPushout v i a c ∧ Local.IsLocal e ∧
        a ≫ e = Sub.homOfLE noCriticalSub_le ∧ c ≫ e = cap)
    (U : Set (SSet.π₀ (mapSpace B (model C))))
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp v (model C))
        (mapSpace.precomp i (model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U)).ι ≫
        pullback.fst _ _ ≫
          mapSpace.precomp (Slices.elementMap (labelledPoint fun _ ↦ False)) (model C)))
    {T₀ : Set (SSet.π₀ (mapSpace (part pairOld).toDiagram (model C)))}
    (hA : ExtendsOver C (classesOver (Sub.homOfLE (part_mono pairOld_le_long)) T₀)
      (Sub.homOfLE (part_mono pairLong_le)))
    {S S' : SSet.{0}} {w : (part pairOld).toDiagram ⋙ tensorRight S ⟶ minimumSub.toDiagram}
    {w' : (part pairOld).toDiagram ⋙ tensorRight S' ⟶ birthSub.toDiagram}
    (hw : IsPairAttached w
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairOld_le_long)) (tensorRight S))
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairLong_le)) (tensorRight S))
      (Sub.homOfLE (minimumSub_le.trans saddleSub_le)))
    (hw' : IsPairAttached w'
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairOld_le_long)) (tensorRight S'))
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairLong_le)) (tensorRight S'))
      (Sub.homOfLE (birthSub_le.trans maximumSub_le)))
    (hclasses : classesOver w (pointClasses T₀ S) = classesOver cap U)
    (hforce : ∀ y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk y ∈ classesOver (w ≫ Sub.homOfLE (minimumSub_le.trans saddleSub_le))
        (pointClasses T₀ S))
    (hexchange : ∀ y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk y ∈ classesOver w' (pointClasses T₀ S')) :
    IsWeakEquivalence (coherentNat.evalAt (F := framedSub.toDiagram)
      (G := Functor.uncurry.obj C) (objectIndex 2) (labelledPoint CriticalData.IsFramed)) := by
  obtain ⟨P, a, c, e, sq, he, hae, rfl⟩ := hattach
  have h₁ := Local.isWeakEquivalence_eval_of_attached hC sq he U hbase
  rw [hae, ← Canon.mapSpace.precomp_comp, Local.elementMap_comp, ← hclasses] at h₁
  have h₂ := isWeakEquivalence_evalAt_framedSub_of_pairs hC hA hw hw' hforce hexchange _ h₁
  rw [Local.elementMap_comp, Slices.elementMap_app_id] at h₂
  exact h₂

end CobordismLow.DimensionTwo.Generation
