import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Models
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Projection
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.ThetaFlags

/-!
# The levels of the classification diagram of families of boxes

The reading of families of boxes in little cubes inverts renumberings, so it gives a map of
classification diagrams.  At the length `k` both sides lie over the groupoid of shapes; over a
shape the chains of families of boxes are flags, these model cells, and so do the carriers of the
cubes.  So the map at length `k` is a weak equivalence as soon as the carriers of the cubes of
every shape map by a weak equivalence to the part over it.

## Main definitions

* `FactorizationHomology.boxReading n`: families of boxes read in little cubes.

## Main results

* `FactorizationHomology.ChainLevels.classificationMap_coreProjection`
* `FactorizationHomology.ChainLevels.isWeakEquivalence_classificationMap_app`
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

variable (n) in
/-- Families of boxes read in little cubes. -/
abbrev boxReading : nerve (BoxTuple n) ⟶ LittleCubesOperad n :=
  nerveMap (BoxTuple.toCubeFam n) ≫ LittleCubesOperad.ofNerve n

/-- The reading of a renumbering is invertible. -/
theorem isInvertibleEdge_boxReading ⦃U V : BoxTuple n⦄ (f : U ⟶ V)
    (hf : BoxTuple.reindexing f) :
    IsInvertibleEdge (Edge.mk' ((boxReading n).app _ (ComposableArrows.mk₁ f))) := by
  obtain ⟨e, he⟩ := hf
  refine isInvertibleEdge_of_edge_eq ?_
    (LittleCubesOperad.isInvertibleEdge_of_bijective ((BoxTuple.toCubeFam n).map f) e fun i => by
      rw [BoxTuple.index_toCubeFam_map]
      exact he i)
  refine congrArg ((LittleCubesOperad.ofNerve n).app (op ⦋1⦌)) ?_
  exact ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The reading of families of boxes lies over their index sets. -/
theorem boxReading_proj :
    boxReading n ≫ LittleCubesOperad.proj n = nerveMap (BoxTuple.indexFunctor n) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun F => ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (CubeFam.isConstantOnEdges_indexFunctor n)
    d.unop.len ((F : ComposableArrows (BoxTuple n) d.unop.len) ⋙ BoxTuple.toCubeFam n)).trans ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact BoxTuple.index_toCubeFam_map _

namespace ChainLevels

variable {k : ℕ}

/-- The reading of chains of families of boxes lies over their shapes. -/
theorem classificationMap_coreProjection :
    (classificationMap (boxReading n) isInvertibleEdge_boxReading).app (op ⦋k⦌) ≫
        LittleCubesOperad.coreProjection n k = nerveMap (chainShape n k) := by
  have := InfinityCat.NerveChains.isIso_toCore (C := FinPtd.{0}) (k := k)
  have h : curry (evalChain (BoxTuple.reindexing (n := n)) (op ⦋k⦌) ≫ boxReading n) ≫
      (ihom (Δ[k] : SSet.{0})).map (LittleCubesOperad.proj n) =
        nerveMap (chainShape n k) ≫ curry (InfinityCat.NerveChains.coreEval FinPtd.{0} k) := by
    rw [← curry_natural_right, Category.assoc, boxReading_proj, ← curry_natural_left]
    refine congrArg curry (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (BoxTuple.indexFunctor n).map_comp _ _
  exact (Category.assoc _ _ _).symm.trans
    ((Iso.comp_inv_eq _).2 ((cancel_mono (InfinityCat.core _).ι).1 h))

/-- Over a shape, a map that reads chains of families of boxes in little cubes agrees on flags
with the map of their cells. -/
theorem flags_comp_overSimplexMap {x : ComposableArrows FinPtd.{0} k}
    {p : (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)) : SSet.{0}) ⟶
      nerve (ChainShapes k)}
    {f : nerve (Canon.ChainLevel (BoxTuple.reindexing (n := n)) k) ⟶
      (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)) : SSet.{0})}
    (hf : f ≫ (InfinityCat.core _).ι =
      curry (evalChain (BoxTuple.reindexing (n := n)) (op ⦋k⦌) ≫ boxReading n))
    (w : f ≫ p = nerveMap (chainShape n k))
    (hp : cellsToCore n x ≫ p = SSet.const (groupoidNerveVertex ⟨x⟩)) :
    nerveMap (flagFibre n x) ≫ (SSet.fibreNerve w ⟨x⟩ ≫
        SSet.overSimplexMap f p (groupoidNerveVertex ⟨x⟩)) =
      (chainForest x).ofFlags n ≫ SSet.overPointLift (cellsToCore n x) hp := by
  have key : nerveMap (flagLevel n x) ≫ f = (chainForest x).ofFlags n ≫ cellsToCore n x := by
    refine (cancel_mono (InfinityCat.core _).ι).1 ?_
    rw [Category.assoc, hf, Category.assoc, cellsToCore, Subcomplex.lift_ι,
      curry_cellEval_ofFlags]
    rfl
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun F => ?_
  refine Subtype.ext (Prod.ext (eq_of_stdSimplex_zero _ _) ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app key l) F

/-- **The levels of the classification diagram.** If over the shape of every chain of length `k`
the carriers of the cubes model the part of the classifying diagram of the little cubes, then the
reading of boxes is a weak equivalence of classification diagrams at the length `k`. -/
theorem isWeakEquivalence_classificationMap_app
    (hcubes : ∀ (x : ComposableArrows FinPtd.{0} k) (h : ((chainForest x).ofCarriers n ≫
        cellsToCore n x) ≫ LittleCubesOperad.coreProjection n k =
          SSet.const (groupoidNerveVertex ⟨x⟩)),
      Canon.IsWeakEquivalence
        (SSet.overPointLift ((chainForest x).ofCarriers n ≫ cellsToCore n x) h)) :
    Canon.IsWeakEquivalence
      ((classificationMap (boxReading n) isInvertibleEdge_boxReading).app (op ⦋k⦌)) := by
  refine @Canon.IsWeakEquivalence.of_liftsIsos_of_fibreNerve _ _ _ _ _ _ liftsIsos_chainShape _
    (LittleCubesOperad.coreProjection n k) LittleCubesOperad.fibration_coreProjection _
    classificationMap_coreProjection fun ⟨x⟩ => ?_
  refine ((isWeakEquivalence_nerveMap_flagFibre (n := n) (x := x)).comp_iff_right).1 ?_
  have hsq := flags_comp_overSimplexMap
    (f := (classificationMap (boxReading n) isInvertibleEdge_boxReading).app (op ⦋k⦌))
    (Subcomplex.lift_ι _ (range_curry_evalChain_le isInvertibleEdge_boxReading (op ⦋k⦌)))
    classificationMap_coreProjection (cellsToCore_coreProjection x)
  refine (congrArg Canon.IsWeakEquivalence hsq).mpr ?_
  refine ((chainForest x).isWeakEquivalence_ofFlags).comp
    (((chainForest x).isWeakEquivalence_ofCarriers.comp_iff_right).1 ?_)
  have h : ((chainForest x).ofCarriers n ≫ cellsToCore n x) ≫
      LittleCubesOperad.coreProjection n k = SSet.const (groupoidNerveVertex ⟨x⟩) := by
    rw [Category.assoc, cellsToCore_coreProjection, SSet.comp_const]
  have e : (chainForest x).ofCarriers n ≫
      SSet.overPointLift (cellsToCore n x) (cellsToCore_coreProjection x) =
        SSet.overPointLift ((chainForest x).ofCarriers n ≫ cellsToCore n x) h :=
    SSet.hom_ext_overPoint rfl
  exact (congrArg Canon.IsWeakEquivalence e).mpr (hcubes x h)

end ChainLevels

end FactorizationHomology

end
