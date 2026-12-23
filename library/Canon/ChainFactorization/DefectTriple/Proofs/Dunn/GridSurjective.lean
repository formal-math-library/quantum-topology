import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.DeltaExistence
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.CubeExtension

/-!
# Maps on grids extend to algebras over the little cubes

For `n ≥ 1` a map on the grids of boxes in the standard cube over the pointed sets of cells that
sends the maps under which every box of the target receives exactly one to coCartesian edges is,
up to natural equivalence over the pointed sets, the restriction of a symmetric monoidal map on
the families of unions of cubes.

## Main results

* `FactorizationHomology.Iterated.existsUnique_cells_map_of_isInert`.
* `FactorizationHomology.Iterated.exists_isSymMonFunctor_of_grids`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat
open InfinityCat.Rectification (segalNerve elements elementsBase elementsToTotal sectionOfLift
  upSimplex)
open Canon (MultiSimplex SegalGamma NerveSection EnAlgebra SmallGrid GridDiscs LittleDiscs)
open Canon.DiscAlgebra (labelledSection)

noncomputable section

namespace FactorizationHomology.Iterated

variable {n : ℕ}

/-- Under an inert map of grids of boxes every box of the target receives exactly one box. -/
theorem existsUnique_cells_map_of_isInert {X Y : BoxGrid n} (f : X ⟶ Y)
    (hf : MultiSimplex.IsInert f.1)
    (a : Fin (DeltaN.numCells ((toCubeGrid.{u} n).obj Y).shape)) :
    ∃! i, Grid.cells.map ((toCubeGrid.{u} n).map f) i = some a := by
  let θ := ((toCubeGrid.{u} n).map f).1.left
  let d := (DeltaN.cellEquiv ((toCubeGrid.{u} n).obj Y).shape).symm a
  obtain ⟨c, hc, huniq⟩ := existsUnique_cutCell θ hf d
  refine ⟨DeltaN.cellEquiv _ c, ?_, fun i hi => ?_⟩
  · refine (congrArg (Option.map (DeltaN.cellEquiv _)) ((congrArg (DeltaN.cutCell θ)
      ((DeltaN.cellEquiv _).symm_apply_apply c)).trans hc)).trans ?_
    exact congrArg some ((DeltaN.cellEquiv _).apply_symm_apply a)
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1
      (show (DeltaN.cutCell θ ((DeltaN.cellEquiv _).symm i)).map _ = some a from hi)
    exact ((DeltaN.cellEquiv _).apply_symm_apply i).symm.trans (congrArg _
      (huniq _ (he.trans (congrArg some ((DeltaN.cellEquiv _).symm_apply_apply e).symm))))

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- For `n ≥ 1` a map on grids that sends the maps under which every box receives exactly one to
coCartesian edges comes from an algebra over the little cubes. -/
theorem exists_isSymMonFunctor_of_grids (hq : IsSymmetricMonoidal q) (hn : 0 < n)
    (g : nerve (CubeGrid.{u} n) ⟶ V) (hg : g ≫ q = nerveMap Grid.cells)
    (hgc : ∀ {X Y : CubeGrid.{u} n} (f : X ⟶ Y),
      (∀ a, ∃! i, Grid.cells.map f i = some a) →
        IsCoCartesianEdge q (g.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    ∃ F : (cubeFamilies.{u} n : SSet.{u}) ⟶ V, IsSymMonFunctor (cubeFamilies.proj n) q F ∧
      AreNaturallyEquivalentOver q (CubeGrid.toCubeFamilies n ≫ F) g := by
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  let S := Rectification.symmetricMonoidal hq
  have hS : ∀ i, SSet.Quasicategory (S.diagram.obj i) := fun i ↦ S.isQuasicategory i
  -- the section on grids of boxes
  obtain ⟨l, hlt⟩ := Rectification.exists_liftTotal hq (boxMap n ≫ g)
  have hl : l ≫ elementsBase q = SSet.uliftFunctor.map (cutCells n) ≫ segalNerve := by
    rw [Rectification.lift_elementsBase hlt, Category.assoc, hg]
    rfl
  let sl := sectionOfLift (cutCells n) l hl
  have hsl : ∀ {X Y : BoxGrid n} (f : X ⟶ Y), MultiSimplex.IsInert f.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (sl.arrowValue f)) := fun f hf ↦ by
    refine (Rectification.isEquivalenceEdge_sectionOfLift_iff hq hl _).2 ?_
    rw [hlt]
    refine (congrArg (fun x => IsCoCartesianEdge q (g.app (op ⦋1⦌) x)) ?_).mpr
      (hgc ((toCubeGrid.{u} n).map f) (existsUnique_cells_map_of_isInert f hf))
    exact ComposableArrows.ext₁ (G := ComposableArrows.mk₁ ((toCubeGrid.{u} n).map f)) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨A, hA⟩ := exists_algebra_of_section (S := S)
    (s := NerveSection.reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).inv sl)
    fun f hf ↦ SSet.isEquivalenceEdge_mk'_app (hsl f hf) _
  -- the algebra over little discs and its extension
  obtain ⟨D, hD⟩ := EnAlgebra.exists_restrictsTo hn A
  obtain ⟨gD, hgD, t, ht, htG, hproj⟩ := exists_partMap_of_discAlgebra hq D
  have hg₀ : (SSet.uliftFunctor.map (cubesToPart n) ≫ gD ≫ elementsToTotal q) ≫ q =
      CubeCollage.cubesToFamilies n ≫ cubeFamilies.proj n := by
    rw [CubeCollage.cubesToFamilies_proj, ← cubesToPart_partToGamma, Functor.map_comp,
      Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((congrArg (gD ≫ ·)
      (Rectification.elementsToTotal_comp (I := FinPtd.{u}) (p := q))).trans hgD)
  obtain ⟨F, hF, hr⟩ := CubeCollage.exists_isSymMonFunctor_of_cubesPart
    hq.isCoCartesianFibration _ hg₀ hproj
  refine ⟨F, hF, ?_⟩
  let φ := boxPart n ≫ cubesToPart n
  have hgb : (SSet.uliftFunctor.map φ ≫ gD) ≫ elementsBase q =
      SSet.uliftFunctor.map (cutCells n) ≫ segalNerve :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hgD).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ segalNerve)
        ((Functor.map_comp _ _ _).symm.trans
          (congrArg SSet.uliftFunctor.map boxPart_cutCells)))))
  have hb : AreNaturallyEquivalentOver q
      ((SSet.uliftFunctor.map φ ≫ gD) ≫ elementsToTotal q) (boxCubes n ≫ F) := by
    have e := (hr.symm_of_nerve).precomp_of_quasicategory (SSet.uliftFunctor.map (boxPart n))
    have e₁ : SSet.uliftFunctor.map (boxPart n) ≫ SSet.uliftFunctor.map (cubesToPart n) ≫ gD ≫
        elementsToTotal q = (SSet.uliftFunctor.map φ ≫ gD) ≫ elementsToTotal q := by
      rw [Functor.map_comp, Category.assoc, Category.assoc]
    have e₂ : SSet.uliftFunctor.map (boxPart n) ≫ CubeCollage.cubesToFamilies n ≫ F =
        boxCubes n ≫ F := by
      rw [← boxPart_cubesToFamilies, Category.assoc]
    rwa [e₁, e₂] at e
  let sb := sectionOfLift (cutCells n) (SSet.uliftFunctor.map φ ≫ gD) hgb
  -- it inverts inert maps
  have hsb : ∀ {X Y : BoxGrid n} (f : X ⟶ Y), MultiSimplex.IsInert f.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (sb.arrowValue f)) := by
    obtain ⟨l', hl't⟩ := Rectification.exists_liftTotal hq (boxCubes n ≫ F)
    have hl' : l' ≫ elementsBase q = SSet.uliftFunctor.map (cutCells n) ≫ segalNerve := by
      rw [Rectification.lift_elementsBase hl't, Category.assoc, hF.1, boxCubes_proj]
    have e := (Rectification.isEquivalentTo_sectionOfLift_iff hq hgb hl').2 (hl't.symm ▸ hb)
    intro X Y f hf
    exact e.isEquivalenceEdge_app hS _
      ((Rectification.isEquivalenceEdge_sectionOfLift_iff hq hl' _).2 (by
        rw [hl't]
        exact hF.2 _ (isCoCartesianEdge_boxCubes f hf)))
  -- the two agree on small grids
  let G := sectionOfLift (partToGamma n) gD hgD
  obtain ⟨s₀, hs₀, -⟩ := NerveSection.exists_heq_of_eq
    (p' := nerveMap (SmallGrid.toBase n) ≫ nerveMap (SegalGamma.ofSimplices n))
    ((congrArg ((nerveMap (SmallGrid.toGrid n) ≫ (GridDiscs.toLittleDiscs n).ofNerve) ≫ ·)
      (discsToPart_partToGamma (n := n))).trans rfl)
    ((G.pullback (discsToPart n)).pullback
      (nerveMap (SmallGrid.toGrid n) ≫ (GridDiscs.toLittleDiscs n).ofNerve))
  let sc : NerveSection (nerveMap (SmallGrid.toBase n) ≫ nerveMap (cutGamma n)) S.diagram :=
    sb.pullback (nerveMap (smallToBox hn))
  have hsc : (s₀.reindex (cutGammaIso n).hom).IsEquivalentTo sc.app :=
    isEquivalentTo_smallCubes hn hS G
      (fun _ hx ↦ isEquivalenceEdge_sectionOfLift_of_isEquivalenceEdge hq hgD hx) s₀ sc hs₀
      fun x ↦ (sectionOfLift_heq φ boxPart_cutCells hgD hgb
        ((nerveMap (smallToBox hn)).app _ x)).trans
          (NerveSection.app_congr_heq G (smallToBox_boxPart hn x))
  let sA : NerveSection (nerveMap (cutGamma n)) S.diagram :=
    NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).hom
      (labelledSection A.1)
  have hsA : NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).inv sA =
      labelledSection A.1 :=
    NerveSection.reindex_reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n)
      (labelledSection A.1)
  have hsmall : ((NerveSection.reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).inv
        sb).pullback (nerveMap (smallToBox hn))).IsEquivalentTo
      fun {_} x ↦ ((NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
        (cutGammaIso n).inv sA).pullback (nerveMap (SmallGrid.toBase n))).app x := by
    obtain ⟨K, h₀, h₁, hK⟩ := ((isEquivalentTo_pullback_toGrid hD ht htG s₀ hs₀).trans hS
      (isEquivalentTo_reindex_inv hsc)).symm hS
    exact ⟨K, h₀, fun x => (h₁ x).trans (congrArg
      (fun k => NerveSection.app k ((nerveMap (SmallGrid.toBase n)).app _ x)) hsA.symm), hK⟩
  have e₁ := isEquivalentTo_pullback_toBase (S := S) hn sb sA hsb hsmall
  have e₂ : sl.IsEquivalentTo
      fun {_} x ↦ (sA.pullback (nerveMap (BoxGrid.toBase n))).app x := by
    obtain ⟨K, h₀, h₁, hK⟩ := hA.reindex (b := nerveMap (BoxGrid.toBase n))
      (t := (labelledSection A.1).pullback (nerveMap (BoxGrid.toBase n))) (cutGammaIso n).hom
    exact ⟨K, fun x => (h₀ x).trans (congrArg (fun k => NerveSection.app k x)
      (NerveSection.reindex_reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).symm sl)),
      h₁, hK⟩
  have e : sb.IsEquivalentTo sl.app := e₁.trans hS (e₂.symm hS)
  have h := (hb.symm_of_nerve.trans_of_nerve
    ((Rectification.isEquivalentTo_sectionOfLift_iff hq hgb hl).1 e)).precomp_of_quasicategory
      (gridMap.{u} n)
  rwa [hlt, ← Category.assoc, gridMap_boxCubes, ← Category.assoc, gridMap_boxMap,
    Category.id_comp] at h

end FactorizationHomology.Iterated
