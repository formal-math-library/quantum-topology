import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.DataCells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.GammaCells
import Canon.TensorCat.TC.Presentation.Proofs.Strings.CompletedCells

/-!
# Labellings of diagrams by strings

A natural family of maps from the anchored strings of finite tensor categories to a diagram over
finite pointed sets is a labelling when the images of the cells exhaust it, their ends are Kan
fibrations and the ends of a string over a point go to one component.  Labellings pass to
injectively fibrant replacements and to completions of the underlying fold Segal spaces.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.IsLabelling`
-/

universe w v

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open HigherCat (underlyingSegal)
open HigherCat.Bridge (ofGammaSpace)
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace ComparisonTheorems.TCPresentation

/-- The ends of the cells of an injectively fibrant space are Kan fibrations. -/
theorem Cells.hasFibrantEnds {n : ℕ} {I : CellLabels.{w} n} {X : MultiSimplicialSpace.{v} n}
    (hX : IsInjectivelyFibrant X) (c : Cells I X) : c.HasFibrantEnds := by
  induction I with
  | last O => trivial
  | cons O H ih =>
    exact ⟨fun k ↦ fibration_source_target hX k.unop,
      fun i j ↦ ih i j (isInjectivelyFibrant_hom _ _ hX) (c.2 i j)⟩

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)

/-- A natural family of maps from the anchored strings is a labelling when the images of the cells
exhaust its target, their ends are Kan fibrations and the ends of a string over a point go to one
component. -/
structure IsLabelling {T : GammaSpace.{v} 3} (U : UTrans P.stringSpace.anchored T) : Prop where
  /-- The ends of the cells are Kan fibrations. -/
  hasFibrantEnds : ((ofMorita d.cells.anchor).map (levelTrans U 1)).HasFibrantEnds
  /-- The cells exhaust the space. -/
  isExhaustive : ((ofMorita d.cells.anchor).map (levelTrans U 1)).IsExhaustive
  /-- The ends of a string over a point go to one component. -/
  joinsEnds (f : P.cat 1 0 1) : SSet.π₀.mk (onObject (levelTrans U 1) (anchorObj
      (objPoint ((P.restrB 1 0 (SimplexCategory.δ 1)).obj f) : (P.stringSpace.level 1).Object))) =
    SSet.π₀.mk (onObject (levelTrans U 1) (anchorObj
      (objPoint ((P.restrB 1 0 (SimplexCategory.δ 0)).obj f) : (P.stringSpace.level 1).Object)))

namespace IsLabelling

variable {d} {T X : GammaSpace.{v} 3} {U : UTrans P.stringSpace.anchored T} (hU : IsLabelling d U)

include hU

/-- A labelling passes to an injectively fibrant diagram weakly equivalent to the given one. -/
theorem comp_ofHom (hT : ∀ p, SSet.KanComplex (T.obj p)) (hX : IsInjectivelyFibrant X) {η : T ⟶ X}
    (hη : IsLevelwiseWeakEquivalence η) : IsLabelling d (compTrans U (ofHom η)) where
  hasFibrantEnds := Cells.hasFibrantEnds (hX.gammaLevel _) _
  isExhaustive := by
    have h : IsLevelwiseWeakEquivalence (TensorMoritaCells.mapLevel η 1) :=
      fun k ↦ hη (SegalGamma.mk 1, k)
    have key := hU.isExhaustive.map_of_isLevelwiseWeakEquivalence
      (fun k ↦ hT (SegalGamma.mk 1, k)) (hX.gammaLevel _) h hU.hasFibrantEnds
    rwa [← Cells.map_comp] at key
  joinsEnds f := π₀_mk_map (TensorMoritaCells.mapLevel η 1) (hU.joinsEnds f)

/-- A labelling passes to a completion of the fold Segal spaces underlying an injectively fibrant
diagram. -/
theorem completed {Z : GammaSpace.{v} 3} (hT : IsInjectivelyFibrant T) (hZ : IsInjectivelyFibrant Z)
    (i : ofGammaSpace T ⋙ underlyingSegal 3 ⟶ ofGammaSpace Z)
    (hi : ∀ m, HigherCat.IsCompletion (i.app m)) :
    IsLabelling d (compTrans (globularTrans U) (ofHom (fromGlobular i))) where
  hasFibrantEnds := Cells.hasFibrantEnds (hZ.gammaLevel _) _
  isExhaustive := by
    have e {S : GammaSpace.{v} 3} (V : UTrans P.stringSpace.anchored S) (η : S ⟶ Z) :
        (ofMorita d.cells.anchor).map (levelTrans (compTrans V (ofHom η)) 1) =
          ((ofMorita d.cells.anchor).map (levelTrans V 1)).map
            (ofHom (TensorMoritaCells.mapLevel η 1)) :=
      Cells.map_comp (levelTrans V 1) (ofHom (TensorMoritaCells.mapLevel η 1)) _
    rw [e (globularTrans U) (fromGlobular i)]
    refine Cells.IsExhaustive.of_isStrictLabelMap (hT.gammaLevel _)
      (isStrictLabelMap_fromGlobular i hT hZ hi) ?_
    exact Cells.map_comp _ _ _ ▸ hU.isExhaustive
  joinsEnds f := π₀_mk_map (TensorMoritaCells.mapLevel (fromGlobular i) 1)
    (π₀_mk_eq_of_globularInclusion (hU.joinsEnds f))

end IsLabelling

end ComparisonTheorems.TCPresentation
