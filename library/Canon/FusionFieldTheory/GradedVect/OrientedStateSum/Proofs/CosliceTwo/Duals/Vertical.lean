import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictSection
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.TopConstant
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.VerticalLines

/-!
# Vertical edges of the top line are right adjoints

On the line of top cells both pins are redundant, so the levels are the undercategories over the
grids `(k, 0)`. An edge there over an identity is the image of a vertical edge of a décalage, which
is adjointable, so in the homotopy bicategory it has a left adjoint.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.underPart`, `IsVerticalEdge`: edges over identities.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_toUnder_top`
* `FusionFieldTheory.CosliceTwo.exists_leftAdjoint_vertical`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Local (Index IsTarget)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (colCollapse lineFunctor)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The undercategory part of a top line: the first factor under both pins. -/
def underPart (Z : Canon.GammaSpace.{0} 3) (r : ℕ) (n m : SimplexCategory) :
    ((lineCells (levels Z) (r : SegalGamma) 0).obj (op n)).obj (op m) ⟶
      (Codiagonal.total (Codiagonal.decalage ((gridPower Z).obj
        (op ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj m)))) r).obj (op n) :=
  ((lineMap (toUnder Z) (r : SegalGamma) 0).app (op n)).app (op m)

/-- The vertical line in the undercategory over the point. -/
abbrev verticalPart (Z : Canon.GammaSpace.{0} 3) (r : ℕ) :=
  (Codiagonal.verticalTotal (Codiagonal.decalage ((gridPower Z).obj
    (op ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj ⦋0⦌)))) r).app (op ⦋1⦌)

/-- An arrow over an identity: the image of the vertical line under the unit. -/
def IsVerticalEdge (Z : Canon.GammaSpace.{0} 3) (r : ℕ)
    (f : levelPoint (lineCells (levels Z) (r : SegalGamma) 0) 1) : Prop :=
  SSet.π₀.mk ((underPart Z r ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) f) ∈ Set.range (SSet.mapπ₀ (verticalPart Z r))

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

/-- A map of lines is a weak equivalence where the map of families is. -/
theorem isWeakEquivalence_lineMap_app
    {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} (α : T ⟶ T')
    {r : SegalGamma} {i : Fin 2} {n k : SimplexCategoryᵒᵖ}
    (h : IsWeakEquivalence
      (((α.app n).app r).app ((sliceFunctor i (zeroIndex 2)).op.obj k))) :
    IsWeakEquivalence (((lineMap α r i).app n).app k) :=
  h

/-- A map of diagrams over grids, read at one label, length and grid. -/
theorem byLength_map_app
    {F G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)} (α : F ⟶ G)
    (r : SegalGamma) (n : SimplexCategoryᵒᵖ) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((byLength ⋙ asCells).map α).app ((r, n), q) =
      ((α.app q).app r).app (lineFunctor.op.obj n) :=
  rfl

include hZ hZ' in
/-- Over a grid without strict steps the pin of the base is redundant. -/
theorem isWeakEquivalence_pinnedValue_top (r : ℕ) (k n : SimplexCategory) :
    IsWeakEquivalence (hoPullback.fst
      ((projValue Z (totalEval r n)).app (op (topPlace k)))
      ((strictValue Z (totalEval r n)).app (op (topPlace k)))) := by
  have : SSet.KanComplex
      ((gridValue Z Codiagonal.decalageFunctor (totalEval r n)).obj (op (topPlace k))) :=
    Codiagonal.kanComplex_obj (isTarget_gridDecalage hZ hZ' _) (Codiagonal.lineIndex r n)
  have : SSet.KanComplex ((gridValue Z rowsConstant (totalEval r n)).obj (op (topPlace k))) :=
    Codiagonal.kanComplex_obj (isTarget_rowsConstant hZ hZ' _) (Codiagonal.lineIndex r n)
  have : SSet.KanComplex
      ((Codiagonal.colLevels.op ⋙ gridValue Z rowsConstant (totalEval r n)).obj
        (op (topPlace k))) :=
    Codiagonal.kanComplex_obj (isTarget_rowsConstant hZ hZ' _) (Codiagonal.lineIndex r n)
  exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
    (isWeakEquivalence_gridBase_top hZ hZ' r k (op n))

include hZ hZ' in
/-- Over grids without strict steps the pinned objects do not depend on the top direction. -/
theorem isWeakEquivalence_basePinned_toZero (r : ℕ) (k : SimplexCategory) :
    IsWeakEquivalence ((((basePinned Z).obj (r : SegalGamma)).obj (op ⦋0⦌)).map
      (toZero (topPlace k)).op) := by
  have key : ∀ (q : Fin 2 → SimplexCategory) (f : topPlace k ⟶ q), q = topPlace ⦋0⦌ →
      IsWeakEquivalence ((pinnedValue Z (totalEval r ⦋0⦌)).map f.op) := by
    rintro q f rfl
    obtain rfl : f = topCollapse k := Codiagonal.entries_ext
      (SimplexCategory.isTerminalZero.hom_ext _ _) (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_pinnedValue_top hZ hZ' r k ⦋0⦌)
      ((congrArg IsWeakEquivalence ((hoPullbackFunctor.fst (projValue Z (totalEval r ⦋0⦌))
        (strictValue Z (totalEval r ⦋0⦌))).naturality (topCollapse k).op)).mpr
          ((isWeakEquivalence_pinnedValue_top hZ hZ' r ⦋0⦌ ⦋0⦌).comp
            (isWeakEquivalence_gridUnder_top hZ hZ' r k)))
  have h := key _ (toZero (topPlace k)) (funext fun i ↦ by fin_cases i <;> rfl)
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_isIso ((basePinnedIso Z r ⦋0⦌).hom.app _)) ?_
  exact (congrArg IsWeakEquivalence
    ((basePinnedIso Z r ⦋0⦌).hom.naturality (toZero (topPlace k)).op)).mpr
      ((isWeakEquivalence_of_isIso _).comp h)

include hZ hZ' in
/-- Over grids without strict steps the levels are the undercategories. -/
theorem isWeakEquivalence_toUnder_topGrid (r : ℕ) (n : SimplexCategoryᵒᵖ) (k : SimplexCategory)
    {q : (Fin 2 → SimplexCategory)ᵒᵖ} (hq : q = op (topPlace k)) :
    IsWeakEquivalence ((((toUnder Z).app n).app (r : SegalGamma)).app q) := by
  subst hq
  have h₁ := isWeakEquivalence_restrictObjectsι_app_app_app
    ((basePinned Z).obj (r : SegalGamma)) (kanComplex_basePinned hZ hZ' (r : SegalGamma)) n
    (op (topPlace k)) (isWeakEquivalence_basePinned_toZero hZ hZ' r k)
  let p := (((r : SegalGamma), n), op (topPlace k))
  have hT := isTarget_gridPower hZ hZ'
  have hB := fun q ↦ Codiagonal.isTarget_constantColumns (isSymmetricMonoidal_rowCells (hT q))
  have : SSet.KanComplex (((byLength ⋙ asCells).obj (gridUnder Z)).obj p) :=
    Codiagonal.kanComplex_obj (Codiagonal.isTarget_decalage (hT (op (topPlace k))))
      ((r : SegalGamma), lineFunctor.op.obj n)
  have : SSet.KanComplex (((byLength ⋙ asCells).obj (gridBase Z)).obj p) :=
    Codiagonal.kanComplex_obj (hB (op (topPlace k))) ((r : SegalGamma), lineFunctor.op.obj n)
  have : SSet.KanComplex
      (((byLength ⋙ asCells).obj (Codiagonal.colLevels.op ⋙ gridBase Z)).obj p) :=
    Codiagonal.kanComplex_obj (hB (Codiagonal.colLevels.op.obj (op (topPlace k))))
      ((r : SegalGamma), lineFunctor.op.obj n)
  have h₂ : IsWeakEquivalence (hoPullback.fst (((byLength ⋙ asCells).map (gridProj Z)).app p)
      (((byLength ⋙ asCells).map (strictBase Z)).app p)) :=
    isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
      ((congrArg IsWeakEquivalence (byLength_map_app (strictBase Z) _ _ _)).mpr
        (isWeakEquivalence_gridBase_top hZ hZ' r k n))
  rw [toUnder_app_app_app]
  exact h₁.comp h₂

include hZ hZ' in
/-- **On the line of top cells the levels are the undercategories.** -/
theorem isWeakEquivalence_toUnder_top (r : ℕ) (n k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((lineMap (toUnder Z) (r : SegalGamma) 0).app n).app k) :=
  isWeakEquivalence_lineMap_app (toUnder Z)
    (isWeakEquivalence_toUnder_topGrid hZ hZ' r n k.unop rfl)

/-- The classes of the vertical line of a total space are those of the strict line. -/
theorem range_mapπ₀_verticalTotal (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    Set.range (SSet.mapπ₀
        ((Codiagonal.verticalTotal (Codiagonal.decalage C) r).app (op ⦋1⦌))) ⊆
      Set.range fun x ↦ SSet.π₀.mk ((decalageLine r C (op ⦋1⦌)).app (op ⦋0⦌) x) := by
  rintro _ ⟨c, rfl⟩
  let D := Codiagonal.decalage C
  let u := (NatTrans.op verSlice).app (op ⦋1⦌)
  have hs : Function.Surjective (SSet.mapπ₀ ((D.obj (r : SegalGamma)).map u ≫
      (Codiagonal.toLevels D r).app (Codiagonal.verIndex.op.obj (op ⦋1⦌)))) := by
    have : IsIso u :=
      @isIso_op _ _ _ _ _ ((isIso_pi_iff _).2 fun i ↦ by
        fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _)))
    exact ((isWeakEquivalence_of_isIso _).comp
      (Codiagonal.isWeakEquivalence_toLevels D r _)).bijective_mapπ₀.2
  obtain ⟨c', hc'⟩ := hs c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c'
  subst hc'
  exact ⟨x, rfl⟩

/-- The map from the vertical lines at a point. -/
theorem mapPoint_linesToUnder (x : levelPoint (decalageLines Z 1) 1) :
    mapPoint (linesToUnder Z 1) x = (linesToUnderApp Z 1 (op ⦋1⦌) (op ⦋0⦌)).app (op ⦋0⦌) x :=
  rfl

-- The lines of the undercategories unfold to total spaces through several functor categories.
set_option maxHeartbeats 800000 in
/-- The undercategory part of an edge. -/
theorem mapPoint_toUnder (f : levelPoint (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 0) 1) :
    mapPoint (lineMap (toUnder Z) ((1 : ℕ) : SegalGamma) 0) f =
      (underPart Z 1 ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) f :=
  rfl

/-- An edge over an identity comes, up to homotopy, from the vertical lines of the décalages. -/
theorem exists_vertical_lift {f : levelPoint (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 0) 1}
    (hv : IsVerticalEdge Z 1 f) :
    ∃ x : levelPoint (decalageLines Z 1) 1, SSet.π₀.mk
        ((linesToUnderApp Z 1 (op ⦋1⦌) (op ⦋0⦌)).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((underPart Z 1 ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) f) := by
  have h : SSet.π₀.mk ((underPart Z 1 ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) f) ∈ Set.range fun x ↦
      SSet.π₀.mk ((decalageLine 1 ((gridPower Z).obj (op (topPlace ⦋0⦌))) (op ⦋1⦌)).app
        (op ⦋0⦌) x) :=
    range_mapπ₀_verticalTotal _ 1 hv
  exact ⟨h.choose, h.choose_spec⟩

include hZ hZ' in
/-- The levels of the top line are Kan complexes. -/
theorem kanComplex_topLevels (r : ℕ) (n k : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((lineCells (levels Z) (r : SegalGamma) 0).obj n).obj k) :=
  (isTarget_levels hZ hZ' n).kan
    ((r : SegalGamma), (sliceFunctor 0 (zeroIndex 2)).op.obj k)

include hZ hZ' in
/-- The undercategories of the top line are Kan complexes. -/
theorem kanComplex_topUnder (r : ℕ) (n k : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((lineCells (underLevels Z) (r : SegalGamma) 0).obj n).obj k) :=
  Codiagonal.kanComplex_obj (Codiagonal.isTarget_decalage
    (isTarget_gridPower hZ hZ' ((sliceFunctor 0 (zeroIndex 2)).op.obj k)))
      ((r : SegalGamma), lineFunctor.op.obj n)

include hZ hZ' in
/-- Edges over identities are adjointable. -/
theorem isAdjointable_of_isVerticalEdge (hd : HasDuals (HigherCat.Bridge.ofGammaSpace Z))
    {f : levelPoint (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 0) 1}
    (hv : IsVerticalEdge Z 1 f) :
    IsAdjointable (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 0) f :=
  have ⟨x, h⟩ := exists_vertical_lift hv
  have h' := (congrArg SSet.π₀.mk (mapPoint_linesToUnder (Z := Z) x)).trans
    (h.trans (congrArg SSet.π₀.mk (mapPoint_toUnder f)).symm)
  IsAdjointable.of_map (lineMap (toUnder Z) ((1 : ℕ) : SegalGamma) 0)
    (kanComplex_topLevels hZ hZ' 1) (kanComplex_topUnder hZ hZ' 1)
    (isWeakEquivalence_toUnder_top hZ hZ' 1)
    (((isAdjointable_decalageLines hZ hZ' hd x).map (linesToUnder Z 1)).congr h')

include hZ hZ' in
/-- **In the line of top cells an arrow over an identity is a right adjoint.** -/
theorem exists_leftAdjoint_vertical (hd : HasDuals (HigherCat.Bridge.ofGammaSpace Z))
    (hrows : ∀ a, IsSegalSpace ((lineCells (levels Z) ((1 : ℕ) : SegalGamma) 0).obj a))
    (hcols : ∀ b, IsSegalSpace (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 0 ⋙
      (evaluation _ _).obj b))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} (v : a ⟶ b)
    (hv : IsVerticalEdge Z 1 (mapPoint (pinnedι _) v.edge)) :
    ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l v) :=
  exists_leftAdjoint hrows hcols (isCompleteSegalSpace_levels hZ hZ' (op ⦋2⦌) 1 0) v
    (isAdjointable_of_isVerticalEdge hZ hZ' hd hv)

end FusionFieldTheory.CosliceTwo
