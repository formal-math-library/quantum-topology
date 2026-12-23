/-
The cells at a unit extended to the resolved levels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.EdgeModels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathProducts

/-!
# The cells at a unit in the resolved levels

The cells at a unit of the points, the edges and the squares of the décalages extend to the
resolved levels with strict ends read by one value of the rows, and such extensions agree over
their strict ends on the faces: the ends of an edge are points, a square is a point at the first
chain and, moved along paths of the rows, at the last, and the last face of an edge is its row.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_rowTail`, `exists_rowPath`, `exists_rowStep`: values of the
  rows.
* `FusionFieldTheory.CosliceTwo.exists_pointExtension`, `exists_edgeExtension`,
  `exists_squareExtension`: the extensions.
* `FusionFieldTheory.CosliceTwo.sameOver_edgeExtension_face`,
  `sameOver_squareExtension_start`, `sameOver_squareExtension_finish`,
  `sameOver_edgeExtension_last`: **their faces.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)
open CobordismLow.Local (IsTarget)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The rows at an end of a horizontal edge. -/
abbrev horEndRows (e : Fin 2) : rowsValue Z m ⦋1⦌ ⦋0⦌ ⟶ rowsValue Z m ⦋0⦌ ⦋0⦌ :=
  gridValueMap Z rowsConstant (horEndEval m e)

/-- The rows at an end of a vertical edge. -/
abbrev verEndRows (e : Fin 2) : rowsValue Z m ⦋0⦌ ⦋1⦌ ⟶ rowsValue Z m ⦋0⦌ ⦋0⦌ :=
  gridValueMap Z rowsConstant (verEndEval m e)

variable {Z} {m}

/-- A value of the rows at an end of a horizontal edge. -/
theorem toRowsValue_horEnd {ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌}
    (hρ : toRowsValue Z m ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z m) (e : Fin 2) :
    toRowsValue Z m ⦋1⦌ ⦋0⦌ ≫ horEndRows Z m e ≫ ρ = edgeRowEnd Z m e := by
  rw [← Category.assoc, toRowsValue_move, Category.assoc, hρ]

/-- A value of the rows at an end of a vertical edge. -/
theorem toRowsValue_verEnd {ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌}
    (hρ : toRowsValue Z m ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z m) (e : Fin 2) :
    toRowsValue Z m ⦋0⦌ ⦋1⦌ ≫ verEndRows Z m e ≫ ρ =
      rowsVertex Z m (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) := by
  rw [← Category.assoc, toRowsValue_move, Category.assoc, hρ, sideRows_tail]

variable (Z m) in
/-- The row of an edge read as a cell has the vertices of the edge as ends. -/
theorem edgeRowValue_ends :
    edgeRowValue Z m ≫ stepEnds Z m = lift (edgeRowEnd Z m 0) (edgeRowEnd Z m 1) := by
  rw [stepEnds, CartesianMonoidalCategory.comp_lift, endCells_eq_stepMove, endCells_eq_stepMove]
  refine (congrArg₂ lift ?_ ?_).symm <;> refine NatTrans.ext (funext fun q ↦ ?_) <;>
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (vertexCell Z m).app q)
      ((((gridPower Z).obj q).obj (m : SegalGamma)).map_comp _ _).symm).trans
        ((map_vertexCell Z m q _).trans (Eq.trans ?_ (gridCellValue_map Z m _ _ _).symm))) <;>
    congr 1 <;> funext j <;> fin_cases j <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ' in
/-- The strict ends of cells at a unit can be prescribed. -/
theorem isImageExtensible_unitTail : IsImageExtensible (unitTail Z m) :=
  (isImageExtensible_snd (isInjectivelyFibrant_stepCells m hZ' ⦋1⦌)
    (Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
      (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌))).comp_snd
    (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌)

include hZ' in
/-- The strict vertices of two steps at a unit can be prescribed. -/
theorem isImageExtensible_unitTails : IsImageExtensible (unitTails Z m) :=
  have h₀ := isInjectivelyFibrant_stepCells m hZ' ⦋0⦌
  (isImageExtensible_snd (isInjectivelyFibrant_stepCells m hZ' ⦋2⦌)
    (Canon.isInjectivelyFibrant_tensor h₀ (Canon.isInjectivelyFibrant_tensor h₀ h₀))).comp_snd
    (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌)

include hZ' in
/-- Resolved steps can have any image. -/
theorem isImageExtensible_resolvedImage : IsImageExtensible (resolvedImage (stepEnds Z m)) :=
  isImageExtensible_snd (isInjectivelyFibrant_stepCells m hZ' ⦋1⦌)
    (Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
      (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌))

include hZ' in
/-- The cells at a unit are fibrant. -/
theorem isInjectivelyFibrant_unitResolved : Canon.IsInjectivelyFibrant (unitResolved Z m) :=
  have h₀ := isInjectivelyFibrant_stepCells m hZ' ⦋0⦌
  isInjectivelyFibrant_hoPullbackFunctor (isInjectivelyFibrant_stepCells m hZ' ⦋1⦌)
    (Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌) h₀)
    (Canon.isInjectivelyFibrant_tensor h₀ h₀)

include hZ' in
/-- Two steps at a unit are fibrant. -/
theorem isInjectivelyFibrant_unitTriangles : Canon.IsInjectivelyFibrant (unitTriangles Z m) :=
  have h₀ := isInjectivelyFibrant_stepCells m hZ' ⦋0⦌
  have h₀₀ := Canon.isInjectivelyFibrant_tensor h₀ h₀
  isInjectivelyFibrant_hoPullbackFunctor (isInjectivelyFibrant_stepCells m hZ' ⦋2⦌)
    (Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌) h₀₀)
    (Canon.isInjectivelyFibrant_tensor h₀ h₀₀)

include hZ' in
/-- The resolved steps are fibrant. -/
theorem isInjectivelyFibrant_resolvedEnds :
    Canon.IsInjectivelyFibrant (resolved (stepEnds Z m)) :=
  have h₀ := isInjectivelyFibrant_stepCells m hZ' ⦋0⦌
  have h₀₀ := Canon.isInjectivelyFibrant_tensor h₀ h₀
  isInjectivelyFibrant_hoPullbackFunctor (isInjectivelyFibrant_stepCells m hZ' ⦋1⦌) h₀₀ h₀₀

section Existence

variable (m)

include hZ' in
/-- Values of the rows exist. -/
theorem exists_rowTail :
    ∃ ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌,
      toRowsValue Z m ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z m :=
  isInjectivelyFibrant_stepCells m hZ' ⦋0⦌ _ (mono_toRowsValue m _ _)
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toRowsValue m _ _ q)) _

variable {m} {ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌}
  (hρ : toRowsValue Z m ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z m)

include hZ' hρ in
/-- Paths between the ends of vertical edges in the rows, constant on the rows. -/
theorem exists_rowPath :
    ∃ Q : rowsValue Z m ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z m ⦋0⦌),
      (∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z m e ≫ ρ) ∧
      toRowsValue Z m ⦋0⦌ ⦋1⦌ ≫ Q =
        rowsVertex Z m (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
          constPaths _ := by
  have := mono_toRowsValue (Z := Z) m ⦋0⦌ ⦋1⦌
  obtain ⟨Q, hQ, he⟩ := exists_paths_extension (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
    (toRowsValue Z m ⦋0⦌ ⦋1⦌)
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toRowsValue m _ _ q))
    (rowsVertex Z m (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
      constPaths _) (fun e ↦ verEndRows Z m e ≫ ρ) fun e ↦ by
        rw [toRowsValue_verEnd hρ, Category.assoc, constPaths_eval, Category.comp_id]
  exact ⟨Q, he, hQ⟩

include hZ' hρ in
/-- The rows read as resolved steps. -/
theorem exists_rowStep :
    ∃ σ : rowsValue Z m ⦋1⦌ ⦋0⦌ ⟶ resolved (stepEnds Z m),
      toRowsValue Z m ⦋1⦌ ⦋0⦌ ≫ σ = edgeRowValue Z m ≫ resolve (stepEnds Z m) ∧
      σ ≫ resolvedImage _ = lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ) := by
  refine isImageExtensible_resolvedImage hZ' _ (mono_toRowsValue m ⦋1⦌ ⦋0⦌)
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toRowsValue m _ _ q)) _ _ ?_
  rw [CartesianMonoidalCategory.comp_lift, toRowsValue_horEnd hρ, toRowsValue_horEnd hρ,
    Category.assoc, resolve_image, edgeRowValue_ends]

include hZ hZ' hρ in
/-- **The points at a unit** extend to the resolved levels. -/
theorem exists_pointExtension :
    ∃ φ : resolvedValue Z (levelEval m ⦋0⦌ ⦋0⦌) ⟶ unitResolved Z m,
      toResolvedValue Z m ⦋0⦌ ⦋0⦌ ≫ φ = unitPointCell Z m ∧
      φ ≫ unitTail Z m = resolvedImage _ ≫ ρ := by
  refine isImageExtensible_unitTail hZ' _ (mono_toResolvedValue m ⦋0⦌ ⦋0⦌)
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_toResolvedValue m hZ hZ' _ _ q)) _ _ ?_
  rw [← Category.assoc, toResolvedValue_image, Category.assoc, hρ, unitPointCell_tail]

include hZ hZ' hρ in
/-- **The edges at a unit** extend to the resolved levels. -/
theorem exists_edgeExtension :
    ∃ Ψ : resolvedValue Z (levelEval m ⦋1⦌ ⦋0⦌) ⟶ unitTriangles Z m,
      toResolvedValue Z m ⦋1⦌ ⦋0⦌ ≫ Ψ = unitEdgeCell Z m ∧
      Ψ ≫ unitTails Z m =
        resolvedImage _ ≫ lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ) := by
  refine isImageExtensible_unitTails hZ' _ (mono_toResolvedValue m ⦋1⦌ ⦋0⦌)
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_toResolvedValue m hZ hZ' _ _ q)) _ _ ?_
  rw [← Category.assoc, toResolvedValue_image, Category.assoc, CartesianMonoidalCategory.comp_lift,
    toRowsValue_horEnd hρ, toRowsValue_horEnd hρ, unitEdgeCell_tails]

include hZ hZ' hρ in
/-- **The squares at a unit** extend to the resolved levels, with strict end that of the start. -/
theorem exists_squareExtension :
    ∃ v : chainsTimes (resolvedValue Z (levelEval m ⦋0⦌ ⦋1⦌)) ⟶ unitResolved Z m,
      chainsInto ◁ toResolvedValue Z m ⦋0⦌ ⦋1⦌ ≫ v = unitSquareCell Z m ∧
      v ≫ unitTail Z m = snd _ _ ≫ resolvedImage _ ≫ verEndRows Z m 0 ≫ ρ := by
  have : Mono (toResolvedValue Z m ⦋0⦌ ⦋1⦌) := mono_toResolvedValue m ⦋0⦌ ⦋1⦌
  refine isImageExtensible_unitTail hZ' (chainsInto ◁ toResolvedValue Z m ⦋0⦌ ⦋1⦌)
    (⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
      (by simpa using w =≫ fst _ _)
      ((cancel_mono (toResolvedValue Z m ⦋0⦌ ⦋1⦌)).1 (by simpa using w =≫ snd _ _))⟩)
    (fun q ↦ (show Canon.IsWeakEquivalence ((toResolvedValue Z m ⦋0⦌ ⦋1⦌).app q) from
      (Bridge.isWeakEquivalence_iff _).2
        (isWeakEquivalence_toResolvedValue m hZ hZ' _ _ q)).whiskerLeft _) _ _ ?_
  rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
    ← Category.assoc (toResolvedValue Z m ⦋0⦌ ⦋1⦌), toResolvedValue_image, Category.assoc,
    toRowsValue_verEnd hρ, unitSquareCell_tail, sideTail, ← Category.assoc (sideEnd Z m 0),
    gridDecalageMove_placeProj, Category.assoc, sideRows_tail]

end Existence

section Faces

variable {ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌}
  {φ : resolvedValue Z (levelEval m ⦋0⦌ ⦋0⦌) ⟶ unitResolved Z m}
  (hφ : toResolvedValue Z m ⦋0⦌ ⦋0⦌ ≫ φ = unitPointCell Z m)
  (hφ' : φ ≫ unitTail Z m = resolvedImage _ ≫ ρ)
  {Ψ : resolvedValue Z (levelEval m ⦋1⦌ ⦋0⦌) ⟶ unitTriangles Z m}
  (hΨ : toResolvedValue Z m ⦋1⦌ ⦋0⦌ ≫ Ψ = unitEdgeCell Z m)
  (hΨ' : Ψ ≫ unitTails Z m =
    resolvedImage _ ≫ lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ))
  {v : chainsTimes (resolvedValue Z (levelEval m ⦋0⦌ ⦋1⦌)) ⟶ unitResolved Z m}
  (hv : chainsInto ◁ toResolvedValue Z m ⦋0⦌ ⦋1⦌ ≫ v = unitSquareCell Z m)
  (hv' : v ≫ unitTail Z m = snd _ _ ≫ resolvedImage _ ≫ verEndRows Z m 0 ≫ ρ)
  {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z m ⦋0⦌}
  (hK : Canon.IsInjectivelyFibrant K)

/-- The rows of a moved resolved cell. -/
theorem resolvedValueMap_image_comp {E E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}
    (τ : E ⟶ E') {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (y : gridValue Z rowsConstant E' ⟶ Y) :
    resolvedValueMap Z τ ≫ resolvedImage _ ≫ y =
      resolvedImage _ ≫ gridValueMap Z rowsConstant τ ≫ y := by
  rw [← Category.assoc, resolvedMap_image, Category.assoc]

omit hZ hZ' in
/-- The strict part of a square at a constant chain. -/
theorem atChain_squareExtension {A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {i : A ⟶ resolvedValue Z (levelEval m ⦋0⦌ ⦋1⦌)} (e : Fin 2)
    {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (w : chainsTimes (resolvedValue Z (levelEval m ⦋0⦌ ⦋1⦌)) ⟶ Y) :
    i ≫ atChain e _ ≫ w = atChain e A ≫ chainsInto ◁ i ≫ w := by
  rw [← Category.assoc, ← atChain_naturality, Category.assoc]

include hv' in
/-- The strict end of a square at a constant chain. -/
theorem atChain_squareExtension_tail (e : Fin 2) :
    (atChain e _ ≫ v) ≫ unitTail Z m = resolvedImage _ ≫ verEndRows Z m 0 ≫ ρ := by
  rw [Category.assoc, hv', atChain, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

include hZ hZ' hφ hφ' hΨ hΨ' hK in
/-- **The ends of an edge are points.** -/
theorem sameOver_edgeExtension_face (e : Fin 2) :
    SameOver (unitTail Z m) k (resolvedImage _ ≫ horEndRows Z m e ≫ ρ)
      (Ψ ≫ unitFace Z m e) (resolvedValueMap Z (horEndEval m e) ≫ φ) := by
  have h₁ : (Ψ ≫ unitFace Z m e) ≫ unitTail Z m = resolvedImage _ ≫ horEndRows Z m e ≫ ρ := by
    rw [Category.assoc, unitFace_tail, ← Category.assoc, hΨ', Category.assoc]
    fin_cases e <;> simp [edgeTail]
  have h₂ : (resolvedValueMap Z (horEndEval m e) ≫ φ) ≫ unitTail Z m =
      resolvedImage _ ≫ horEndRows Z m e ≫ ρ := by
    rw [Category.assoc, hφ', resolvedValueMap_image_comp]
  refine SameOver.of_precomp (isInjectivelyFibrant_unitResolved hZ')
    (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌) hK
    (fun q ↦ (isTarget_gridDecalage hZ hZ' q).kan ((m : SegalGamma), op (pairIndex ⦋1⦌ ⦋0⦌)))
    (kanComplex_resolvedValue hZ hZ' (kanComplex_levelEval _ _)) (toResolvedValue Z m ⦋1⦌ ⦋0⦌)
    (isWeakEquivalence_toResolvedValue m hZ hZ' _ _) h₁ h₂
    (SameOver.of_eq ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁)) ?_)
  rw [← Category.assoc, hΨ, unitEdgeCell_face, ← Category.assoc, toResolvedValue_move,
    Category.assoc, hφ]

include hZ hZ' hφ hφ' hv hv' hK in
/-- **At the first chain a square is the first point of its edge.** -/
theorem sameOver_squareExtension_start :
    SameOver (unitTail Z m) k (resolvedImage _ ≫ verEndRows Z m 0 ≫ ρ)
      (atChain 0 _ ≫ v) (resolvedValueMap Z (verEndEval m 0) ≫ φ) := by
  have h₁ := atChain_squareExtension_tail hv' 0
  have h₂ : (resolvedValueMap Z (verEndEval m 0) ≫ φ) ≫ unitTail Z m =
      resolvedImage _ ≫ verEndRows Z m 0 ≫ ρ := by
    rw [Category.assoc, hφ', resolvedValueMap_image_comp]
  refine SameOver.of_precomp (isInjectivelyFibrant_unitResolved hZ')
    (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌) hK
    (fun q ↦ (isTarget_gridDecalage hZ hZ' q).kan ((m : SegalGamma), op (sidePlace ⦋1⦌)))
    (kanComplex_resolvedValue hZ hZ' (kanComplex_levelEval _ _)) (toResolvedValue Z m ⦋0⦌ ⦋1⦌)
    (isWeakEquivalence_toResolvedValue m hZ hZ' _ _) h₁ h₂
    (SameOver.of_eq ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁)) ?_)
  rw [atChain_squareExtension, hv, atChain_unitSquareCell, ← Category.assoc,
    toResolvedValue_move, Category.assoc, hφ]

variable {τ : resolved (unitTail Z m) ⟶ unitResolved Z m}
  (hτ : resolve (unitTail Z m) ≫ τ = 𝟙 _) (hτ' : τ ≫ unitTail Z m = resolvedImage _)
  {Q : rowsValue Z m ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z m ⦋0⦌)}
  (hQ : ∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z m e ≫ ρ)
  (hQ' : toRowsValue Z m ⦋0⦌ ⦋1⦌ ≫ Q =
    rowsVertex Z m (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
      constPaths _)

include hv' hQ in
/-- The paths of the rows start at the strict end of the last chain. -/
theorem rowPath_start_squareExtension :
    (resolvedImage _ ≫ Q) ≫ Canon.pathDiagram.eval _ 0 = (atChain 1 _ ≫ v) ≫ unitTail Z m := by
  rw [atChain_squareExtension_tail hv' 1, Category.assoc, hQ]

include hZ hZ' hφ hφ' hv hv' hK hτ hτ' hQ hQ' in
/-- **At the last chain a square, moved along the rows, is the last point of its edge.** -/
theorem sameOver_squareExtension_finish :
    SameOver (unitTail Z m) k (resolvedImage _ ≫ verEndRows Z m 1 ≫ ρ)
      (movedImage τ (atChain 1 _ ≫ v) (resolvedImage _ ≫ Q)
        (rowPath_start_squareExtension hv' hQ))
      (resolvedValueMap Z (verEndEval m 1) ≫ φ) := by
  have h₁ : movedImage τ (atChain 1 _ ≫ v) (resolvedImage _ ≫ Q)
      (rowPath_start_squareExtension hv' hQ) ≫ unitTail Z m =
      resolvedImage _ ≫ verEndRows Z m 1 ≫ ρ := by
    rw [movedImage_image τ hτ', Category.assoc, hQ]
  have h₂ : (resolvedValueMap Z (verEndEval m 1) ≫ φ) ≫ unitTail Z m =
      resolvedImage _ ≫ verEndRows Z m 1 ≫ ρ := by
    rw [Category.assoc, hφ', resolvedValueMap_image_comp]
  refine SameOver.of_precomp (isInjectivelyFibrant_unitResolved hZ')
    (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌) hK
    (fun q ↦ (isTarget_gridDecalage hZ hZ' q).kan ((m : SegalGamma), op (sidePlace ⦋1⦌)))
    (kanComplex_resolvedValue hZ hZ' (kanComplex_levelEval _ _)) (toResolvedValue Z m ⦋0⦌ ⦋1⦌)
    (isWeakEquivalence_toResolvedValue m hZ hZ' _ _) h₁ h₂
    (SameOver.of_eq ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁)) ?_)
  have ha : toResolvedValue Z m ⦋0⦌ ⦋1⦌ ≫ atChain 1 _ ≫ v =
      sideEnd Z m 1 ≫ unitPointCell Z m := by
    rw [atChain_squareExtension, hv, atChain_unitSquareCell]
  rw [comp_movedImage, movedImage_constPaths τ hτ _ _ _ ?_, ha, ← Category.assoc,
    toResolvedValue_move, Category.assoc, hφ]
  rw [ha, Category.assoc (sideEnd Z m 1), unitPointCell_tail, sideEnd_tail, sideTail,
    ← Category.assoc (sideEnd Z m 0), gridDecalageMove_placeProj, Category.assoc _ _ (pointTail Z m),
    sideRows_tail, ← Category.assoc, toResolvedValue_image, Category.assoc, hQ', Category.assoc]

include hZ hZ' hΨ hΨ' in
/-- **The last face of an edge is its row.** -/
theorem sameOver_edgeExtension_last {K₂ : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {k₂ : K₂ ⟶ stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌} (hK₂ : Canon.IsInjectivelyFibrant K₂)
    {σ : rowsValue Z m ⦋1⦌ ⦋0⦌ ⟶ resolved (stepEnds Z m)}
    (hσ : toRowsValue Z m ⦋1⦌ ⦋0⦌ ≫ σ = edgeRowValue Z m ≫ resolve (stepEnds Z m))
    (hσ' : σ ≫ resolvedImage _ = lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ)) :
    SameOver (resolvedImage (stepEnds Z m)) k₂
      (resolvedImage _ ≫ lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ))
      (Ψ ≫ unitLastFace Z m) (resolvedImage _ ≫ σ) := by
  have h₀ := isInjectivelyFibrant_stepCells m hZ' ⦋0⦌
  have h₀₀ := Canon.isInjectivelyFibrant_tensor h₀ h₀
  have h₁ : (Ψ ≫ unitLastFace Z m) ≫ resolvedImage _ =
      resolvedImage _ ≫ lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ) := by
    rw [Category.assoc, unitLastFace_image, hΨ']
  have h₂ : (resolvedImage (projValue Z (levelEval m ⦋1⦌ ⦋0⦌)) ≫ σ) ≫ resolvedImage _ =
      resolvedImage _ ≫ lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ) := by
    rw [Category.assoc, hσ']
  refine SameOver.of_precomp (isInjectivelyFibrant_resolvedEnds hZ') h₀₀ hK₂
    (fun q ↦ (isTarget_gridDecalage hZ hZ' q).kan ((m : SegalGamma), op (pairIndex ⦋1⦌ ⦋0⦌)))
    (kanComplex_resolvedValue hZ hZ' (kanComplex_levelEval _ _)) (toResolvedValue Z m ⦋1⦌ ⦋0⦌)
    (isWeakEquivalence_toResolvedValue m hZ hZ' _ _) h₁ h₂ ?_
  have ea : toResolvedValue Z m ⦋1⦌ ⦋0⦌ ≫ Ψ ≫ unitLastFace Z m =
      edgePath Z m ≫ resolvePath (stepEnds Z m) := by
    rw [← Category.assoc, hΨ, unitEdgeCell_last]
  have eb : toResolvedValue Z m ⦋1⦌ ⦋0⦌ ≫ resolvedImage _ ≫ σ =
      edgePath Z m ≫ Canon.pathDiagram.eval _ 1 ≫ resolve (stepEnds Z m) := by
    rw [← Category.assoc, toResolvedValue_image, Category.assoc, hσ, ← Category.assoc (edgePath Z m),
      edgePath_end]
    exact (Category.assoc _ _ _).symm
  rw [ea, eb]
  let d := Canon.pathDiagram.eval (stepCells Z m ⦋1⦌) 1 ≫ stepEnds Z m
  have p₁ : resolvePath (stepEnds Z m) ≫ resolvedImage _ = d := hoPullbackMk_snd ..
  have p₂ : (Canon.pathDiagram.eval _ 1 ≫ resolve (stepEnds Z m)) ≫ resolvedImage _ = d := by
    rw [Category.assoc, resolve_image]
  refine SameOver.precomp (edgePath Z m) ?_ (ι := d) ⟨p₁, p₂,
    sameClass_pathLift (stepEnds Z m) (isInjectivelyFibrant_stepCells m hZ' ⦋1⦌) h₀₀ rfl k₂ hK₂
      ((Category.comp_id _).trans p₁.symm) ((Category.comp_id _).trans p₂.symm)⟩
  exact ((congrArg (edgePath Z m ≫ ·) p₁.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ resolvedImage _) ea.symm).trans (Category.assoc _ _ _)))).trans
      (congrArg (toResolvedValue Z m ⦋1⦌ ⦋0⦌ ≫ ·) h₁)

end Faces

end FusionFieldTheory.CosliceTwo
