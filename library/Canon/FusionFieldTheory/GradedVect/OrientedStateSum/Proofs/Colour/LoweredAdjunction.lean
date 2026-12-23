/-
Adjoint vertical edges over pushed squares.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredAdjointCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredVertical
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactSquarePins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CubeEnds
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredLifts

/-!
# Adjoint vertical edges over pushed squares

An edge of the undercategory with degenerate horizontal side, over a box on a square of the model
pushed to the target, has at the point of the grid the line of an exact square between the unit
and the object at the last column. When two such squares have composable ends and classes of
adjoint arrows, the two edges are adjoint in the total spaces.

## Main results

* `FusionFieldTheory.Colour.homPins_pushedShifted`: **the pinned square of a pushed square.**
* `FusionFieldTheory.Colour.nonempty_adjunction_of_pushed`: **adjoint vertical edges.**
-/

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex pinned mapSpace decalage pairIndex pairHom
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model Index)
open scoped Bicategory
open FusionFieldTheory.Codiagonal (readCell pairIndex shiftLevels rowLevels pointIndex shiftTail pairHom)
open FusionFieldTheory.CosliceTwo (firstTwo levelSpace shiftedSquare squareCells entryCells placeMap)
open FusionFieldTheory.Extension (degenerateColumn)
open SimplexCategory (σ δ const)

noncomputable section
namespace FusionFieldTheory.Colour

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {Z : Canon.GammaSpace.{0} 3}
  (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (firstTwo.obj Z))

/-- A square of the model, pushed, as a shifted cell of the vertical line. -/
abbrev pushedShifted (z : ((labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ) _⦋1⦌) _⦋1⦌) _⦋0⦌) :
    (((firstTwo.obj Z).obj ((1 : ℕ) : SegalGamma)).obj
      (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)))) _⦋0⦌ :=
  ((Functor.uncurry.obj (firstTwo.obj Z)).map (CobordismLow.Local.vertexIndex 1
    (Codiagonal.toCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)))).app (op ⦋0⦌)
      ((ρ.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)

/-- Reading a pushed square is the constant at its shifted cell. -/
theorem readCell_const_pushed (z : ((labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ) _⦋1⦌) _⦋1⦌) _⦋0⦌) :
    readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
        (SSet.const ((ρ.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) : Δ[0] ⟶ _) =
      SSet.const (pushedShifted ρ z) :=
  SSet.const_comp _ _

/-- The square of the shifted cell of a pushed square is its image in the target. -/
theorem squarePlace_pushedShifted (z : ((labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ) _⦋1⦌) _⦋1⦌) _⦋0⦌) :
    ((levelSpace Z 1).map squarePlace.op).app (op ⦋0⦌) (shiftedSquare Z 1 (pushedShifted ρ z)) =
      imageAt (modelTargetCells ρ) z := by
  let Y := levelSpace Z 1
  let p : Fin 2 → SimplexCategory := shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)
  let v : p ⟶ cellIndex 1 1 := Codiagonal.toCell (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
  let w : (ρ.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z = _ := rfl
  refine (map_app_map_app (n := 1) (Y := Y) _ _ _).trans ?_
  rw [pushedShifted, Local.uncurry_map_vertexIndex]
  refine (map_app_map_app (n := 1) (Y := Y) _ ((appendZeroFunctor 2 1).map v) _).trans ?_
  refine Eq.trans (congrArg (fun t ↦ (Y.map (Quiver.Hom.op t)).app (op ⦋0⦌)
    ((ρ.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)) ?_) rfl
  refine funext fun i ↦ ?_
  fin_cases i
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- **The pinned square of a shifted cell** is the pushed pinned square, when its columns stand
still at constant pins. -/
theorem homPins_pushedShifted {e : (levelSpace Z 0).Obj} {y : (levelSpace Z 1).Obj}
    (k : ((pinned (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    {w : Fin 2 → levelPoint (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) 0}
    (hk : ∀ v, columnAt v k = degenerateColumn 1 (pinPoint (w v)))
    (hs : mapPoint (CosliceTwo.endsLeg Z 1) (shiftedSquare Z 1 (pushedShifted ρ (imageAt (pinnedι _) k))) =
      ((CosliceTwo.degenerate Z 1 (CosliceTwo.linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) (CosliceTwo.unitObjectAt Z 1 e),
        CosliceTwo.degenerate Z 1 (CosliceTwo.linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) y) : _ × _)) :
    homPins (CosliceTwo.unitObjectAt Z 1 e) y (CosliceTwo.exactSquare Z 1 e y _ hs) =
      imageAt (pinnedMap (modelTargetCells ρ)) k := by
  refine homPins_exactSquare _ hs ?_ fun v ↦ ⟨mapPoint (modelTargetCells ρ) (w v), ?_⟩
  · exact (congrArg (fun t ↦ imageAt t k) (pinnedMap_comp_pinnedι (modelTargetCells ρ))).trans
      (squarePlace_pushedShifted ρ _).symm
  · rw [columnAt_imageAt, hk v]
    exact (rowAt_imageAt _ _ _).symm.trans (congrArg (rowAt _)
      (mapPoint_pinnedMap_pinPoint (modelTargetCells ρ) (w v)))

/-- The object at the end of a pushed square whose last column stands still. -/
theorem pushedShifted_tail {z : ((labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {x : levelPoint (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) 0}
    (hz : columnAt 1 z = degenerateColumn 1 x) :
    (SSet.const (pushedShifted ρ z) : Δ[0] ⟶ _) ≫ ((firstTwo.obj Z).obj ((1 : ℕ) : SegalGamma)).map
        (shiftTail.app (pairIndex ⦋0⦌ ⦋1⦌)).op =
      readCell (q := rowLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
          (SSet.const ((ρ.app (Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) x)) ≫
        ((firstTwo.obj Z).obj ((1 : ℕ) : SegalGamma)).map
          (Codiagonal.rowCollapse.app (pairIndex ⦋0⦌ ⦋1⦌)).op := by
  rw [← readCell_const_pushed]
  refine (Codiagonal.readCell_comp (δ (0 : Fin 2)) (𝟙 ⦋1⦌) (q' := pairIndex ⦋0⦌ ⦋1⦌)
    (f' := 𝟙 ⦋0⦌) (g' := 𝟙 ⦋1⦌) _ ?_ ?_ _).trans ((congrArg (readCell _ _)
      (LiftFamily.pushCell_map ρ (z' := degenerateColumn 1 x) _ _ ?_)).trans
        ((Codiagonal.readCell_comp (𝟙 ⦋0⦌) (const ⦋1⦌ ⦋0⦌ 0) (q' := pairIndex ⦋0⦌ ⦋1⦌)
          (f' := 𝟙 ⦋0⦌) (g' := 𝟙 ⦋1⦌) _ ?_ ?_ _).trans (congrArg (readCell _ _)
            (LiftFamily.pushCell_map ρ _ _ ?_))).symm)
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
  · refine (Extension.rowAt_id _).trans (Eq.trans ?_ hz)
    exact congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ ↦ faceAt t z)
      (show (δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) = const ⦋0⦌ ⦋1⦌ 1 by decide)
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact congrArg (rowAt _) (Extension.faceAt_id x)

omit ρ in
/-- The faces of exact squares depend on the faces of their squares alone. -/
theorem levelMap_exactSquare_congr {m : ℕ} {e : (levelSpace Z 0).Obj} {y : (levelSpace Z m).Obj}
    {s s' : levelPoint (entryCells Z m ⦋1⦌) 1} {hs hs'} {θ θ' : ⦋0⦌ ⟶ ⦋1⦌}
    (h : levelMap θ s = levelMap θ' s') :
    levelMap θ (CosliceTwo.exactSquare Z m e y s hs) =
      levelMap θ' (CosliceTwo.exactSquare Z m e y s' hs') := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans
    (Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ _))
  dsimp only [CosliceTwo.unitArrows, NUpleSimplicialSpace.homSpace, hoPullbackFunctor]
  erw [hoPullback.lift_map, hoPullback.lift_map]
  refine hoPullback.lift_congr _ ?_ ?_
  · exact (SSet.const_comp _ _).trans ((congrArg SSet.const h).trans (SSet.const_comp _ _).symm)
  · rfl
  all_goals exact (NatTrans.naturality _ _).symm

/-- The faces of the shifted cell of a pushed square depend on its rows alone. -/
theorem levelMap_pushedShifted_congr
    {z z' : ((labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {θ θ' : ⦋0⦌ ⟶ ⦋1⦌} (h : rowAt θ z = rowAt θ' z') :
    levelMap θ (shiftedSquare Z 1 (pushedShifted ρ z)) =
      levelMap θ' (shiftedSquare Z 1 (pushedShifted ρ z')) := by
  let Y := levelSpace Z 1
  let f : CosliceTwo.linePlace ⦋1⦌ ⦋0⦌ ⦋0⦌ ⟶ (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌) :=
    CosliceTwo.triple (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
  have e : ∀ (θ : ⦋0⦌ ⟶ ⦋1⦌) z, levelMap θ (shiftedSquare Z 1 (pushedShifted ρ z)) =
      (Y.map f.op).app (op ⦋0⦌) (imageAt (modelTargetCells ρ) (rowAt θ z)) := fun θ z ↦ by
    rw [← rowAt_imageAt, ← squarePlace_pushedShifted]
    refine Eq.trans ?_ ((map_app_map_app (n := 1) (Y := Y) f _ _).trans
      (map_app_map_app (n := 1) (Y := Y) _ squarePlace _)).symm
    refine congrArg (fun t ↦ (Y.map (Quiver.Hom.op t)).app (op ⦋0⦌)
      (shiftedSquare Z 1 (pushedShifted ρ z))) (funext fun i ↦ ?_)
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  rw [e, e, h]

variable {p₀ : (Δ[0] : SSet.{0}) ⟶ ((firstTwo.obj Z).obj ((0 : ℕ) : SegalGamma)).obj (op pointIndex)}

-- The levels unfold to total spaces through several functor categories.
set_option maxHeartbeats 400000 in
/-- **Pushed adjoint squares give adjoint vertical edges.** Two edges with degenerate horizontal
side over boxes on pushed squares whose columns stand still, with a common object at the end, are
adjoint in the total spaces as soon as the classes of the pinned squares are those of adjoint
arrows. -/
theorem nonempty_adjunction_of_pushed
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)
    (hX : IsCompleteNFoldSegal ((ofGammaSpace Z).obj oneLabel))
    {hr : ∀ a, IsSegalSpace ((((CosliceTwo.familyObj (CosliceTwo.levels Z)).obj
      ((1 : ℕ) : SegalGamma)).cells 1).obj a)}
    {hc : ∀ b, IsSegalSpace (((CosliceTwo.familyObj (CosliceTwo.levels Z)).obj
      ((1 : ℕ) : SegalGamma)).cells 1 ⋙ (evaluation _ _).obj b)}
    (k₀ k : ((pinned (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    {w₀ w : Fin 2 → levelPoint (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) 0}
    (hk₀ : ∀ v, columnAt v k₀ = degenerateColumn 1 (pinPoint (w₀ v)))
    (hk : ∀ v, columnAt v k = degenerateColumn 1 (pinPoint (w v))) (hw : w₀ 1 = w 1)
    (h₀ : edgeSource (pinned (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) _⦋1⦌) k =
      edgeTarget (pinned (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) _⦋1⦌) k₀)
    (h₁ : edgeTarget (pinned (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) _⦋1⦌) k =
      edgeSource (pinned (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) _⦋1⦌) k₀)
    {i j : HoPoint ((Dualizable.isMarked_cells (n := 1) hX).isPinned.segal 1)} {φ : i ⟶ j}
    {ψ : j ⟶ i}
    (hφ : HoPoint.arrow φ = HoArrow.ofEdge (imageAt (pinnedMap (modelTargetCells ρ)) k₀))
    (hψ : HoPoint.arrow ψ = HoArrow.ofEdge (imageAt (pinnedMap (modelTargetCells ρ)) k))
    (h : AreAdjointCells hX φ ψ)
    {e₀ e : (Δ[0] : SSet.{0}) ⟶
      (Codiagonal.total (Codiagonal.decalage (firstTwo.obj Z)) 1).obj (op ⦋1⦌)}
    {x₀ x : (Δ[0] : SSet.{0}) ⟶ ((firstTwo.obj Z).obj ((1 : ℕ) : SegalGamma)).obj
      (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)))}
    {y₀ y : (Δ[0] : SSet.{0}) ⟶ ((firstTwo.obj Z).obj ((1 : ℕ) : SegalGamma)).obj
      (op (rowLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)))}
    {p : (Δ[0] : SSet.{0}) ⟶ ((firstTwo.obj Z).obj ((0 : ℕ) : SegalGamma)).obj (op pointIndex)}
    (hp : p₀ = p) {ht₀ hh₀ ht hh} {v₀ v : (Δ[0] : SSet.{0}) ⟶
      ((Codiagonal.decalage (firstTwo.obj Z)).obj ((1 : ℕ) : SegalGamma)).obj
        (op (pairIndex ⦋0⦌ ⦋1⦌))}
    (hx₀ : x₀ = readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
      (SSet.const ((ρ.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) (imageAt (pinnedι _) k₀))))
    (hx : x = readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
      (SSet.const ((ρ.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) (imageAt (pinnedι _) k))))
    (hv₀ : v₀ = Codiagonal.decalageCell x₀ y₀ p₀ ht₀ hh₀)
    (hv : v = Codiagonal.decalageCell x y p ht hh)
    (hhor₀ : e₀ ≫ Codiagonal.horEdge (Codiagonal.decalage (firstTwo.obj Z)) 1 =
      (v₀ ≫ ((Codiagonal.decalage (firstTwo.obj Z)).obj ((1 : ℕ) : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) ≫
          (Codiagonal.toLevels (Codiagonal.decalage (firstTwo.obj Z)) 1).app _)
    (hver₀ : e₀ ≫ Codiagonal.verEdge (Codiagonal.decalage (firstTwo.obj Z)) 1 =
      v₀ ≫ (Codiagonal.toLevels (Codiagonal.decalage (firstTwo.obj Z)) 1).app _)
    (hhor : e ≫ Codiagonal.horEdge (Codiagonal.decalage (firstTwo.obj Z)) 1 =
      (v ≫ ((Codiagonal.decalage (firstTwo.obj Z)).obj ((1 : ℕ) : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) ≫
          (Codiagonal.toLevels (Codiagonal.decalage (firstTwo.obj Z)) 1).app _)
    (hver : e ≫ Codiagonal.verEdge (Codiagonal.decalage (firstTwo.obj Z)) 1 =
      v ≫ (Codiagonal.toLevels (Codiagonal.decalage (firstTwo.obj Z)) 1).app _) :
    ∀ (a₀ a : levelPoint (CosliceTwo.lineCells (CosliceTwo.levels Z) ((1 : ℕ) : SegalGamma) 1) 1)
      (j₀ : startOf a = endOf a₀) (j₁ : endOf a = startOf a₀),
      a₀ = linePointAt (T := CosliceTwo.levels Z) (r := 1) (n := 1)
        (by with_reducible exact e₀ ≫ CosliceTwo.linePoint Z 1 ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) →
      a = linePointAt (T := CosliceTwo.levels Z) (r := 1) (n := 1)
        (by with_reducible exact e ≫ CosliceTwo.linePoint Z 1 ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) →
      let F := pinnedMarkMap (CosliceTwo.strictTotal (CosliceTwo.levels Z) 1)
        (CosliceTwo.isSegalSpace_levelsLine_column hZ hZ' 1)
        (CosliceTwo.isSegalSpace_levelsLine_row hZ hZ' 1) hr hc
      Nonempty (F.pseudofunctor.map (valueArr (CosliceTwo.isSegalSpace_levelsLine_column hZ hZ' 1)
          (CosliceTwo.isSegalSpace_levelsLine_row hZ hZ' 1) a₀ rfl rfl) ⊣
        F.pseudofunctor.map (valueArr (CosliceTwo.isSegalSpace_levelsLine_column hZ hZ' 1)
          (CosliceTwo.isSegalSpace_levelsLine_row hZ hZ' 1) a j₀ j₁)) := by
  subst hp
  intro a₀ a j₀ j₁ ha₀ ha
  let z₀ := imageAt (pinnedι _) k₀
  let z := imageAt (pinnedι _) k
  let B := firstTwo.obj Z
  let Y₀ := SSet.yonedaEquiv (readCell (q := rowLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (SSet.const ((ρ.app (Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) (w 1)) : Δ[0] ⟶ _))
  let P₀ := SSet.yonedaEquiv p₀
  have hcol : ∀ {k : ((pinned (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
      {x : levelPoint (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) 0},
      columnAt 1 k = degenerateColumn 1 (pinPoint x) →
      columnAt 1 (imageAt (pinnedι _) k) = degenerateColumn 1 x := fun {k x} e ↦ by
    rw [columnAt_imageAt, e]
    exact (rowAt_imageAt _ _ _).symm.trans (congrArg (rowAt _) (mapPoint_pinnedι_pinPoint x))
  have hP : p₀ = SSet.const P₀ := eq_const_yonedaEquiv p₀
  have hY : ∀ {k : ((pinned (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌},
      columnAt 1 k = degenerateColumn 1 (pinPoint (w 1)) →
      (SSet.const (pushedShifted ρ (imageAt (pinnedι _) k)) : Δ[0] ⟶ _) ≫
          (B.obj ((1 : ℕ) : SegalGamma)).map (shiftTail.app (pairIndex ⦋0⦌ ⦋1⦌)).op =
        SSet.const Y₀ ≫ (B.obj ((1 : ℕ) : SegalGamma)).map
          (Codiagonal.rowCollapse.app (pairIndex ⦋0⦌ ⦋1⦌)).op := fun e ↦
    (pushedShifted_tail ρ (hcol e)).trans (congrArg (· ≫ _) (eq_const_yonedaEquiv _))
  have hc₀ : columnAt 1 k₀ = degenerateColumn 1 (pinPoint (w 1)) := hw ▸ hk₀ 1
  have hxc₀ := hx₀.trans (readCell_const_pushed ρ z₀)
  have hxc := hx.trans (readCell_const_pushed ρ z)
  obtain ⟨hs₀, hu₀⟩ := CosliceTwo.pointUnder_linePointAt_eq_homLines (e := e₀) (x := pushedShifted ρ z₀)
    (y := Y₀) (p := P₀) (hY hc₀) ((congrArg (· ≫ _) hxc₀.symm).trans (hh₀.trans
      (congrArg (· ≫ _) hP))) (hv₀.trans (Codiagonal.decalageCell_shift_congr hxc₀ hP)) hhor₀ hver₀
  obtain ⟨hs, hu⟩ := CosliceTwo.pointUnder_linePointAt_eq_homLines (e := e) (x := pushedShifted ρ z)
    (y := Y₀) (p := P₀) (hY (hk 1)) ((congrArg (· ≫ _) hxc.symm).trans (hh.trans
      (congrArg (· ≫ _) hP))) (hv.trans (Codiagonal.decalageCell_shift_congr hxc hP)) hhor hver
  have hrow : ∀ {θ θ' : ⦋0⦌ ⟶ ⦋1⦌}, rowAt θ k = rowAt θ' k₀ → rowAt θ z = rowAt θ' z₀ := fun e ↦
    (rowAt_imageAt _ _ _).trans ((congrArg (imageAt _) e).trans (rowAt_imageAt _ _ _).symm)
  have hδ₀ : δ (0 : Fin 2) = const ⦋0⦌ ⦋1⦌ 1 := by decide
  have hδ₁ : δ (1 : Fin 2) = const ⦋0⦌ ⦋1⦌ 0 := by decide
  have hS₀ := levelMap_exactSquare_congr (hs := hs) (hs' := hs₀)
    (levelMap_pushedShifted_congr ρ (hrow (θ := δ 1) (θ' := δ 0) (by rw [hδ₀, hδ₁]; exact h₀)))
  have hS₁ := levelMap_exactSquare_congr (hs := hs) (hs' := hs₀)
    (levelMap_pushedShifted_congr ρ (hrow (θ := δ 0) (θ' := δ 1) (by rw [hδ₀, hδ₁]; exact h₁)))
  have ha₀' := (congrArg (CosliceTwo.pointUnder 1) ha₀).trans hu₀
  have ha' := (congrArg (CosliceTwo.pointUnder 1) ha).trans hu
  have hH := HigherCat.isCompleteNFoldSegal_homSpace hX
    (CosliceTwo.unitObjectAt Z 1 (CosliceTwo.objectOf Z 0 pointIndex P₀))
    (CosliceTwo.objectOf Z 1 (rowLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) Y₀)
  have eφ := hφ.trans (congrArg HoArrow.ofEdge (homPins_pushedShifted ρ k₀ hk₀ hs₀).symm)
  have eψ := hψ.trans (congrArg HoArrow.ofEdge (homPins_pushedShifted ρ k hk hs).symm)
  have adj := nonempty_adjunction_valueArr_of_areAdjointCells
    (hr := fun a ↦ hH.1.1.isSegalSpace_cells_row (by omega) a)
    (hc := fun b ↦ hH.1.1.isSegalSpace_cells_column one_pos (by omega) b) hX hS₀ hS₁ eφ eψ h
  have q := CosliceTwo.exists_adjunction_strictTotal_of_unitArrows hZ hZ' (hr := hr) (hc := hc) hH hS₀
    hS₁ adj (e₀ := a₀) (e := a) j₀ j₁
  exact q ha₀' ha'

end FusionFieldTheory.Colour
