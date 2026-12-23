/-
The slab of the lifts with exact boxes.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedSquares
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CubeEnds
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CubePoints

/-!
# The slab of the lifts with exact boxes

The exact cube of the collapsed family, read at the indices of shifted cells, is a slab over the
pushed square closed by a triangle of squares at the unit with constant last column. The edges of
the undercategory at its two ends are exactly the values of the lifts with exact boxes at the curve
standing still and at the curve.

## Main results

* `FusionFieldTheory.LiftFamily.exists_cubeCells`: **the slab of the lifts.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat hiding cellIndex pinned decalage pairIndex pairHom
open HigherCat.Bridge
open HigherBord CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model Index)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels rowLevels joinIndex joinRight
  shiftTail shiftHead rowCollapse lifts proj pointIndex lineIndex pairIndex pairHom IsBelow join
  inLeft inRight CubeCells unitColumn readCell readCell_comp toCell)
open FusionFieldTheory.Extension
open FusionFieldTheory.BicatCoslice
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.LiftFamily

open FusionFieldTheory.CircleValue (curves joinCurves exactShift exactRow exactPoint exactLifts
  joinPoint shiftedCell cellMap unitVertices headCell)

variable {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)
  {K : SSet.{0}} (π : K ⟶ lifts (proj C) (rowsBase u)) (ρ : model C ⟶ Functor.uncurry.obj B)

/-- Shifted cells of curves move with the operators. -/
theorem exactShift_map {S : SSet.{0}}
    (W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ model C)
    {q q' : Fin 2 → SimplexCategory} (g : q' ⟶ q) (j : (joinCurves.obj (Index.mk 1 q)) _⦋0⦌) :
    exactShift ρ W (Index.mk 1 q) j ≫ (B.obj (1 : ℕ)).map (shiftLevels.map g).op =
      exactShift ρ W (Index.mk 1 q')
        ((joinCurves.map (Local.vertexIndex 1 g)).app (op ⦋0⦌) j) := by
  rw [← Local.uncurry_map_vertexIndex]
  refine (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·)
    ((W ≫ Functor.whiskerLeft (onLevels shiftLevels) ρ).naturality
      (Local.vertexIndex 1 g)).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (lift_whiskerRight _ _ _).trans (congrArg (lift · _) (SSet.const_comp _ _))

/-- A curve cut at the times of a join, moved to two entries, is the curve at the join. -/
theorem joinCurves_map_cutsAt {n : SimplexCategory} (a b : ℕ) (θ : join ⦋a⦌ ⦋b⦌ ⟶ n) (f : ⦋a⦌ ⟶ n) (g : ⦋b⦌ ⟶ n)
    (h : IsBelow f g) (hf : inRight ⦋a⦌ ⦋b⦌ ≫ θ = f) (hg : inLeft ⦋a⦌ ⦋b⦌ ≫ θ = g)
    (y : (curves.obj (lineIndex 1 n)) _⦋0⦌) :
    (joinCurves.map (Local.vertexIndex 1 (toCell (q := pairIndex ⦋a⦌ ⦋b⦌) (𝟙 ⦋a⦌) (𝟙 ⦋b⦌)))).app
      (op ⦋0⦌) (cutsAt θ y) =
      joinPoint 1 f g h y := by
  let t := Codiagonal.lineMap 1 θ
  let t' := joinIndex.map (Local.vertexIndex 1 (toCell (q := pairIndex ⦋a⦌ ⦋b⦌) (𝟙 ⦋a⦌) (𝟙 ⦋b⦌)))
  have e : t ≫ t' = Codiagonal.triangleJoin (x := lineIndex 1 n)
      (Local.vertexIndex 1 (Codiagonal.planeHom f g))
      ((Codiagonal.mem_triangle_iff _).2 fun _ _ ↦ h _ _) := by
    refine Codiagonal.hom_joinIndex_ext (Category.comp_id _) ?_ ?_
    · change inRight ⦋a⦌ ⦋b⦌ ≫ Codiagonal.joinMap (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) ≫ θ =
        inRight ⦋a⦌ ⦋b⦌ ≫ Codiagonal.joinDesc f g fun _ _ ↦ h _ _
      rw [Codiagonal.inRight_joinMap_assoc, Category.id_comp, hf]
      exact (Codiagonal.inRight_joinDesc f g h).symm
    · change inLeft ⦋a⦌ ⦋b⦌ ≫ Codiagonal.joinMap (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) ≫ θ =
        inLeft ⦋a⦌ ⦋b⦌ ≫ Codiagonal.joinDesc f g fun _ _ ↦ h _ _
      rw [Codiagonal.inLeft_joinMap_assoc, Category.id_comp, hg]
      exact (Codiagonal.inLeft_joinDesc f g h).symm
  show (curves.map t').app (op ⦋0⦌) ((curves.map t).app (op ⦋0⦌) y) =
    (curves.map (Codiagonal.triangleJoin (x := lineIndex 1 n)
      (Local.vertexIndex 1 (Codiagonal.planeHom f g))
      ((Codiagonal.mem_triangle_iff _).2 fun _ _ ↦ h _ _))).app (op ⦋0⦌) y
  exact (map_comp_app_apply curves t t' (op ⦋0⦌) y).symm.trans
    (congrArg (fun w ↦ (curves.map w).app (op ⦋0⦌) y) e)

/-- A box of the lifts at two entries is the shifted cell at the join. -/
theorem readCell_pushedBox {n : SimplexCategory} (a b : ℕ) (θ : join ⦋a⦌ ⦋b⦌ ⟶ n) (f : ⦋a⦌ ⟶ n) (g : ⦋b⦌ ⟶ n)
    (h : IsBelow f g) (hf : inRight ⦋a⦌ ⦋b⦌ ≫ θ = f) (hg : inLeft ⦋a⦌ ⦋b⦌ ≫ θ = g)
    (y : (curves.obj (lineIndex 1 n)) _⦋0⦌) :
    readCell (q := shiftLevels.obj (pairIndex ⦋a⦌ ⦋b⦌)) (𝟙 ⦋a + 1⦌) (𝟙 ⦋b⦌)
        (LF.pushedBox π ρ a b (cutsAt θ y)) =
      π ≫ exactShift ρ LF.joinCells (Index.mk 1 (pairIndex ⦋a⦌ ⦋b⦌)) (joinPoint 1 f g h y) := by
  let e : cellIndex (a + 1) b ⟶ shiftLevels.obj (cellIndex a b) := fun i ↦ match i with
    | 0 => (𝟙 ⦋a + 1⦌ : _)
    | 1 => (𝟙 ⦋b⦌ : _)
  let P := toCell (q := shiftLevels.obj (pairIndex ⦋a⦌ ⦋b⦌)) (𝟙 ⦋a + 1⦌) (𝟙 ⦋b⦌)
  have he : P ≫ e = shiftLevels.map (toCell (q := pairIndex ⦋a⦌ ⦋b⦌) (𝟙 ⦋a⦌) (𝟙 ⦋b⦌)) := by
    funext i
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by
      refine Fin.cases ?_ (fun k ↦ ?_) k <;> rfl))
  refine (congrArg (fun t ↦ _ ≫ t) (Local.uncurry_map_vertexIndex B 1 P)).trans
    ((Category.assoc _ _ _).trans (congrArg (π ≫ ·) ?_))
  refine (Category.assoc _ _ _).trans ((congrArg (fun t ↦ _ ≫ t ≫ _)
    (Local.uncurry_map_vertexIndex B 1 e)).trans ?_)
  refine (congrArg (_ ≫ ·) (((B.obj (1 : ℕ)).map_comp e.op P.op).symm.trans
    (congrArg (fun t ↦ (B.obj (1 : ℕ)).map t.op) he))).trans ((exactShift_map ρ _ _ _).trans ?_)
  exact congrArg (exactShift ρ LF.joinCells _) (joinCurves_map_cutsAt a b θ f g h hf hg y)

/-- The value of the lifts with exact boxes at a curve. -/
abbrev exactValue (y : (curves.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌) :=
  π ≫ exactLifts ρ LF.joinCells LF.joinCells_head LF.joinCells_tail ≫ hoFiber.ι _ _ ≫
    coherentNat.evalAt (lineIndex 1 ⦋1⦌) y

set_option maxHeartbeats 800000 in
-- The hypotheses are those of the exact cube, long types.
/-- **The slab of the lifts.** Under the hypotheses of the exact cube there is a slab over the
pushed square closed by a triangle of squares whose edges at the two ends are the values of the
lifts with exact boxes at the curve standing still and at the curve. -/
theorem exists_cubeCells (hC : IsSymmetricMonoidalComplete C)
    (hB : Canon.IsInjectivelyFibrant (Functor.uncurry.obj B))
    (hBc : IsSymmetricMonoidalComplete (Functor.curry.obj (Functor.uncurry.obj B)))
    {a : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {bottom long : a ⟶ a} {x₀ : levelPoint (pinned (diagramCells (model C))) 0}
    (hbottom : bottom.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x₀)
    (square : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hsquare : ∀ i : Fin 2, columnAt i square = degenerateColumn 1 x₀)
    (cell : bottom ⟶ long)
    (hcell : cellArrowOf (Local.isSymmetricMonoidalComplete_curry_model hC) cell =
      HoArrow.ofEdge square) :
    let hS := isSymmetricMonoidalComplete_modelPower (lifts (proj C) (rowsBase u)) hC
    let Φ := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hS
      (Functor.curry.map (constPower (model C) (lifts (proj C) (rowsBase u)))) oneLabel
    let T := targetMap hS (isSymmetricMonoidalComplete_modelPower K hC)
      (Functor.curry.map (Functor.whiskerLeft (model C) (pre π))) oneLabel
    ∀ (v : Φ.map long ⟶ 𝟙 (Φ.obj a))
      {q : levelPoint (pinned (diagramCells (model C))) 0}
      (_ : imageAt (pinnedι _) q = headValue
        ((unitVertices C p).app (Index.mk 1 (cellIndex 0 0)) ≫
          (model C).map (headCell 1 0 0)) 0)
      {e : LabelBicat hS oneLabel} (P : e ⟶ Φ.obj a)
      (κ : (curves.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌),
      IsRowValue LF.collapsed (targetPin (constPower (model C) _) (m := 1) q)
          ((CircleValue.collapse.app _).app (op ⦋0⦌) κ)
          (Bicategory.whiskerLeft P v ≫ (Bicategory.rightUnitor P).hom) →
      T.map₂ (Φ.map₂ (idleIso bottom hbottom).hom ≫ (Φ.mapId a).hom) =
          T.map₂ (Φ.map₂ cell ≫ v) →
      ∃ c : CubeCells B 1 K,
        c.point = exactPoint ρ p ∧
        c.column = readCell (q := pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
          (SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) x₀))) ∧
        c.cube ≫ (B.obj (1 : ℕ)).map (shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op =
          readCell (q := pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
            (SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) square))) ∧
        c.endEdge 0 = LF.exactValue π ρ (cutsAt (SimplexCategory.σ (0 : Fin 1))
          (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ)) ∧
        c.endEdge 1 = LF.exactValue π ρ κ := by
  intro hS Φ T v q hq e P κ hV hA
  obtain ⟨Θ, τ, h₂, h₁, r₀, r₁, t₂, t₀, t₁, c₀, c₁⟩ := LF.exists_squareFamilies π ρ hC hB hBc
    hbottom square hsquare cell hcell v hq P κ hV hA
  let κ₀ := cutsAt (SimplexCategory.σ (0 : Fin 1)) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ)
  let F := LF.pushedBox π ρ 0 0 κ₀
  let v₀ : K ⟶ (Functor.uncurry.obj B).obj (Index.mk 1 (cellIndex 0 0)) :=
    SSet.const ((ρ.app _).app (op ⦋0⦌) (headValue
      ((unitVertices C p).app (Index.mk 1 (cellIndex 0 0)) ≫ (model C).map (headCell 1 0 0)) 0))
  let w₀ : K ⟶ (Functor.uncurry.obj B).obj (Index.mk 1 (cellIndex 0 0)) :=
    SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) x₀))
  have hF : F ≫ (Functor.uncurry.obj B).map
      (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) = v₀ := by
    have cm : ∀ {a b a' b' a'' b'' : ℕ} {θ : ⦋a'⦌ ⟶ ⦋a⦌} {θ' : ⦋b'⦌ ⟶ ⦋b⦌} {ψ : ⦋a''⦌ ⟶ ⦋a'⦌}
        {ψ' : ⦋b''⦌ ⟶ ⦋b'⦌} {φ : ⦋a''⦌ ⟶ ⦋a⦌} {φ' : ⦋b''⦌ ⟶ ⦋b⦌}
        (x : K ⟶ (Functor.uncurry.obj B).obj (Index.mk 1 (cellIndex a b))),
        ψ ≫ θ = φ → ψ' ≫ θ' = φ' →
        (x ≫ (Functor.uncurry.obj B).map (cellMap 1 θ θ')) ≫
            (Functor.uncurry.obj B).map (cellMap 1 ψ ψ') =
          x ≫ (Functor.uncurry.obj B).map (cellMap 1 φ φ') := fun x e e' ↦ by
      subst e e'
      rw [Category.assoc, ← Functor.map_comp, Extension.cellMap_comp]
    let c₀₀ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
    refine (cm F (θ := 𝟙 ⦋1⦌) (θ' := SimplexCategory.σ (0 : Fin 1)) (ψ := c₀₀) (ψ' := c₀₀)
      (by decide) (by decide)).symm.trans ((congrArg (· ≫ _) h₂.symm).trans ?_)
    refine (cm Θ (φ := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (φ' := c₀₀) (by decide)
      (by decide)).trans ?_
    refine (cm Θ (θ := SimplexCategory.δ (1 : Fin 3)) (θ' := 𝟙 ⦋1⦌) (ψ := c₀₀) (ψ' := c₀₀)
      (by decide) (by decide)).symm.trans ((congrArg (· ≫ _) t₂.symm).trans ?_)
    refine (cm τ (φ := c₀₀) (φ' := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (by decide)
      (by decide)).trans ?_
    refine (cm τ (θ := c₀₀) (θ' := 𝟙 ⦋2⦌) (ψ := 𝟙 ⦋0⦌)
      (ψ' := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (by decide) (by decide)).symm.trans
        ((congrArg (· ≫ _) c₀).trans ?_)
    refine (cm v₀ (φ := 𝟙 ⦋0⦌) (φ' := 𝟙 ⦋0⦌) (by decide) (by decide)).trans ?_
    refine (congrArg (v₀ ≫ ·) ((congrArg (Functor.uncurry.obj B).map ?_).trans
      ((Functor.uncurry.obj B).map_id _))).trans (Category.comp_id v₀)
    exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))
  -- the boxes at two entries
  have hbox : readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) F =
      π ≫ exactShift ρ LF.joinCells (Index.mk 1 (pairIndex ⦋0⦌ ⦋0⦌))
        (joinPoint 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
          (fun _ _ ↦ le_refl _) κ) :=
    (congrArg (fun y ↦ readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌)
      (LF.pushedBox π ρ 0 0 y)) (cutsAt_cutsAt _ _ κ)).trans
        (LF.readCell_pushedBox π ρ 0 0 _ _ _ _ (by decide) (by decide) κ)
  have hp : readCell (q := colLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) v₀ =
      exactPoint ρ p ≫ (unitColumn B).app (Index.mk 1 (pairIndex ⦋0⦌ ⦋0⦌)) := by
    refine (congrArg (readCell (q := colLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)) _ _) hF).symm.trans ?_
    refine (readCell_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)
      (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)) (f := 𝟙 ⦋1⦌) (g := 𝟙 ⦋0⦌)
      (shiftHead.app (pairIndex ⦋0⦌ ⦋0⦌)) (by rfl) (by rfl) F).symm.trans ?_
    refine (congrArg (· ≫ _) hbox).trans ((Category.assoc _ _ _).trans ((congrArg (π ≫ ·)
      (CircleValue.exactShift_head ρ LF.joinCells LF.joinCells_head LF.joinCells_tail 1 _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.comp_const _ _)))))
  obtain ⟨c, hcube, htriangle, -, hcolumn, hpoint⟩ := Codiagonal.exists_cubeCells Θ τ F ![v₀, w₀]
    (exactPoint ρ p) h₂ hF hp t₂ (Fin.forall_fin_two.2 ⟨c₀, c₁⟩)
  refine ⟨c, hpoint, hcolumn, ?_, ?_, ?_⟩
  · rw [hcube]
    refine (readCell_comp (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) (q' := pairIndex ⦋1⦌ ⦋1⦌)
      (f' := 𝟙 ⦋1⦌) (g' := 𝟙 ⦋1⦌) (shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)) ?_ (by rfl) Θ).trans
        (congrArg (readCell (q := pairIndex ⦋1⦌ ⦋1⦌) _ _) h₁)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by
      revert k; decide))
  · refine Codiagonal.CubeCells.endEdge_eq_exactLifts ρ LF.joinCells LF.joinCells_head
      LF.joinCells_tail c π 0 κ₀ ?_ ?_ hpoint
    · rw [hcube]
      refine (readCell_comp (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        (q' := shiftLevels.obj (pairIndex ⦋1⦌ ⦋0⦌)) (f' := 𝟙 ⦋2⦌) (g' := 𝟙 ⦋0⦌) _ ?_ (by rfl)
          Θ).trans ((congrArg (readCell _ _) r₀).trans
            (LF.readCell_pushedBox π ρ 1 0 _ _ _ _ (by decide) (by decide) κ₀))
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
    · rw [htriangle]
      refine (readCell_comp (𝟙 ⦋1⦌) (CubeCells.endSideFace 0)
        (q' := shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (f' := 𝟙 ⦋1⦌) (g' := 𝟙 ⦋1⦌) _ ?_ (by rfl)
          τ).trans ((congrArg (readCell _ _) t₁).trans
            (LF.readCell_pushedBox π ρ 0 1 _ _ _ _ (by decide) (by decide) κ₀))
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
  · refine Codiagonal.CubeCells.endEdge_eq_exactLifts ρ LF.joinCells LF.joinCells_head
      LF.joinCells_tail c π 1 κ ?_ ?_ hpoint
    · rw [hcube]
      refine (readCell_comp (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (q' := shiftLevels.obj (pairIndex ⦋1⦌ ⦋0⦌)) (f' := 𝟙 ⦋2⦌) (g' := 𝟙 ⦋0⦌) _ ?_ (by rfl)
          Θ).trans ((congrArg (readCell _ _) r₁).trans
            (LF.readCell_pushedBox π ρ 1 0 _ _ _ _ (by decide) (by decide) κ))
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
    · rw [htriangle]
      refine (readCell_comp (𝟙 ⦋1⦌) (CubeCells.endSideFace 1)
        (q' := shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (f' := 𝟙 ⦋1⦌) (g' := 𝟙 ⦋1⦌) _ ?_ (by rfl)
          τ).trans ((congrArg (readCell _ _) t₀).trans
            (LF.readCell_pushedBox π ρ 0 1 _ _ _ _ (by decide) (by decide) κ))
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))

end FusionFieldTheory.LiftFamily
