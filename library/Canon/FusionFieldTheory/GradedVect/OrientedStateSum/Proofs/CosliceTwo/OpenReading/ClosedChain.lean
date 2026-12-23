/-
Sides of values moved to sides of rows by an explicit chain.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideComparison

/-!
# Chains of sides from values to rows

Let values on a diagram be joined, by paths constant at a point, to values read through a second
diagram, and there let the rectangles of a family be joined within units at the vertices to rows
over a space of parameters of fewer data.  Then the side of each member moves to the side of its
rows by the cells of these two homotopies, naturally along the paths of members; only this chain
depends on the member, the rows on its parameters alone.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.ChainData`: the joins.
* `FusionFieldTheory.CosliceTwo.ChainData.rowsSide`, `chainCell`: **the chain.**
* `FusionFieldTheory.CosliceTwo.ChainData.comp_chainCell`: **it is natural.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (toUnit)
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open FusionFieldTheory.Handles (moveCell isIso_moveCell comp_moveCell)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Y E G U : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {W W₀ : SSet.{0}}
  (T : RectangleMaps E W ⦋1⦌) (w : E ⟶ Y) (x : 𝟙_ _ ⟶ E) (i : U ⟶ G) (c : E ⟶ G) (p₀ : W ⟶ W₀)
  (S₀ : RectangleMaps G W₀ ⦋1⦌)

/-- The joins of values of members with rows: paths from the values, constant at the point, to
values read through a second diagram, and rectangles there from those of the members to the rows,
within units at the vertices. -/
structure ChainData where
  /-- The members are the point at the vertices. -/
  point_vertex : ∀ v, T.map v v (isBelow_self v) = toUnit W ≫ x.app _
  /-- The reading of the second diagram. -/
  read : G ⟶ Y
  read_unit : i ≫ read = toUnit U ≫ x ≫ w
  /-- The paths of values. -/
  path : E ⟶ Canon.pathDiagram Y
  path_start : path ≫ Canon.pathDiagram.eval Y 0 = w
  path_end : path ≫ Canon.pathDiagram.eval Y 1 = c ≫ read
  path_point : x ≫ path = (x ≫ w) ≫ constPaths Y
  /-- The rectangles joining members to rows. -/
  join : RectangleMaps G (Δ[1] ⊗ W) ⦋1⦌
  join_start : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
    pathSpace.incl W 0 ≫ join.map f g h = (T.postcomp c).map f g h
  join_end : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
    pathSpace.incl W 1 ≫ join.map f g h = (S₀.precomp p₀).map f g h
  join_vertex : ∀ v, ∃ l, join.map v v (isBelow_self v) = l ≫ i.app _
  rows_vertex : ∀ v, ∃ l, S₀.map v v (isBelow_self v) = l ≫ i.app _

namespace ChainData

variable {T w x i c p₀ S₀} (D : ChainData T w x i c p₀ S₀)
  {H : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    firstLine.op ⋙ Y} (hH : IsHead H) {μ : levelPoint (stepSpace Y) 0}
  (hμ : markOfMap (x ≫ w) = μ)

include D hμ

/-- The rows have the mark of the point as their vertices. -/
theorem hasVertices_rows : (S₀.postcomp D.read).HasVertices fun _ ↦ μ := fun v ↦
  (hasVertices_of_units D.rows_vertex D.read_unit v).trans (congrArg SSet.const hμ)

/-- The join has the mark of the point as its vertices. -/
theorem hasVertices_join : (D.join.postcomp D.read).HasVertices fun _ ↦ μ := fun v ↦
  (hasVertices_of_units D.join_vertex D.read_unit v).trans (congrArg SSet.const hμ)

/-- The values have the mark of the point as their vertices. -/
theorem hasVertices_values : (T.postcomp w).HasVertices fun _ ↦ μ := fun v ↦
  (hasVertices_of_point D.point_vertex w v).trans (congrArg SSet.const hμ)

/-- The paths have the mark of the point as their vertices. -/
theorem hasVertices_path : (pathValues T D.path).HasVertices fun _ ↦ μ := fun v ↦
  (hasVertices_pathValues_of_point D.point_vertex D.path_point v).trans (congrArg SSet.const hμ)

/-- The values read through the second diagram have the mark of the point as their vertices. -/
theorem hasVertices_read : (T.postcomp (c ≫ D.read)).HasVertices fun _ ↦ μ := fun v ↦ by
  refine (hasVertices_of_point D.point_vertex (c ≫ D.read) v).trans
    (congrArg SSet.const (Eq.trans (congrArg markOfMap ?_) hμ))
  rw [← D.path_end, ← Category.assoc x, D.path_point, Category.assoc, constPaths_eval,
    Category.comp_id]

/-- The sides of the rows, as one map. -/
def rowsMap : W₀ ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  pinnedSide hH (D.hasVertices_rows hμ)

variable {hW : IsMarked (pinnedMark (stepSpace Y))} {a : MarkedBicat hW} (ha : μ = a.mark)

/-- **The side of rows**, from the object of the point to itself. -/
def rowsSide (c₀ : W₀ _⦋0⦌) : a ⟶ a :=
  sideLoop hH (D.hasVertices_rows hμ) ha c₀

/-- The side of a member read through the second diagram. -/
def readSide (d : W _⦋0⦌) : a ⟶ a :=
  sideLoop hH (D.hasVertices_read hμ) ha d

/-- The homotopy of sides of the paths of values. -/
def pathHomotopy : Δ[1] ⊗ W ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  pinnedSide hH (D.hasVertices_path hμ)

/-- The homotopy of sides of the join. -/
def joinHomotopy : Δ[1] ⊗ W ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  pinnedSide hH (D.hasVertices_join hμ)

/-- The paths of values start at the sides of the values. -/
theorem incl_zero_pathHomotopy :
    pathSpace.incl W 0 ≫ D.pathHomotopy hH hμ = pinnedSide hH (D.hasVertices_values hμ) :=
  incl_pathSide _ _ _ _ 0 D.path_start _

/-- The paths of values end at the sides read through the second diagram. -/
theorem incl_one_pathHomotopy :
    pathSpace.incl W 1 ≫ D.pathHomotopy hH hμ = pinnedSide hH (D.hasVertices_read hμ) :=
  incl_pathSide _ _ _ _ 1 D.path_end _

/-- The join starts there. -/
theorem incl_zero_joinHomotopy :
    pathSpace.incl W 0 ≫ D.joinHomotopy hH hμ = pinnedSide hH (D.hasVertices_read hμ) :=
  incl_pinnedSide _ _ _ 0 fun f g h ↦ (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ D.read.app _) (D.join_start f g h)).trans (Category.assoc _ _ _))

/-- The join ends at the sides of the rows. -/
theorem incl_one_joinHomotopy :
    pathSpace.incl W 1 ≫ D.joinHomotopy hH hμ = p₀ ≫ D.rowsMap hH hμ := by
  refine Eq.trans ?_ (comp_pinnedSide _ (D.hasVertices_rows hμ) p₀).symm
  exact incl_pinnedSide _ _ _ 1 fun f g h ↦ (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ D.read.app _) (D.join_end f g h)).trans (Category.assoc _ _ _))

/-- **The chain**: the cells of the two homotopies at a member. -/
def chainCell {d : W _⦋0⦌} {f : a ⟶ a}
    (hf : f.edge = (pinnedSide hH (D.hasVertices_values hμ)).app (op ⦋0⦌) d) :
    f ⟶ D.rowsSide hH hμ ha (p₀.app (op ⦋0⦌) d) :=
  moveCell (f' := D.readSide hH hμ ha d) (D.pathHomotopy hH hμ)
      (D.incl_zero_pathHomotopy hH hμ) (D.incl_one_pathHomotopy hH hμ) hf rfl ≫
    moveCell (f := D.readSide hH hμ ha d) (f' := D.rowsSide hH hμ ha (p₀.app (op ⦋0⦌) d))
      (D.joinHomotopy hH hμ) (D.incl_zero_joinHomotopy hH hμ) (D.incl_one_joinHomotopy hH hμ)
      rfl rfl

/-- The chain is invertible. -/
theorem isIso_chainCell {d : W _⦋0⦌} {f : a ⟶ a}
    (hf : f.edge = (pinnedSide hH (D.hasVertices_values hμ)).app (op ⦋0⦌) d) :
    IsIso (D.chainCell hH hμ ha hf) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_moveCell _ _ _ _ _) (isIso_moveCell _ _ _ _ _)

/-- **The chain is natural along paths of members.** -/
theorem comp_chainCell {δ : Δ[1] ⟶ W} {d d' : W _⦋0⦌}
    (u₀ : intervalVertex 0 ≫ δ = SSet.const d) (u₁ : intervalVertex 1 ≫ δ = SSet.const d')
    {f f' : a ⟶ a} (hf : f.edge = (pinnedSide hH (D.hasVertices_values hμ)).app (op ⦋0⦌) d)
    (hf' : f'.edge = (pinnedSide hH (D.hasVertices_values hμ)).app (op ⦋0⦌) d') (η : f ⟶ f')
    (hη : HoPoint.arrow (hZ := hW.isPinned.segal 1) η =
      (pathArrow (δ ≫ pinnedSide hH (D.hasVertices_values hμ))).map (constMap _))
    (η₀ : D.rowsSide hH hμ ha (p₀.app (op ⦋0⦌) d) ⟶ D.rowsSide hH hμ ha (p₀.app (op ⦋0⦌) d'))
    (hη₀ : HoPoint.arrow (hZ := hW.isPinned.segal 1) η₀ =
      (pathArrow ((δ ≫ p₀) ≫ D.rowsMap hH hμ)).map (constMap _)) :
    η ≫ D.chainCell hH hμ ha hf' = D.chainCell hH hμ ha hf ≫ η₀ := by
  let Q := pinnedSide hH (D.hasVertices_read hμ)
  have hend : ∀ {v : Fin 2} {e : W _⦋0⦌}, intervalVertex v ≫ δ = SSet.const e →
      pathEnd (δ ≫ Q) v = (D.readSide hH hμ ha e).edge := fun he ↦
    pathEnd_eq_of_comp_eq ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Q) he).trans (SSet.const_comp _ _)))
  let η₁ : D.readSide hH hμ ha d ⟶ D.readSide hH hμ ha d' :=
    HoPoint.pathCell (p := (D.readSide hH hμ ha d).point)
      (q := (D.readSide hH hμ ha d').point) (δ ≫ Q) (hend u₀) (hend u₁)
  have h₁ : HoPoint.arrow (hZ := hW.isPinned.segal 1) η₁ =
      (pathArrow (δ ≫ Q)).map (constMap _) := HoPoint.arrow_pathCell _ _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ moveCell _ _ _ _ _)
    (comp_moveCell _ _ _ δ u₀ u₁ _ _ _ _ η η₁ hη h₁)).trans
      ((Category.assoc _ _ _).trans ((congrArg (moveCell _ _ _ _ _ ≫ ·)
        (comp_moveCell _ _ _ δ u₀ u₁ _ _ _ _ η₁ η₀ h₁
          (by rw [← Category.assoc]; exact hη₀))).trans (Category.assoc _ _ _).symm)))

end ChainData

end FusionFieldTheory.CosliceTwo
