import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageBoxes

/-!
# Slabs over squares, closed by triangles of squares

A cell with two steps in the first direction and one in the second, whose first face is degenerate
and starts at the unit, and a triangle of squares on its middle face, from the unit to one
point, are the data of two edges of the undercategory: the boxes at the two ends of the slab.

## Main definitions and results

* `FusionFieldTheory.Codiagonal.CubeCells`: the data.
* `FusionFieldTheory.Codiagonal.CubeCells.endEdge`: **the edges at the two ends.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {m : ℕ} {K : SSet.{0}}
  {q q' : Fin 2 → SimplexCategory}

/-- Operators of indices compose. -/
theorem comp_map_map {k : Fin 2 → SimplexCategory}
    (x : K ⟶ (C.obj (m : SegalGamma)).obj (op q)) (g : q' ⟶ q) (g' : k ⟶ q') :
    (x ≫ (C.obj (m : SegalGamma)).map g.op) ≫ (C.obj (m : SegalGamma)).map g'.op =
      x ≫ (C.obj (m : SegalGamma)).map (g' ≫ g).op :=
  (Category.assoc _ _ _).trans (congrArg (x ≫ ·)
    ((C.obj (m : SegalGamma)).map_comp g.op g'.op).symm)

/-- Maps into the index of a point are equal. -/
theorem hom_pair_zero_ext (f g : q ⟶ pairIndex ⦋0⦌ ⦋0⦌) : f = g :=
  funext fun i ↦ by
    fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The units in the first columns agree under all operators of the columns. -/
theorem unitColumn_map (g : colLevels.obj q' ⟶ colLevels.obj q) :
    (unitColumn C).app (Index.mk m q) ≫ (C.obj (m : SegalGamma)).map g.op =
      (unitColumn C).app (Index.mk m q') := by
  let v : (Index.mk m (colLevels.obj q) : Index 2) ⟶ Index.mk m (colLevels.obj q') :=
    (𝟙 _, g.op)
  have h : (C.obj (m : SegalGamma)).map g.op = (Functor.uncurry.obj C).map v := by
    change _ = (C.map (𝟙 _)).app _ ≫ _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rw [h]
  refine ((Functor.uncurry.obj C).map_comp (X := ((0 : ℕ), op pointIndex)) _ v).symm.trans
    (congrArg (Functor.uncurry.obj C).map (Prod.ext (SegalGamma.hom_zero_ext _ _) ?_))
  refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
    Subsingleton.elim (α := Fin 1) _ _))

/-- The units in the first columns move with maps of targets. -/
theorem comp_unitColumn_natural {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (F : C ⟶ C')
    (p : K ⟶ (C.obj (0 : ℕ)).obj (op pointIndex)) :
    (p ≫ (F.app ((0 : ℕ) : SegalGamma)).app (op pointIndex)) ≫
        (unitColumn C').app (Index.mk m q) =
      (p ≫ (unitColumn C).app (Index.mk m q)) ≫
        (F.app (m : SegalGamma)).app (op (colLevels.obj q)) :=
  (Category.assoc _ _ _).trans ((congrArg (p ≫ ·)
    ((Functor.uncurry.map F).naturality (X := ((0 : ℕ), op pointIndex))
      (Y := (onLevels colLevels).obj (Index.mk m q)) _).symm).trans (Category.assoc _ _ _).symm)

/-- A first column at the unit stays one under the operators. -/
theorem shiftHead_map {x : K ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj q))}
    {p : K ⟶ (C.obj (0 : ℕ)).obj (op pointIndex)}
    (h : x ≫ (C.obj (m : SegalGamma)).map (shiftHead.app q).op =
      p ≫ (unitColumn C).app (Index.mk m q)) (g : q' ⟶ q) :
    (x ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map g).op) ≫
        (C.obj (m : SegalGamma)).map (shiftHead.app q').op =
      p ≫ (unitColumn C).app (Index.mk m q') := by
  refine (comp_map_map x _ _).trans ((congrArg (fun t ↦ x ≫ (C.obj (m : SegalGamma)).map t.op)
    (shiftHead.naturality g).symm).trans ((comp_map_map x _ _).symm.trans ?_))
  exact (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    (congrArg (p ≫ ·) (unitColumn_map (colLevels.map g))))

/-- An outer face in a row stays one under the operators. -/
theorem shiftTail_map {x : K ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj q))}
    {y : K ⟶ (C.obj (m : SegalGamma)).obj (op (rowLevels.obj q))}
    (h : x ≫ (C.obj (m : SegalGamma)).map (shiftTail.app q).op =
      y ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app q).op) (g : q' ⟶ q) :
    (x ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map g).op) ≫
        (C.obj (m : SegalGamma)).map (shiftTail.app q').op =
      (y ≫ (C.obj (m : SegalGamma)).map (rowLevels.map g).op) ≫
        (C.obj (m : SegalGamma)).map (rowCollapse.app q').op := by
  refine (comp_map_map x _ _).trans ((congrArg (fun t ↦ x ≫ (C.obj (m : SegalGamma)).map t.op)
    (shiftTail.naturality g).symm).trans ((comp_map_map x _ _).symm.trans ?_))
  refine (congrArg (· ≫ _) h).trans ((comp_map_map y _ _).trans
    (Eq.trans ?_ (comp_map_map y _ _).symm))
  exact congrArg (fun t ↦ y ≫ (C.obj (m : SegalGamma)).map t.op) (rowCollapse.naturality g)

/-- Images of edges of two sides agree when the images of their sides do. -/
theorem edgeOfSides_diagramMap_congr {C' D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D)
    (β : C' ⟶ D) {h : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌))}
    {v : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌))}
    {h' : K ⟶ (C'.obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌))}
    {v' : K ⟶ (C'.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌))}
    (w : h ≫ (C.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      v ≫ (C.obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
    (w' : h' ≫ (C'.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      v' ≫ (C'.obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
    (hh : h ≫ (α.app (m : SegalGamma)).app _ = h' ≫ (β.app (m : SegalGamma)).app _)
    (hv : v ≫ (α.app (m : SegalGamma)).app _ = v' ≫ (β.app (m : SegalGamma)).app _) :
    edgeOfSides m h v w ≫ (diagramMap α).app (lineIndex m ⦋1⦌) =
      edgeOfSides m h' v' w' ≫ (diagramMap β).app (lineIndex m ⦋1⦌) :=
  (isPullback_edge D m).hom_ext
    ((comp_diagramMap_restrict m α _ _ _ (edgeOfSides_horEdge m h v w)).trans
      ((congrArg (· ≫ _) hh).trans
        (comp_diagramMap_restrict m β _ _ _ (edgeOfSides_horEdge m h' v' w')).symm))
    ((comp_diagramMap_restrict m α _ _ _ (edgeOfSides_verEdge m h v w)).trans
      ((congrArg (· ≫ _) hv).trans
        (comp_diagramMap_restrict m β _ _ _ (edgeOfSides_verEdge m h' v' w')).symm))

/-- Outer faces in rows move with maps of targets. -/
theorem shiftTail_natural {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (F : C ⟶ C')
    {x : K ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj q))}
    {y : K ⟶ (C.obj (m : SegalGamma)).obj (op (rowLevels.obj q))}
    (h : x ≫ (C.obj (m : SegalGamma)).map (shiftTail.app q).op =
      y ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app q).op) :
    (x ≫ (F.app (m : SegalGamma)).app _) ≫ (C'.obj (m : SegalGamma)).map (shiftTail.app q).op =
      (y ≫ (F.app (m : SegalGamma)).app _) ≫
        (C'.obj (m : SegalGamma)).map (rowCollapse.app q).op := by
  refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·)
    ((F.app (m : SegalGamma)).naturality (shiftTail.app q).op).symm).trans
      ((Category.assoc _ _ _).symm.trans ?_))
  exact (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (y ≫ ·) ((F.app (m : SegalGamma)).naturality (rowCollapse.app q).op)).trans
      (Category.assoc _ _ _).symm))

/-- First columns at the unit move with maps of targets. -/
theorem shiftHead_natural {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (F : C ⟶ C')
    {x : K ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj q))}
    {p : K ⟶ (C.obj (0 : ℕ)).obj (op pointIndex)}
    (h : x ≫ (C.obj (m : SegalGamma)).map (shiftHead.app q).op =
      p ≫ (unitColumn C).app (Index.mk m q)) :
    (x ≫ (F.app (m : SegalGamma)).app _) ≫ (C'.obj (m : SegalGamma)).map (shiftHead.app q).op =
      (p ≫ (F.app ((0 : ℕ) : SegalGamma)).app (op pointIndex)) ≫
        (unitColumn C').app (Index.mk m q) := by
  refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·)
    ((F.app (m : SegalGamma)).naturality (shiftHead.app q).op).symm).trans
      ((Category.assoc _ _ _).symm.trans ?_))
  exact (congrArg (· ≫ _) h).trans (comp_unitColumn_natural F p).symm

/-- Cells with constant paths at a point are known by their shifted cells and their points. -/
theorem decalageCell_point_congr
    {x x' : K ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)))}
    {y y' : K ⟶ (C.obj (m : SegalGamma)).obj (op (rowLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)))}
    {p p' : K ⟶ (C.obj (0 : ℕ)).obj (op pointIndex)}
    {ht : x ≫ (C.obj (m : SegalGamma)).map (shiftTail.app _).op =
      y ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app _).op}
    {ht' : x' ≫ (C.obj (m : SegalGamma)).map (shiftTail.app _).op =
      y' ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app _).op}
    {hh : x ≫ (C.obj (m : SegalGamma)).map (shiftHead.app _).op =
      p ≫ (unitColumn C).app (Index.mk m (pairIndex ⦋0⦌ ⦋0⦌))}
    {hh' : x' ≫ (C.obj (m : SegalGamma)).map (shiftHead.app _).op =
      p' ≫ (unitColumn C).app (Index.mk m (pairIndex ⦋0⦌ ⦋0⦌))}
    (hx : x = x') (hp : p = p') :
    decalageCell x y p ht hh = decalageCell x' y' p' ht' hh' := by
  have e : rowCollapse.app (pairIndex ⦋0⦌ ⦋0⦌) = 𝟙 (pairIndex ⦋0⦌ ⦋0⦌) := hom_pair_zero_ext _ _
  have h₁ : ∀ z : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋0⦌)),
      z ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app (pairIndex ⦋0⦌ ⦋0⦌)).op = z := fun z ↦
    (congrArg (fun t : pairIndex ⦋0⦌ ⦋0⦌ ⟶ pairIndex ⦋0⦌ ⦋0⦌ ↦
      z ≫ (C.obj (m : SegalGamma)).map t.op) e).trans ((congrArg (z ≫ ·)
        ((C.obj (m : SegalGamma)).map_id _)).trans (Category.comp_id z))
  refine decalageCell_congr x y p ht hh hx ?_ hp
  exact (h₁ y).symm.trans (ht.symm.trans ((congrArg (· ≫ _) hx).trans (ht'.trans (h₁ y'))))

/-- Points of cells move with maps of diagrams. -/
theorem pointOfCell_diagramMap {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ C')
    (x : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋0⦌))) :
    (x ≫ pointOfCell C m) ≫ (diagramMap α).app (lineIndex m ⦋0⦌) =
      (x ≫ (α.app (m : SegalGamma)).app _) ≫ pointOfCell C' m := by
  have := isIso_restrict_zero C' m
  refine (cancel_mono (restrict C' m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _))).1 ?_
  have e₁ : (diagramMap α).app (lineIndex m ⦋0⦌) ≫
      restrict C' m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _) =
      restrict C m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _) ≫
        (CosliceTwo.levelEval m ⦋0⦌ ⦋0⦌).map α :=
    (CosliceTwo.restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _)).naturality α
  have e₂ : (α.app (m : SegalGamma)).app (op (pairIndex ⦋0⦌ ⦋0⦌)) ≫
      (toLevels C' m).app (op (pairIndex ⦋0⦌ ⦋0⦌)) =
      (toLevels C m).app _ ≫ (CosliceTwo.levelEval m ⦋0⦌ ⦋0⦌).map α :=
    (NatTrans.congr_app (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map α))
      (CobordismLow.Local.Index.mk m (pairIndex ⦋0⦌ ⦋0⦌))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).trans
    (congrArg (x ≫ ·) (pointOfCell_restrict C m)))).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pointOfCell_restrict C' m))).symm
  exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) e₂.symm).trans
    (Category.assoc _ _ _).symm)

variable (C m K) in
/-- A slab over a square and a triangle of squares on its middle face. -/
structure CubeCells where
  /-- The slab. -/
  cube : K ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj (pairIndex ⦋1⦌ ⦋1⦌)))
  /-- The triangle of squares. -/
  triangle : K ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋2⦌)))
  /-- The edge from the unit of which the first face is degenerate. -/
  start : K ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌)))
  /-- The last column of the triangle. -/
  column : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋0⦌))
  /-- The point over no labels. -/
  point : K ⟶ (C.obj (0 : ℕ)).obj (op pointIndex)
  /-- The edge starts at the unit. -/
  start_head : start ≫ (C.obj (m : SegalGamma)).map (shiftHead.app _).op =
    point ≫ (unitColumn C).app (Index.mk m (pairIndex ⦋0⦌ ⦋0⦌))
  /-- The first face is degenerate. -/
  cube_start : cube ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
      (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌))).op =
    start ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
      (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).op
  /-- The triangle lies on the middle face. -/
  triangle_face : triangle ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
      (pairHom (𝟙 ⦋0⦌) (SimplexCategory.δ (2 : Fin 3)))).op =
    cube ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
      (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌))).op
  /-- The first column of the triangle is the unit. -/
  triangle_head : triangle ≫ (C.obj (m : SegalGamma)).map (shiftHead.app _).op =
    point ≫ (unitColumn C).app (Index.mk m (pairIndex ⦋0⦌ ⦋2⦌))
  /-- The last column of the triangle is constant. -/
  triangle_tail : triangle ≫ (C.obj (m : SegalGamma)).map (shiftTail.app _).op =
    column ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app (pairIndex ⦋0⦌ ⦋2⦌)).op

namespace CubeCells

variable (c : CubeCells C m K)

/-- The first column of the slab is the unit. -/
theorem cube_head :
    c.cube ≫ (C.obj (m : SegalGamma)).map (shiftHead.app _).op =
      c.point ≫ (unitColumn C).app (Index.mk m (pairIndex ⦋1⦌ ⦋1⦌)) := by
  have h := shiftHead_map c.start_head
    (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  rw [← c.cube_start] at h
  let g := colLevels.map (pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))
  have e : shiftHead.app (pairIndex ⦋1⦌ ⦋1⦌) = (g ≫ shiftHead.app (pairIndex ⦋0⦌ ⦋1⦌)) ≫
      shiftLevels.map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌)) := by
    funext i; fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
  refine (congrArg (fun t ↦ c.cube ≫ (C.obj (m : SegalGamma)).map t.op) e).trans ?_
  refine (comp_map_map _ _ (g ≫ shiftHead.app (pairIndex ⦋0⦌ ⦋1⦌))).symm.trans
    ((comp_map_map _ (shiftHead.app (pairIndex ⦋0⦌ ⦋1⦌)) g).symm.trans ?_)
  exact (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    (congrArg (c.point ≫ ·) (unitColumn_map g)))

/-- The last column of the square under the slab is constant. -/
theorem cube_column :
    c.cube ≫ (C.obj (m : SegalGamma)).map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) ≫
        shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op =
      c.column ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app (pairIndex ⦋0⦌ ⦋1⦌)).op := by
  have h := shiftTail_map c.triangle_tail
    (pairHom (𝟙 ⦋0⦌) (SimplexCategory.δ (2 : Fin 3)))
  rw [c.triangle_face] at h
  refine (congrArg (fun t ↦ c.cube ≫ (C.obj (m : SegalGamma)).map t.op)
    (shiftTail.naturality (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)))).trans
      ((comp_map_map _ _ _).symm.trans (h.trans ((comp_map_map _ _ _).trans ?_)))
  exact congrArg (fun t : pairIndex ⦋0⦌ ⦋1⦌ ⟶ pairIndex ⦋0⦌ ⦋0⦌ ↦
    c.column ≫ (C.obj (m : SegalGamma)).map t.op) (hom_pair_zero_ext _ _)

/-- The face of the triangle at an end. -/
abbrev endSideFace (j : Fin 2) : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
  SimplexCategory.δ (![1, 0] j)

/-- The row of the square under the slab at an end. -/
abbrev endRow (j : Fin 2) : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌)) :=
  c.cube ≫ (C.obj (m : SegalGamma)).map (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫
    shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op

/-- The horizontal box at an end lies on its row. -/
theorem endRow_spec (j : Fin 2) :
    (c.cube ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
        (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).op) ≫
          (C.obj (m : SegalGamma)).map (shiftTail.app _).op =
      c.endRow j ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app (pairIndex ⦋1⦌ ⦋0⦌)).op := by
  refine (comp_map_map _ _ _).trans (Eq.trans ?_ (comp_map_map _ _ _).symm)
  refine congrArg (fun t ↦ c.cube ≫ (C.obj (m : SegalGamma)).map t.op)
    ((shiftTail.naturality _).symm.trans ?_)
  have e : rowCollapse.app (pairIndex ⦋1⦌ ⦋0⦌) = 𝟙 (pairIndex ⦋1⦌ ⦋0⦌) := by
    funext i; fin_cases i
    · rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  exact ((congrArg (· ≫ _) e).trans (Category.id_comp _)).symm

/-- The horizontal box at an end. -/
def endHor (j : Fin 2) : K ⟶ ((decalage C).obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌)) :=
  decalageCell _ (c.endRow j) c.point (c.endRow_spec j) (shiftHead_map c.cube_head _)

/-- The vertical box at an end lies on the last column. -/
theorem endColumn_spec (j : Fin 2) :
    (c.triangle ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
        (pairHom (𝟙 ⦋0⦌) (endSideFace j))).op) ≫ (C.obj (m : SegalGamma)).map (shiftTail.app _).op =
      c.column ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app (pairIndex ⦋0⦌ ⦋1⦌)).op :=
  (shiftTail_map c.triangle_tail _).trans ((comp_map_map _ _ _).trans
    (congrArg (fun t : pairIndex ⦋0⦌ ⦋1⦌ ⟶ pairIndex ⦋0⦌ ⦋0⦌ ↦
      c.column ≫ (C.obj (m : SegalGamma)).map t.op) (hom_pair_zero_ext _ _)))

/-- The vertical box at an end. -/
def endVer (j : Fin 2) : K ⟶ ((decalage C).obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌)) :=
  decalageCell _ c.column c.point (c.endColumn_spec j) (shiftHead_map c.triangle_head _)

/-- The two boxes at an end meet. -/
theorem end_meet (j : Fin 2) :
    c.endHor j ≫ ((decalage C).obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      c.endVer j ≫ ((decalage C).obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op := by
  have hh := shiftHead_map (shiftHead_map c.cube_head
    (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)))
    (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌))
  have hv := shiftHead_map (shiftHead_map c.triangle_head (pairHom (𝟙 ⦋0⦌) (endSideFace j)))
    (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
  refine (decalageCell_map _ _ _ _ _ _ (ht' := shiftTail_map (c.endRow_spec j) _) (hh' := hh)).trans
    ((decalageCell_congr _ _ _ _ _ ?_ ?_ rfl).trans (decalageCell_map _ _ _ _ _ _
      (ht' := shiftTail_map (c.endColumn_spec j) _) (hh' := hv)).symm)
  · refine (comp_map_map _ _ _).trans (Eq.trans ?_ (comp_map_map _ _ _).symm)
    have e₁ : shiftLevels.map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) ≫
        shiftLevels.map (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) =
        shiftLevels.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫
          shiftLevels.map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, pairHom_comp, pairHom_comp]
      simp only [Category.comp_id, Category.id_comp]
    have e₂ : shiftLevels.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫
        shiftLevels.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.δ (2 : Fin 3))) =
        shiftLevels.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫
          shiftLevels.map (pairHom (𝟙 ⦋0⦌) (endSideFace j)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, pairHom_comp, pairHom_comp]
      congr 2
      ext k : 3; fin_cases k; fin_cases j <;> rfl
    refine (congrArg (fun t ↦ c.cube ≫ (C.obj (m : SegalGamma)).map t.op) e₁).trans
      ((comp_map_map _ _ _).symm.trans ((congrArg (· ≫ _) c.triangle_face.symm).trans
        ((comp_map_map _ _ _).trans ?_)))
    exact congrArg (fun t ↦ c.triangle ≫ (C.obj (m : SegalGamma)).map t.op) e₂
  · refine (comp_map_map _ _ _).trans (Eq.trans ?_ (congrArg (fun t : pairIndex ⦋0⦌ ⦋0⦌ ⟶
      pairIndex ⦋0⦌ ⦋0⦌ ↦ c.column ≫ (C.obj (m : SegalGamma)).map t.op)
      (hom_pair_zero_ext (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫
        rowCollapse.app (pairIndex ⦋0⦌ ⦋1⦌)) _)))
    refine (congrArg (fun t : pairIndex ⦋0⦌ ⦋0⦌ ⟶ shiftLevels.obj (pairIndex ⦋1⦌ ⦋1⦌) ↦
      c.cube ≫ (C.obj (m : SegalGamma)).map t.op) ?_).trans
      ((comp_map_map _ (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) ≫ shiftTail.app _)
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).symm.trans
          ((congrArg (· ≫ _) c.cube_column).trans (comp_map_map _ _ _)))
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) (funext fun i ↦ ?_)
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- **The edge of the undercategory at an end.** -/
def endEdge (j : Fin 2) : K ⟶ (total (decalage C) m).obj (op ⦋1⦌) :=
  edgeOfSides m _ _ (c.end_meet j)

/-- The edge of the start lies on its end. -/
theorem start_spec :
    c.start ≫ (C.obj (m : SegalGamma)).map (shiftTail.app (pairIndex ⦋0⦌ ⦋0⦌)).op =
      (c.start ≫ (C.obj (m : SegalGamma)).map (shiftTail.app (pairIndex ⦋0⦌ ⦋0⦌)).op) ≫
        (C.obj (m : SegalGamma)).map (rowCollapse.app (pairIndex ⦋0⦌ ⦋0⦌)).op :=
  (congrArg (fun t : pairIndex ⦋0⦌ ⦋0⦌ ⟶ shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌) ↦
    c.start ≫ (C.obj (m : SegalGamma)).map t.op) ((congrArg (· ≫ shiftTail.app _)
      (hom_pair_zero_ext (rowCollapse.app (pairIndex ⦋0⦌ ⦋0⦌)) (𝟙 _))).trans
        (Category.id_comp _)).symm).trans (comp_map_map _ _ _).symm

/-- The edge of the end lies on the last column. -/
theorem end_spec :
    (c.triangle ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2))).op) ≫
          (C.obj (m : SegalGamma)).map (shiftTail.app (pairIndex ⦋0⦌ ⦋0⦌)).op =
      c.column ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app (pairIndex ⦋0⦌ ⦋0⦌)).op :=
  (shiftTail_map c.triangle_tail _).trans ((comp_map_map _ _ _).trans
    (congrArg (fun t : pairIndex ⦋0⦌ ⦋0⦌ ⟶ pairIndex ⦋0⦌ ⦋0⦌ ↦
      c.column ≫ (C.obj (m : SegalGamma)).map t.op) (hom_pair_zero_ext _ _)))

/-- The start of the slab as a point of the décalage. -/
def startCell : K ⟶ ((decalage C).obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋0⦌)) :=
  decalageCell (q := pairIndex ⦋0⦌ ⦋0⦌) _ _ c.point c.start_spec c.start_head

/-- The end of the slab as a point of the décalage. -/
def endCell : K ⟶ ((decalage C).obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋0⦌)) :=
  decalageCell (q := pairIndex ⦋0⦌ ⦋0⦌) _ c.column c.point c.end_spec
    (shiftHead_map c.triangle_head _)

/-- Both horizontal boxes start at the start of the slab. -/
theorem endHor_start (j : Fin 2) :
    c.endHor j ≫ ((decalage C).obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).op = c.startCell := by
  refine (decalageCell_map _ _ _ _ _ _ (ht' := shiftTail_map (c.endRow_spec j) _)
    (hh' := shiftHead_map (shiftHead_map c.cube_head _) _)).trans
      (decalageCell_point_congr ?_ rfl)
  have e₁ : shiftLevels.map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) ≫
      shiftLevels.map (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) =
      shiftLevels.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫
        shiftLevels.map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, pairHom_comp, pairHom_comp]
    simp only [Category.comp_id, Category.id_comp]
  have e₂ : shiftLevels.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫
      shiftLevels.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) = 𝟙 _ := by
    rw [← Functor.map_comp, pairHom_comp, Category.id_comp,
      SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ _) (𝟙 _),
      pairHom_id, CategoryTheory.Functor.map_id]
  refine (comp_map_map _ _ _).trans ((congrArg (fun t ↦ c.cube ≫ (C.obj (m : SegalGamma)).map t.op)
    e₁).trans ((comp_map_map _ _ _).symm.trans ((congrArg (· ≫ _) c.cube_start).trans
      ((comp_map_map _ _ _).trans ?_))))
  refine (congrArg (fun t ↦ c.start ≫ (C.obj (m : SegalGamma)).map t.op) e₂).trans ?_
  exact (congrArg (c.start ≫ ·) ((C.obj (m : SegalGamma)).map_id _)).trans (Category.comp_id _)

/-- Both vertical boxes end at the end of the slab. -/
theorem endVer_end (j : Fin 2) :
    c.endVer j ≫ ((decalage C).obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op = c.endCell := by
  refine (decalageCell_map _ _ _ _ _ _ (ht' := shiftTail_map (c.endColumn_spec j) _)
    (hh' := shiftHead_map (shiftHead_map c.triangle_head _) _)).trans
      (decalageCell_point_congr ?_ rfl)
  refine (comp_map_map _ _ _).trans
    (congrArg (fun t : shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌) ⟶ shiftLevels.obj (pairIndex ⦋0⦌ ⦋2⦌) ↦
      c.triangle ≫ (C.obj (m : SegalGamma)).map t.op) ?_)
  rw [← Functor.map_comp, pairHom_comp]
  congr 2
  ext k : 3; fin_cases k; fin_cases j <;> rfl

/-- The starts of the edges at the ends. -/
theorem endEdge_start (j : Fin 2) :
    c.endEdge j ≫ (total (decalage C) m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      c.startCell ≫ pointOfCell (decalage C) m :=
  (edgeOfSides_start m _ _ (c.end_meet j)).trans (congrArg (· ≫ _) (c.endHor_start j))

/-- The ends of the edges at the ends. -/
theorem endEdge_end (j : Fin 2) :
    c.endEdge j ≫ (total (decalage C) m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      c.endCell ≫ pointOfCell (decalage C) m :=
  (edgeOfSides_end m _ _ (c.end_meet j)).trans (congrArg (· ≫ _) (c.endVer_end j))

end CubeCells

end FusionFieldTheory.Codiagonal
