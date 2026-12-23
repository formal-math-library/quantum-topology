import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsEdges
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.VerticalArrows

/-!
# Edges of a total space from two sides

A cell with one step in the first direction and a cell with one step in the second direction which
meet exactly form an edge of the total space.  It is natural in the diagram, its ends are the
outer ends of the two sides, and it is known by its two sides.

## Main definitions and results

* `FusionFieldTheory.Codiagonal.pointOfCell`: a cell without steps as a point of the total space.
* `FusionFieldTheory.Codiagonal.edgeOfSides`: **the edge of two sides.**
* `FusionFieldTheory.Codiagonal.edgeOfSides_start`, `edgeOfSides_end`: its ends.
* `FusionFieldTheory.Codiagonal.edgeOfSides_degenerate`: two degenerate sides.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (m : ℕ) {K : SSet.{0}}

/-- A cell without steps is a point of the total space. -/
def pointOfCell : (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋0⦌)) ⟶ (total C m).obj (op ⦋0⦌) :=
  (C.obj (m : SegalGamma)).map (pairHom (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).op ≫ (toLevels C m).app _ ≫
    inv (restrict C m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _)) (I := isIso_restrict_zero C m)

/-- The square at the point of a cell without steps. -/
theorem pointOfCell_restrict :
    pointOfCell C m ≫ restrict C m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _) =
      (toLevels C m).app (op (pairIndex ⦋0⦌ ⦋0⦌)) := by
  have := isIso_restrict_zero C m
  rw [pointOfCell, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have e : pairHom (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) =
      𝟙 (pairIndex ⦋0⦌ ⦋0⦌) :=
    (congrArg₂ pairHom (SimplexCategory.isTerminalZero.hom_ext _ _)
      (SimplexCategory.isTerminalZero.hom_ext _ _)).trans (pairHom_id _ _)
  rw [e, op_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable {C}

/-- The edge of a horizontal and a vertical side which meet. -/
def edgeOfSides (h : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌)))
    (v : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌)))
    (w : h ≫ (C.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      v ≫ (C.obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) :
    K ⟶ (total C m).obj (op ⦋1⦌) :=
  (isPullback_edge C m).lift (h ≫ (toLevels C m).app _) (v ≫ (toLevels C m).app _)
    ((Category.assoc _ _ _).trans ((congrArg (h ≫ ·) ((toLevels C m).naturality _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w).trans ((Category.assoc _ _ _).trans
        ((congrArg (v ≫ ·) ((toLevels C m).naturality _)).trans (Category.assoc _ _ _).symm))))))

variable (h : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌)))
    (v : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌)))
    (w : h ≫ (C.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      v ≫ (C.obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)

/-- The horizontal side of the edge of two sides. -/
theorem edgeOfSides_horEdge :
    edgeOfSides m h v w ≫ horEdge C m = h ≫ (toLevels C m).app _ :=
  (isPullback_edge C m).lift_fst _ _ _

/-- The vertical side of the edge of two sides. -/
theorem edgeOfSides_verEdge :
    edgeOfSides m h v w ≫ verEdge C m = v ≫ (toLevels C m).app _ :=
  (isPullback_edge C m).lift_snd _ _ _

/-- Edges with the same sides are equal. -/
theorem eq_edgeOfSides {e : K ⟶ (total C m).obj (op ⦋1⦌)}
    (h₁ : e ≫ horEdge C m = h ≫ (toLevels C m).app _)
    (h₂ : e ≫ verEdge C m = v ≫ (toLevels C m).app _) : e = edgeOfSides m h v w :=
  (isPullback_edge C m).hom_ext (h₁.trans (edgeOfSides_horEdge m h v w).symm)
    (h₂.trans (edgeOfSides_verEdge m h v w).symm)

omit h v w in
/-- A vertex of an edge read from a side through it. -/
theorem comp_total_map_vertex {a b : SimplexCategory} {f : a ⟶ ⦋1⦌} {g : b ⟶ ⦋1⦌}
    {hfg : IsBelow f g} (i : Fin 2) (f₀ : ⦋0⦌ ⟶ a) (g₀ : ⦋0⦌ ⟶ b)
    (hf : f₀ ≫ f = SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (hg : g₀ ≫ g = SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
    {e : K ⟶ (total C m).obj (op ⦋1⦌)} {x : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex a b))}
    (he : e ≫ restrict C m f g hfg = x ≫ (toLevels C m).app _) :
    e ≫ (total C m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      (x ≫ (C.obj (m : SegalGamma)).map (pairHom f₀ g₀).op) ≫ pointOfCell C m := by
  have := isIso_restrict_zero C m
  have e₁ : (total C m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫
      restrict C m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _) =
        restrict C m f g hfg ≫ levMap C m f₀ g₀ :=
    (map_restrict _ _ _ (isBelow_point _ _)).trans
      ((restrict_congr ((Category.id_comp _).trans hf.symm)
        ((Category.id_comp _).trans hg.symm) _).trans (restrict_levMap _ _ hfg _ _).symm)
  refine (cancel_mono (restrict C m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _))).1 ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) e₁).trans
    ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) he)))).trans ?_
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pointOfCell_restrict C m)).symm.trans
    (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·)
    ((toLevels C m).naturality (pairHom f₀ g₀).op).symm).trans (Category.assoc _ _ _).symm)

/-- The start of an edge of two sides is the start of the horizontal one. -/
theorem edgeOfSides_start :
    edgeOfSides m h v w ≫ (total C m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      (h ≫ (C.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).op) ≫ pointOfCell C m :=
  comp_total_map_vertex m 0 _ _ (Category.comp_id _) (Category.id_comp _)
    (edgeOfSides_horEdge m h v w)

/-- The end of an edge of two sides is the end of the vertical one. -/
theorem edgeOfSides_end :
    edgeOfSides m h v w ≫ (total C m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      (v ≫ (C.obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op) ≫ pointOfCell C m :=
  comp_total_map_vertex m 1 _ _ (Category.id_comp _) (Category.comp_id _)
    (edgeOfSides_verEdge m h v w)

/-- An edge with two degenerate sides at one cell is degenerate. -/
theorem edgeOfSides_degenerate (p : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋0⦌)))
    (hh : h = p ≫ (C.obj (m : SegalGamma)).map
      (pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)).op)
    (hv : v = p ≫ (C.obj (m : SegalGamma)).map
      (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op) :
    edgeOfSides m h v w =
      (p ≫ pointOfCell C m) ≫ (total C m).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op := by
  subst hh hv
  refine (eq_edgeOfSides m _ _ w ?_ ?_).symm
  all_goals
    refine Eq.trans ?_ ((congrArg (p ≫ ·) ((toLevels C m).naturality _).symm).trans
      (Category.assoc _ _ _).symm)
    refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (congrArg (p ≫ ·) ?_)
    refine Eq.trans ?_ (congrArg (· ≫ _) (pointOfCell_restrict C m))
    rw [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine (map_restrict _ _ _ _).trans (Eq.trans ?_ (restrict_levMap _ _ _ _ _).symm)
    exact restrict_congr (SimplexCategory.isTerminalZero.hom_ext _ _)
      (SimplexCategory.isTerminalZero.hom_ext _ _) _

variable {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

omit h v w in
/-- A side of an edge moves with a map of diagrams. -/
theorem comp_diagramMap_restrict (α : C ⟶ C') {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
    (hfg : IsBelow f g) {e : K ⟶ (diagram C).obj (lineIndex m ⦋1⦌)}
    {x : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex a b))}
    (he : e ≫ restrict C m f g hfg = x ≫ (toLevels C m).app _) :
    (e ≫ (diagramMap α).app (lineIndex m ⦋1⦌)) ≫ restrict C' m f g hfg =
      (x ≫ (α.app (m : SegalGamma)).app _) ≫ (toLevels C' m).app _ := by
  let L := (CosliceTwo.levelEval m a b).map α
  have e₁ : (diagramMap α).app (lineIndex m ⦋1⦌) ≫ restrict C' m f g hfg =
      restrict C m f g hfg ≫ L :=
    (CosliceTwo.restrictNat m f g hfg).naturality α
  have e₂ : (α.app (m : SegalGamma)).app (op (pairIndex a b)) ≫
      (toLevels C' m).app (op (pairIndex a b)) = (toLevels C m).app _ ≫ L :=
    (NatTrans.congr_app (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map α))
      (CobordismLow.Local.Index.mk m (pairIndex a b))).symm
  refine ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) e₁).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L) he)))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) e₂.symm).trans (Category.assoc _ _ _).symm)

/-- Maps of diagrams take edges of two sides to edges of two sides. -/
theorem edgeOfSides_diagramMap (α : C ⟶ C')
    (w' : (h ≫ (α.app (m : SegalGamma)).app _) ≫ (C'.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      (v ≫ (α.app (m : SegalGamma)).app _) ≫ (C'.obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) :
    edgeOfSides m h v w ≫ (diagramMap α).app (lineIndex m ⦋1⦌) =
      edgeOfSides m (h ≫ (α.app (m : SegalGamma)).app _) (v ≫ (α.app (m : SegalGamma)).app _)
        w' := by
  exact eq_edgeOfSides m _ _ w'
    (comp_diagramMap_restrict m α _ _ _ (edgeOfSides_horEdge m h v w))
    (comp_diagramMap_restrict m α _ _ _ (edgeOfSides_verEdge m h v w))

end FusionFieldTheory.Codiagonal
