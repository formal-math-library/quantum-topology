import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsObjects
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisationBase
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.VerticalArrows
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.Suspension

/-!
# The first row of the two-level lax coslice

Over the grid without steps both pins of the levels are redundant, so a simplex of the
undercategory of the first two directions of the target lifts to the levels by constant paths,
and from there to the total space at a point. The first row of the two-level lax coslice is thus
the undercategory of the truncation.

## Main definitions

* `FusionFieldTheory.CosliceTwo.firstRow Z`: the undercategory of the truncation in the first row.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_firstRow`
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (colLevels colCollapse rowPlace)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

/-- The zero grid at every length. -/
abbrev zeroGrid : SimplicialObject (NUpleSimplicialSpace.{0} 2) ⥤ SimplicialObject SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op (zeroIndex 2)))

/-- The levels of simplicial objects at the zero grid. -/
abbrev zeroLevels : SimplicialObject (NUpleSimplicialSpace.{0} 2) × SimplexCategoryᵒᵖ ⥤
    (SimplicialObject (NUpleSimplicialSpace.{0} 2) × SimplexCategoryᵒᵖ) ×
      (Fin 2 → SimplexCategory)ᵒᵖ :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (op (zeroIndex 2)))

/-- The pins of the objects at the zero grid. -/
abbrev zeroPins :=
  Functor.whiskerLeft zeroLevels (Functor.uncurry.map (Functor.uncurry.map
    (Functor.whiskerLeft ((evaluation SimplexCategoryᵒᵖ _).obj (op ⦋0⦌))
      (Functor.whiskerRight (zeroDegeneracies.{0} 2) (vertexPowers 2)))))

/-- The pins of the objects at the zero grid are invertible. -/
theorem isIso_zeroPins : IsIso zeroPins := by
  have : ∀ p, IsIso (zeroPins.app p) := fun p ↦ by
    change IsIso ((vertexPower.obj p.2).map
      ((p.1.obj (op ⦋0⦌)).map (toZero (zeroIndex 2)).op))
    rw [hom_zeroIndex_ext (toZero (zeroIndex 2)) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The vertices at the zero grid pin the objects. -/
def zeroVertices :=
  have := isIso_zeroPins
  Functor.whiskerLeft zeroLevels (Functor.uncurry.map (Functor.uncurry.map (vertexMaps.{0} 2))) ≫
    inv zeroPins

/-- The objects at the zero grid are pinned by their own vertices. -/
theorem zeroVertices_spec : 𝟙 _ ≫ Functor.whiskerLeft zeroLevels
      (Functor.uncurry.map (Functor.uncurry.map (vertexMaps.{0} 2))) = zeroVertices ≫ zeroPins := by
  have := isIso_zeroPins
  rw [zeroVertices, Category.assoc, IsIso.inv_hom_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- At the zero grid the pin of the objects has a section by constant paths. -/
def pinObjects : zeroGrid ⟶ restrictObjects 2 ⋙ zeroGrid where
  app S :=
    { app := fun a ↦ (hoPullbackFunctor.lift zeroVertices_spec).app (S, a)
      naturality := fun a a' u ↦
        (congrArg (· ≫ _) (by
          simp [zeroGrid, zeroLevels, Functor.uncurry])).trans
          ((hoPullbackFunctor.lift zeroVertices_spec).naturality
            (X := (S, a)) (Y := (S, a')) (𝟙 S, u)) }
  naturality S S' f :=
    NatTrans.ext (funext fun a ↦
      (congrArg (· ≫ _) (by
        simp [zeroGrid, zeroLevels, Functor.uncurry])).trans
        ((hoPullbackFunctor.lift zeroVertices_spec).naturality
          (X := (S, a)) (Y := (S', a)) (f, 𝟙 a)))

/-- The collapse of the zero grid is invertible. -/
theorem isIso_colCollapse_zeroIndex : IsIso (colCollapse.app (zeroIndex 2)) :=
  (isIso_pi_iff _).2 fun i ↦ by
    have h : colLevels.obj (zeroIndex 2) i = ⦋0⦌ := by fin_cases i <;> rfl
    exact ⟨eqToHom h, Subsingleton.elim (α := zeroIndex 2 i ⟶ ⦋0⦌) _ _, by
      have : Subsingleton (colLevels.obj (zeroIndex 2) i ⟶ colLevels.obj (zeroIndex 2) i) := by
        rw [h]; infer_instance
      exact Subsingleton.elim _ _⟩

/-- The labels and lengths, at the zero grid. -/
abbrev zeroCells :
    SegalGamma × SimplexCategoryᵒᵖ ⥤
      (SegalGamma × SimplexCategoryᵒᵖ) × (Fin 2 → SimplexCategory)ᵒᵖ :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (op (zeroIndex 2)))

/-- The pins of the base at the zero grid are invertible. -/
theorem isIso_strictBase_zeroCells :
    IsIso (Functor.whiskerLeft zeroCells ((byLength ⋙ asCells).map (strictBase Z))) := by
  have := isIso_colCollapse_zeroIndex
  have : ∀ p, IsIso ((Functor.whiskerLeft zeroCells
      ((byLength ⋙ asCells).map (strictBase Z))).app p) := fun p ↦ by
    change IsIso ((((gridBase Z).map (colCollapse.app (zeroIndex 2)).op).app p.1).app
      (op (Codiagonal.lineFunctor.obj p.2.unop)))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The bases at the zero grid, from the undercategories. -/
def zeroBase :=
  have := isIso_strictBase_zeroCells Z
  Functor.whiskerLeft zeroCells ((byLength ⋙ asCells).map (gridProj Z)) ≫
    inv (Functor.whiskerLeft zeroCells ((byLength ⋙ asCells).map (strictBase Z)))

/-- The undercategories at the zero grid lie over their bases. -/
theorem zeroBase_spec : 𝟙 _ ≫ Functor.whiskerLeft zeroCells
      ((byLength ⋙ asCells).map (gridProj Z)) =
    zeroBase Z ≫ Functor.whiskerLeft zeroCells ((byLength ⋙ asCells).map (strictBase Z)) := by
  have := isIso_strictBase_zeroCells Z
  rw [zeroBase, Category.assoc, IsIso.inv_hom_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- At the zero grid the pin of the base has a section by constant paths. -/
def pinBase : byLength.obj (gridUnder Z) ⋙ zeroGrid ⟶ basePinned Z ⋙ zeroGrid where
  app r :=
    { app := fun a ↦ (hoPullbackFunctor.lift (zeroBase_spec Z)).app (r, a)
      naturality := fun a a' u ↦
        (congrArg (· ≫ _) (by
          simp [zeroGrid, zeroCells, asCells, Functor.uncurry])).trans
          ((hoPullbackFunctor.lift (zeroBase_spec Z)).naturality
            (X := (r, a)) (Y := (r, a')) (𝟙 r, u)) }
  naturality r r' f :=
    NatTrans.ext (funext fun a ↦
      (congrArg (· ≫ _) (by
        simp [zeroGrid, zeroCells, asCells, Functor.uncurry])).trans
        ((hoPullbackFunctor.lift (zeroBase_spec Z)).naturality
          (X := (r, a)) (Y := (r', a)) (f, 𝟙 a)))

/-- A simplicial space as a functor of one index. -/
abbrev lineEntry : SimplicialObject SSet.{0} ⥤ NUpleSimplicialSpace.{0} 1 :=
  (Functor.whiskeringLeft _ _ _).obj (Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op

/-- A diagram over grids at the grid without steps, by the length of the chains. -/
def zeroLengthIso (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)) :
    G.obj (op (zeroIndex 2)) ≅ (byLength.obj G ⋙ zeroGrid) ⋙ lineEntry :=
  NatIso.ofComponents
    (fun r ↦ NatIso.ofComponents
      (fun k ↦ ((G.obj (op (zeroIndex 2))).obj r).mapIso
        (X := k) (Y := op (Codiagonal.lineFunctor.obj (k.unop 0)))
        (Iso.op (Codiagonal.lineIso.app k.unop)).symm)
      fun {k k'} u ↦ by
        simp [byLength]
        let X := (G.obj (op (zeroIndex 2))).obj r
        exact (X.map_comp u (Codiagonal.lineIso.app k'.unop).inv.op).symm.trans
          ((congrArg X.map (Quiver.Hom.unop_inj
            (Codiagonal.lineIso.inv.naturality u.unop).symm)).trans
              (X.map_comp (Codiagonal.lineIso.app k.unop).inv.op _)))
    fun {r r'} f ↦ by
      refine NatTrans.ext (funext fun k ↦ ?_)
      simp [byLength]
      exact (((G.obj (op (zeroIndex 2))).map f).naturality
        (Codiagonal.lineIso.app k.unop).inv.op).symm

/-- The index of the line at a point. -/
abbrev pointLine (r : SegalGamma) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ :=
  (r, op (Codiagonal.lineFunctor.obj ⦋0⦌))

/-- Restriction to the point is natural in the functor and in the label. -/
theorem ofSquaresDiagram_point {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : A ⟶ B)
    {r r' : SegalGamma} (f : r ⟶ r') (g : (pointLine r).2 ⟶ (pointLine r').2) :
    ((α.app r).app (op (zeroIndex 2)) ≫ (B.map f).app (op (zeroIndex 2))) ≫
        (Codiagonal.ofSquaresDiagram B).app (pointLine r') =
      (Codiagonal.ofSquaresDiagram A).app (pointLine r) ≫
        (Codiagonal.diagramMap α).app (pointLine r) ≫
          (Codiagonal.diagram B).map (X := pointLine r) (Y := pointLine r') (f, g) := by
  have hα : (α.app r).app (op (zeroIndex 2)) ≫
      (Codiagonal.ofSquaresDiagram B).app (pointLine r) =
        (Codiagonal.ofSquaresDiagram A).app (pointLine r) ≫
          (Codiagonal.diagramMap α).app (pointLine r) :=
    (congrArg (fun t ↦ (t.app r).app (pointLine r).2) (Codiagonal.ofSquares_map α)).symm
  let v : pointLine r ⟶ pointLine r' := (f, g)
  have hid : (Codiagonal.planeFunctor.map v).2 = 𝟙 (op (zeroIndex 2)) :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  have hf : (B.map f).app (op (zeroIndex 2)) = (Codiagonal.squaresDiagram B).map v :=
    ((congrArg ((B.map f).app (op (zeroIndex 2)) ≫ ·)
      (((congrArg (B.obj r').map hid).trans ((B.obj r').map_id _)))).trans
        (Category.comp_id _)).symm
  rw [hf]
  exact (Category.assoc _ _ _).trans ((congrArg ((α.app r).app (op (zeroIndex 2)) ≫ ·)
    ((Codiagonal.ofSquaresDiagram B).naturality v)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hα).trans (Category.assoc _ _ _))))

/-- A cell over the grid without steps, in the total space at a point. -/
def pointUnit (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) :
    (T.flip ⋙ zeroGrid) ⋙ lineEntry ⟶
      familyObj T ⋙ (Functor.whiskeringLeft _ _ _).obj rowPlace.op where
  app r :=
    { app := fun k ↦ (Codiagonal.ofSquaresDiagram (T.obj (op (k.unop 0)))).app
        (r, op (Codiagonal.lineFunctor.obj ⦋0⦌))
      naturality := fun k k' u ↦ by
        simp [familyObj, entries, diagramFunctor]
        have h := ofSquaresDiagram_point (T.map (u.unop 0).op) (𝟙 r)
          (Codiagonal.lineFunctor.map (𝟙 (⦋0⦌ : SimplexCategory))).op
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at h
        exact h }
  naturality r r' f := by
    refine NatTrans.ext (funext fun k ↦ ?_)
    simp [familyObj, entries, diagramFunctor]
    have h := ofSquaresDiagram_point (T.map (𝟙 (op (k.unop 0)))) f
      (Codiagonal.lineFunctor.map (𝟙 (⦋0⦌ : SimplexCategory))).op
    rw [T.map_id, NatTrans.id_app, NatTrans.id_app, Category.id_comp, ← T.map_id] at h
    exact h

/-- The sections of both pins over the grid without steps. -/
def zeroPinned : byLength.obj (gridUnder Z) ⋙ zeroGrid ⟶ (levels Z).flip ⋙ zeroGrid :=
  pinBase Z ≫ Functor.whiskerLeft (basePinned Z) pinObjects

/-- **The undercategory of the truncation in the first row.** -/
def firstRow : Codiagonal.obj (Codiagonal.decalage (firstTwo.obj Z)) ⟶
    familyObj (levels Z) ⋙ (Functor.whiskeringLeft _ _ _).obj rowPlace.op :=
  Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom ≫ (zeroLengthIso (gridUnder Z)).hom ≫
    Functor.whiskerRight (zeroPinned Z) lineEntry ≫ pointUnit (levels Z)

/-- The cells over the grid without steps are those of the total space at a point. -/
theorem isWeakEquivalence_pointUnit
    (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (r : ℕ)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((pointUnit T).app (r : SegalGamma)).app k) := by
  let C := T.obj (op (k.unop 0))
  have := Codiagonal.isIso_restrict_zero C r
  refine (isWeakEquivalence_of_isIso (Codiagonal.restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _))).of_comp_right ?_
  have hp : IsIso (Codiagonal.planeHom (𝟙 (⦋0⦌ : SimplexCategory)) (𝟙 ⦋0⦌)) :=
    (isIso_pi_iff _).2 fun i ↦ by fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))
  exact (Codiagonal.ofSquares_restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)) ▸
    ((@isWeakEquivalence_of_isIso _ _ _ (Functor.map_isIso (C.obj (r : SegalGamma)) _)).comp
      (Codiagonal.isWeakEquivalence_toLevels C r _))

/-- The section of the pin of the base is a weak equivalence. -/
theorem isWeakEquivalence_pinBase (r : SegalGamma) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((pinBase Z).app r).app n) := by
  have := isIso_strictBase_zeroCells Z
  change IsWeakEquivalence ((hoPullbackFunctor.lift (zeroBase_spec Z)).app (r, n))
  have e : (hoPullbackFunctor.lift (zeroBase_spec Z)).app (r, n) ≫
      (hoPullbackFunctor.fst _ _).app (r, n) = 𝟙 _ :=
    hoPullback.lift_fst (congrArg (fun t ↦ t.app (r, n)) (zeroBase_spec Z))
  exact (isWeakEquivalence_hoPullback_fst_of_isIso _ _).of_comp_right
    (e.symm ▸ isWeakEquivalence_id _)

/-- The section of the pin of the objects is a weak equivalence. -/
theorem isWeakEquivalence_pinObjects (S : SimplicialObject (NUpleSimplicialSpace.{0} 2))
    (n : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((pinObjects.app S).app n) := by
  have := isIso_zeroPins
  change IsWeakEquivalence ((hoPullbackFunctor.lift zeroVertices_spec).app (S, n))
  have e : (hoPullbackFunctor.lift zeroVertices_spec).app (S, n) ≫
      (hoPullbackFunctor.fst _ _).app (S, n) = 𝟙 _ :=
    hoPullback.lift_fst (congrArg (fun t ↦ t.app (S, n)) zeroVertices_spec)
  exact (isWeakEquivalence_hoPullback_fst_of_isIso _ _).of_comp_right
    (e.symm ▸ isWeakEquivalence_id _)

/-- The sections of both pins are weak equivalences. -/
theorem isWeakEquivalence_zeroPinned (r : SegalGamma) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((zeroPinned Z).app r).app n) :=
  (isWeakEquivalence_pinBase Z r n).comp
    (isWeakEquivalence_pinObjects ((basePinned Z).obj r) n)

/-- **The first row is the undercategory of the truncation.** -/
theorem isWeakEquivalence_firstRow (r : ℕ) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((firstRow Z).app (r : SegalGamma)).app k) :=
  (@isWeakEquivalence_of_isIso _ _ _ (((Codiagonal.underFunctor.mapIso (gridPowerZeroIso Z)).app
    (r : SegalGamma)).app k).isIso_hom).comp ((isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_zeroPinned Z _ _).comp (isWeakEquivalence_pointUnit _ r k)))

end FusionFieldTheory.CosliceTwo
