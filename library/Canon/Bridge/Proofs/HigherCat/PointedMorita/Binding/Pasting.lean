import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.PastingRow
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeInjective

/-!
# Pastings are composite

The bar construction of a folded section at the map to the corners of a pasting is a colimit: on
thin objects it factors through marked chains, which have a terminal object, so it is absolute.

## Main results

* `Canon.FoldGrid.exists_isColimitCylinder_barMap_foldedSection`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon.FoldGrid

open MultiSimplex SplitRow FlaggedChain

variable {k : MultiSimplex 2} {U : LowerSet (∀ i, Fin ((k i).len + 1))}

/-- The cells of the unit cell. -/
noncomputable abbrev unitCells : SegalGamma := (SegalGamma.ofSimplices 2).obj (op (one 2))

/-- The one cell of the unit cell. -/
noncomputable def unitCellIndex : Fin unitCells.card :=
  finPiFinEquiv fun _ ↦ (⟨0, Nat.one_pos⟩ : Fin 1)

/-- All points to the cell of the unit cell. -/
noncomputable def toUnitCell (X : FoldGrid) : count.obj X ⟶ unitCells :=
  ⟨fun _ ↦ some unitCellIndex⟩

/-- Rows of marked chains go to the unit cell, naturally. -/
noncomputable def axisToUnit (d : Fin 2) :
    axisGrid d ⋙ count ⟶ (Functor.const FlaggedChain).obj unitCells where
  app e := toUnitCell ((axisGrid d).obj e)
  naturality e e' f := by
    refine (SegalGamma.Hom.ext (funext fun i ↦ ?_)).trans
      (Category.comp_id (toUnitCell ((axisGrid d).obj e))).symm
    show ((pointMap ((axisGrid d).map f) (((axisGrid d).obj e).index.symm i)).map
        ((axisGrid d).obj e').index).bind (fun _ ↦ some unitCellIndex) = some unitCellIndex
    rcases h : pointMap ((axisGrid d).map f) (((axisGrid d).obj e).index.symm i) with - | w
    · exact nomatch (pointMap_eq_none_iff _ _).1 h
    · rfl

/-- The points over a map into `k` go to the unit cell by the folding and the end points. -/
theorem foldEdges_comp_endsTransform (W : (ActiveOver k)ᵒᵖ) :
    (foldEdges U).app ((wideSubcategoryInclusion (activeOver k)).op.obj W) ≫
      (SegalGamma.ofSimplices 2).map ((endsTransform k).app W) = toUnitCell _ := by
  refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
  show (some _).bind _ = some unitCellIndex
  rw [Option.bind_some]
  refine (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 fun j ↦ ?_
  refine ⟨le_of_eq_of_le ?_ (Nat.zero_le _), ?_⟩
  · have h0 : (finPiFinEquiv.symm unitCellIndex j).castSucc = (0 : Fin 2) :=
      congrArg Fin.castSucc (Subsingleton.elim (α := Fin 1) _ 0)
    exact congrArg Fin.val (congrArg
      ((endsMap W.unop.obj.left) j).toOrderHom h0)
  · have h1 : (finPiFinEquiv.symm unitCellIndex j).succ = (1 : Fin 2) :=
      congrArg Fin.succ (Subsingleton.elim (α := Fin 1) _ 0)
    exact lt_of_lt_of_le (Fin.isLt _) (le_of_eq (congrArg Fin.val (congrArg
      ((endsMap W.unop.obj.left) j).toOrderHom h1)).symm)

variable {S : SymmetricMonoidalQuasicategory.{u}} (A : NerveSection (nerveMap count) S.diagram)

theorem map_map_app {P Q R : SegalGamma} (f : P ⟶ Q) (g : Q ⟶ R) {m : SimplexCategoryᵒᵖ}
    (x : (S.diagram.obj P).obj m) :
    (S.diagram.map g).app m ((S.diagram.map f).app m x) = (S.diagram.map (f ≫ g)).app m x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp f g) m) x).symm

/-- Values of a section over folded grids pushed to the unit cell. -/
theorem map_toUnitCell_congr {m : SimplexCategoryᵒᵖ}
    {c c' : (CategoryTheory.nerve FoldGrid).obj m} (h : c = c') :
    (S.diagram.map (toUnitCell c.right)).app m (A.app c) =
      (S.diagram.map (toUnitCell c'.right)).app m (A.app c') := by
  subst h
  rfl

/-- The value at the unit cell of the rows of marked chains. -/
noncomputable def axisValues (d : Fin 2) :
    SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve FlaggedChain) ⟶
      ((S.gridDiagram 2).obj (SegalGamma.mk 1)).obj (op (one 2)) :=
  NerveSection.pushforwardNerve (G := axisGrid d ⋙ count)
    (A.pullback (nerveMap (axisGrid d))) (axisToUnit d) ≫
    (inv (S.oneLabel 2)).app (op (one 2))

/-- The push of a folded section along the active maps, at the unit cell. -/
theorem activePush_foldedSection {m : SimplexCategoryᵒᵖ}
    (W : ComposableArrows (ActiveOver k)ᵒᵖ m.unop.len) :
    (foldedSection U A).activePush.app m ⟨W⟩ =
      ((inv (S.oneLabel 2)).app (op (one 2))).app m ((S.diagram.map (toUnitCell _)).app m
        (A.app (W ⋙ (wideSubcategoryInclusion (activeOver k)).op ⋙ ofLower U))) := by
  show (((S.gridDiagram 2).obj (SegalGamma.mk 1)).map ((endsTransform k).app W.right)).app m
    (((inv (S.oneLabel 2)).app _).app m ((S.diagram.map ((foldEdges U).app _)).app m
      (A.app (W ⋙ (wideSubcategoryInclusion (activeOver k)).op ⋙ ofLower U)))) = _
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((inv (S.oneLabel 2)).naturality ((endsTransform k).app W.right)) m) _).symm.trans ?_
  exact congrArg (((inv (S.oneLabel 2)).app (op (one 2))).app m) ((map_map_app _ _ _).trans
    (congrArg (fun γ ↦ (S.diagram.map γ).app m
      (A.app (W ⋙ (wideSubcategoryInclusion (activeOver k)).op ⋙ ofLower U)))
      (foldEdges_comp_endsTransform (U := U) W.right)))

/-- The value of the rows at a chain. -/
theorem axisValues_app {d : Fin 2} {m : SimplexCategoryᵒᵖ}
    (y : ComposableArrows FlaggedChain m.unop.len) :
    (axisValues A d).app m ⟨y⟩ = ((inv (S.oneLabel 2)).app (op (one 2))).app m
      ((S.diagram.map (toUnitCell _)).app m (A.app (y ⋙ axisGrid d))) :=
  rfl

/-- Where the folded grids are rows the pushed folded section is the value of the rows. -/
theorem activePush_eq_axisValues {d : Fin 2} {m : SimplexCategoryᵒᵖ}
    (W : ComposableArrows (ActiveOver k)ᵒᵖ m.unop.len)
    (y : ComposableArrows FlaggedChain m.unop.len)
    (h : W ⋙ (wideSubcategoryInclusion (activeOver k)).op ⋙ ofLower U = y ⋙ axisGrid d) :
    (foldedSection U A).activePush.app m ⟨W⟩ = (axisValues A d).app m ⟨y⟩ :=
  (activePush_foldedSection (U := U) A W).trans
    ((congrArg (((inv (S.oneLabel 2)).app (op (one 2))).app m) (map_toUnitCell_congr A h)).trans
      (axisValues_app A y).symm)

variable {φ : one 2 ⟶ k} {d d' : Fin 2} (hne : d' ≠ d)
  (hd : ((φ d).toOrderHom 1 : ℕ) = ((φ d).toOrderHom 0 : ℕ) + 2)
  (hd' : ((φ d').toOrderHom 1 : ℕ) ≤ ((φ d').toOrderHom 0 : ℕ) + 1)
  (hlow : ∀ v : ∀ i, Fin ((k i).len + 1), v d' = (φ d').toOrderHom 0 →
    start φ d ≤ (v d : ℕ) → (v d : ℕ) ≤ start φ d + 2 → (v ∈ U ↔ (v d : ℕ) ≤ start φ d + 1))
  (hhigh : ∀ v : ∀ i, Fin ((k i).len + 1), v d' = (φ d').toOrderHom 1 →
    start φ d ≤ (v d : ℕ) → (v d : ℕ) ≤ start φ d + 2 → (v ∈ U ↔ (v d : ℕ) ≤ start φ d))

include hne hd hlow hhigh in
/-- On thin objects the bar construction of a folded section is the cone of the rows at the
chain with one element. -/
theorem cylinderMap_thinCylinder_foldedSection :
    (foldedSection U A).cylinderMap (thinCylinder φ d) =
      nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map
        (nerveMap (terminalCone (thinInclusion φ d ⋙ toFlagged hd) isTerminalPoint)) ≫
        axisValues A d := by
  rw [NerveSection.cylinderMap_eq]
  refine congrArg (nerveCylinder _ ≫ ·) (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
    fun x ↦ ?_)
  obtain ⟨x⟩ := x
  exact activePush_eq_axisValues A (x ⋙ thinCylinder φ d)
    (x ⋙ terminalCone (thinInclusion φ d ⋙ toFlagged hd) isTerminalPoint)
    (congrArg (Functor.comp x) (barCylinder_comp_ofLower hne hd hlow hhigh))

include hne hd hd' hlow hhigh in
/-- **The bar construction of a folded section at the corners of a pasting is a colimit.** -/
theorem exists_isColimitCylinder_barMap_foldedSection :
    ∃ z, SSet.IsColimitCylinder (barMap (foldedSection U A) φ) z := by
  have : SSet.Quasicategory (((S.gridDiagram 2).obj (SegalGamma.mk 1)).obj (op (one 2))) :=
    S.isQuasicategory _
  have hφ : ∀ i, i ≠ d → ((φ i).toOrderHom 1 : ℕ) ≤ ((φ i).toOrderHom 0 : ℕ) + 1 :=
    fun i hi ↦ by rwa [(eq_or_eq hne i).resolve_left hi]
  let z₀ := (foldedSection U A).activePush.app (op ⦋0⦌)
    ⟨ComposableArrows.mk₀ (op (⟨Over.mk φ⟩ : ActiveOver k))⟩
  have hk : SSet.ι₁ ≫ barMap (foldedSection U A) φ = SSet.const z₀ := by
    rw [← cylinderMap_barCylinder, (foldedSection U A).ι₁_cylinderMap (barCylinder φ)
      (op ⟨Over.mk φ⟩) fun _ ↦ rfl]
  have hpre := SSet.IsColimitCylinder.precomp_iff hk
    (SSet.uliftFunctor.{u, 0}.map (nerveMap (thinInclusion φ d)))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _
      (isWeakEquivalence_structuredArrow_thinInclusion hφ) H H'
  rw [← cylinderMap_barCylinder, NerveSection.whiskerRight_cylinderMap,
    cylinderMap_thinCylinder_foldedSection A hne hd hlow hhigh] at hpre
  refine ⟨z₀, hpre.1 ?_⟩
  have hz : z₀ = (axisValues A d).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ FlaggedChain.point⟩ := by
    exact activePush_eq_axisValues A (m := op ⦋0⦌)
      (ComposableArrows.mk₀ (op (⟨Over.mk φ⟩ : ActiveOver k)))
      (ComposableArrows.mk₀ FlaggedChain.point)
      (ComposableArrows.ext₀ (lowerGrid_eq_point hne hd hlow hhigh))
  rw [hz]
  exact isColimitCylinder_terminalCone (thinInclusion φ d ⋙ toFlagged hd)
    (isWeakEquivalence_structuredArrow_toFlagged hφ hd) isTerminalPoint (axisValues A d)

end Canon.FoldGrid
