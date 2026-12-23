import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictSection
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictEdges

/-!
# Lifting strict cells along the projection to the strict base

An edge of the levels is determined along the end of a strict grid by that end and by its edge of
the strict base: the strict line of the levels moves over the strict line of the base.

## Main results

* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_strictLine_δ_zero`,
  `isWeakEquivalence_strictLift`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Codiagonal (colLevels pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Restriction to the horizontal edge, naturally in the target. -/
abbrev horizontalNat (m : ℕ) : totalEval m ⦋1⦌ ⟶ levelEval m ⦋1⦌ ⦋0⦌ :=
  restrictNat m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Codiagonal.isBelow_const_zero _ _)

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The edges of the bases over the strict grids, read horizontally. -/
def baseEdgeMap : ((baseLevels Z).obj (op ⦋1⦌)).obj (m : SegalGamma) ⟶ baseEdges Z m where
  app q := (horizontalNat m).app (rowsConstant.obj ((gridPower Z).obj (colLevels.op.obj q)))
  naturality _ _ u := (horizontalNat m).naturality
    (rowsConstant.map ((gridPower Z).map (colLevels.op.map u)))

variable {m}

/-- In an extension by columns an edge is its horizontal edge. -/
theorem isWeakEquivalence_horEdge_constantColumns {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hB : IsSymmetricMonoidal B) :
    IsWeakEquivalence (Codiagonal.horEdge (Codiagonal.constantColumns B) m) := by
  have hC := Codiagonal.isTarget_constantColumns hB
  have := Codiagonal.kanComplex_level (r := m) hC (op (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌))
  have := Codiagonal.kanComplex_level (r := m) hC (op (Codiagonal.pairIndex ⦋0⦌ ⦋1⦌))
  have := Codiagonal.kanComplex_level (r := m) hC (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))
  have := Codiagonal.kanComplex_obj hC ((m : SegalGamma), op (Codiagonal.lineFunctor.obj ⦋1⦌))
  have hv : IsWeakEquivalence (Codiagonal.levMap (Codiagonal.constantColumns B) m (𝟙 ⦋0⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) := by
    refine IsWeakEquivalence.of_comp_left
      (Codiagonal.isWeakEquivalence_toLevels (Codiagonal.constantColumns B) m _) ?_
    have hi : IsWeakEquivalence (((Codiagonal.constantColumns B).obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) := by
      have : IsIso ((initFunctor 1).map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) :=
        (isIso_pi_iff _).2 fun i ↦ by fin_cases i; exact inferInstanceAs (IsIso (𝟙 _))
      exact @isWeakEquivalence_of_isIso _ _
        ((B.obj (m : SegalGamma)).map ((initFunctor 1).map (pairHom _ _)).op) inferInstance
    refine (congrArg IsWeakEquivalence ((Codiagonal.toLevels (Codiagonal.constantColumns B)
      m).naturality _)).mp ?_
    exact hi.comp (Codiagonal.isWeakEquivalence_toLevels _ m _)
  have h := (isHomotopyPullback_edge (m := m) hC).isWeakEquivalence_lift.comp
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence
      (f := Codiagonal.levMap (Codiagonal.constantColumns B) m
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) hv)
  rwa [hoPullback.lift_fst] at h

variable {Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- Reading the edges of the strict base horizontally is a weak equivalence. -/
theorem isWeakEquivalence_baseEdgeMap (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((baseEdgeMap Z m).app q) :=
  isWeakEquivalence_horEdge_constantColumns
    (isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' (colLevels.op.obj q)))

omit hZ hZ' in
/-- The first factor of read pins is the first factor. -/
theorem pinsMap_fst {X S M : NUpleSimplicialSpace.{0} 2} (ends : X ⟶ S ⋙ vertexPower.obj (op ⦋1⦌))
    (φ : S ⟶ M) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (pinsMap ends φ).app q ≫ hoPullback.fst
        ((ends ≫ Functor.whiskerRight φ (vertexPower.obj (op ⦋1⦌))).app q)
        ((Functor.whiskerRight ((zeroDegeneracies 2).app M) (vertexPower.obj (op ⦋1⦌))).app q) =
      hoPullback.fst (ends.app q) ((Functor.whiskerRight ((zeroDegeneracies 2).app S)
        (vertexPower.obj (op ⦋1⦌))).app q) := by
  delta pinsMap
  exact (NatTrans.congr_app (hoPullbackFunctor.map_fst ..) q).trans (Category.comp_id _)

/-- A pinned map followed by the projection to the strict base. -/
theorem pinnedMap_snd {E E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}} (τ : E ⟶ E')
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (pinnedMap Z τ).app q ≫ hoPullback.snd ((projValue Z E').app q) ((strictValue Z E').app q) =
      hoPullback.snd ((projValue Z E).app q) ((strictValue Z E).app q) ≫
        (Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant τ)).app q :=
  hoPullback.map_snd _ _ _ (NatTrans.congr_app (projValue_naturality Z τ) q)
    (NatTrans.congr_app (strictValue_naturality Z τ) q)

/-- The pinned horizontal edge of a pinned edge is that of the edge. -/
theorem edgeHor_fst (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (edgeHor Z m).app q ≫ hoPullback.fst ((pinnedVertex Z m 0).app q) ((zeroPin Z m).app q) =
      hoPullback.fst ((endValues Z m).app q) ((Functor.whiskerRight (zeroPin Z m)
        (vertexPower.obj (op ⦋1⦌))).app q) ≫
          (basePinnedIso Z m ⦋1⦌).hom.app q ≫ (pinnedHor Z m).app q :=
  hoPullback.map_fst _ _ _ (NatTrans.congr_app (endValues_zero Z m) q) (vertexPower.map_π _ 0)

/-- Two maps over a chain of projections. -/
theorem comp_chain {C : Type*} [Category C] {A B D E F G K W : C} {a : A ⟶ B} {e : B ⟶ D}
    {f₂ : D ⟶ E} {f₁ : B ⟶ F} {ι : A ⟶ F} {i : F ⟶ G} {p : G ⟶ E} {s : E ⟶ K} {s' : G ⟶ W}
    {b : W ⟶ K} (h₁ : a ≫ f₁ = ι) (h₂ : e ≫ f₂ = f₁ ≫ i ≫ p) (h₃ : p ≫ s = s' ≫ b) :
    (a ≫ e) ≫ f₂ ≫ s = ι ≫ i ≫ s' ≫ b := by
  rw [← h₁, ← h₃, Category.assoc, Category.assoc, reassoc_of% h₂]

/-- Reading the pins keeps the step in the first direction. -/
theorem levelIso_pinsMap_fst (S : SimplicialObject (NUpleSimplicialSpace.{0} 2))
    {M : NUpleSimplicialSpace.{0} 2} (φ : S.obj (op ⦋0⦌) ⟶ M)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((restrictObjectsLevelIso S (op ⦋1⦌)).hom ≫
        pinsMap (((vertexMaps 2).app S).app (op ⦋1⦌)) φ).app q ≫
      hoPullback.fst ((((vertexMaps 2).app S).app (op ⦋1⦌) ≫
          Functor.whiskerRight φ (vertexPower.obj (op ⦋1⦌))).app q)
        ((Functor.whiskerRight ((zeroDegeneracies 2).app M) (vertexPower.obj (op ⦋1⦌))).app q) =
      (((restrictObjectsι 2).app S).app (op ⦋1⦌)).app q := by
  rw [restrictObjectsι_app_app_app]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pinsMap_fst _ φ q)).trans (Category.id_comp _))

/-- An edge of the levels with pins read in the objects is the edge. -/
theorem levelsEdgePinned_fst (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (levelsEdgePinned Z m).app q ≫ hoPullback.fst ((endValues Z m).app q)
        ((Functor.whiskerRight (zeroPin Z m) (vertexPower.obj (op ⦋1⦌))).app q) =
      (((restrictObjectsι 2).app ((basePinned Z).obj (m : SegalGamma))).app (op ⦋1⦌)).app q :=
  levelIso_pinsMap_fst ((basePinned Z).obj (m : SegalGamma)) (objectValue Z m) q

/-- The edge of the strict base of an edge of the levels is that of its pinned horizontal
edge. -/
theorem toPinnedHor_baseEdge (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma)).app q ≫ (baseEdgeMap Z m).app q =
      (toPinnedHor Z m).app q ≫ hoPullback.fst ((pinnedVertex Z m 0).app q)
        ((zeroPin Z m).app q) ≫ pinnedBaseEdge Z m q :=
  ((congrArg (· ≫ (baseEdgeMap Z m).app q) (toBase_app_app_app Z m (op ⦋1⦌) q)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))).trans
    (comp_chain (levelsEdgePinned_fst q) (edgeHor_fst q)
      (pinnedMap_snd (restrictNat m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        (Codiagonal.isBelow_const_zero _ _)) q)).symm

/-- The collapse is invertible over the grids of the strict line. -/
theorem isIso_colCollapse_pairIndex_zero (s : SimplexCategory) :
    IsIso (Codiagonal.colCollapse.app (Codiagonal.pairIndex ⦋0⦌ s)) :=
  (isIso_pi_iff _).2 fun j ↦ by
    fin_cases j
    · change IsIso (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
      rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
      infer_instance
    · exact inferInstanceAs (IsIso (𝟙 _))

omit hZ hZ' in
/-- A square of pinned products is one of the functor of pinned products. -/
theorem isHomotopyPullback_pinFunctor_map {P M : NUpleSimplicialSpace.{0} 2} {N : SSet.{0}}
    (f : P ⟶ M) (z : (Functor.const _).obj N ⟶ M) {q q' : (Fin 2 → SimplexCategory)ᵒᵖ}
    (u : q ⟶ q') {B B' : SSet.{0}} {b : hoPullback (f.app q) (z.app q) ⟶ B}
    {b' : hoPullback (f.app q') (z.app q') ⟶ B'} {g : B ⟶ B'}
    {w₁ : f.app q ≫ M.map u = P.map u ≫ f.app q'} {w₂ : z.app q ≫ M.map u = 𝟙 N ≫ z.app q'}
    (h : IsHomotopyPullback (hoPullback.map (f := f.app q) (g := z.app q) (f' := f.app q')
      (g' := z.app q') (P.map u) (𝟙 N) (M.map u) w₁ w₂) b b' g) :
    IsHomotopyPullback ((hoPullbackFunctor f z).map u) b b' g :=
  h

include hZ hZ' in
/-- The bases over the strict grids are Kan complexes at length one. -/
theorem kanComplex_baseLevels_one (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((((baseLevels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).obj q) :=
  Codiagonal.kanComplex_obj (Codiagonal.isTarget_constantColumns
    (isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' (colLevels.op.obj q))))
    ((m : SegalGamma), op (Codiagonal.lineFunctor.obj ⦋1⦌))

include hZ hZ' in
/-- Along a map of grids where the strict base is all of the base, the edges of the levels move
with their edges of the strict base if they move with their pinned horizontal edges. -/
theorem isHomotopyPullback_toBase_map {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q')
    [IsIso (Codiagonal.colCollapse.app q.unop)] [IsIso (Codiagonal.colCollapse.app q'.unop)]
    (h : IsHomotopyPullback ((((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).map u)
      ((toPinnedHor Z m).app q) ((toPinnedHor Z m).app q') ((horPinned Z m).map u)) :
    IsHomotopyPullback ((((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).map u)
      ((((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma)).app q)
      ((((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma)).app q')
      ((((baseLevels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).map u) := by
  have kN : SSet.KanComplex ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj
      (op (zeroIndex 2))) := kanComplex_gridDecalage hZ hZ' _ _ _
  have := kanComplex_levels_one (m := m) hZ hZ' q'
  have := kanComplex_horPinned (m := m) hZ hZ' q
  have := kanComplex_horPinned (m := m) hZ hZ' q'
  have kE : ∀ x, SSet.KanComplex ((baseEdges Z m).obj x) := fun x ↦
    kanComplex_levelEval ⦋1⦌ ⦋0⦌ _ (isTarget_rowsConstant hZ hZ' (colLevels.op.obj x))
  have := kE q
  have := kE q'
  have key : IsHomotopyPullback ((horPinned Z m).map u)
      (hoPullback.fst ((pinnedVertex Z m 0).app q) ((zeroPin Z m).app q) ≫ pinnedBaseEdge Z m q)
      (hoPullback.fst ((pinnedVertex Z m 0).app q') ((zeroPin Z m).app q') ≫ pinnedBaseEdge Z m q')
      ((baseEdges Z m).map u) :=
    isHomotopyPullback_pinFunctor_map (pinnedVertex Z m 0) (zeroPin Z m) u
      (@isHomotopyPullback_pinnedHor_base Z m hZ hZ' q q' u _ _ _ kN
        ((zeroPin Z m).app q) ((zeroPin Z m).app q')
        (((zeroPin Z m).naturality u).symm.trans (Category.id_comp _)))
  have h' := (key.paste_iff h.w).2 h
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_baseEdgeMap hZ hZ' q)
    (isWeakEquivalence_baseEdgeMap hZ hZ' q') ((Category.comp_id _).trans
      (Category.id_comp _).symm)
    ((toPinnedHor_baseEdge q).trans (Category.id_comp _).symm)
    ((toPinnedHor_baseEdge q').trans (Category.id_comp _).symm)
    ((baseEdgeMap Z m).naturality u)
    ((((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma)).naturality u) h'.w).2 h'

include hZ hZ' in
/-- Along the end of a strict grid the edges of the levels move with their edges of the strict
base. -/
theorem isHomotopyPullback_toBase_endStep :
    IsHomotopyPullback ((((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).map (endStep ⦋0⦌))
      ((((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma)).app
        (op (Codiagonal.pairIndex ⦋0⦌ ⦋1⦌)))
      ((((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma)).app
        (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)))
      ((((baseLevels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).map (endStep ⦋0⦌)) :=
  @isHomotopyPullback_toBase_map Z m hZ hZ' _ _ (endStep ⦋0⦌)
    (isIso_colCollapse_pairIndex_zero _) (isIso_colCollapse_pairIndex_zero _)
    (isHomotopyPullback_levels_endStep hZ hZ' ⦋0⦌)

/-- A map of families moves a line of the cells along its end. -/
abbrev IsStrictLineSquare {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (α : T ⟶ T') (r : SegalGamma) (i : Fin 2) (a : SimplexCategoryᵒᵖ) : Prop :=
  IsHomotopyPullback (((lineCells T r i).obj a).δ (n := 0) 0)
    (((lineMap α r i).app a).app (op ⦋1⦌)) (((lineMap α r i).app a).app (op ⦋0⦌))
    (((lineCells T' r i).obj a).δ (n := 0) 0)

omit hZ hZ' in
/-- A square at the end of the height of a family is one of its strict line. -/
theorem isHomotopyPullback_lineMap_δ_zero
    {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} (α : T ⟶ T')
    (r : SegalGamma) (a : SimplexCategoryᵒᵖ)
    (h : IsHomotopyPullback (((T.obj a).obj r).map (endStep ⦋0⦌))
      (((α.app a).app r).app (op (Codiagonal.pairIndex ⦋0⦌ ⦋1⦌)))
      (((α.app a).app r).app (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)))
      (((T'.obj a).obj r).map (endStep ⦋0⦌))) :
    IsStrictLineSquare α r 1 a := by
  let e (s : SimplexCategory) := (Codiagonal.verIndexIso.inv.app s).op
  have hd : endStep ⦋0⦌ ≫ e ⦋0⦌ = e ⦋1⦌ ≫
      ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (SimplexCategory.δ (0 : Fin 2))).op := by
    rw [endStep, ← SimplexCategory.δ_zero_eq_const]
    exact (congrArg Quiver.Hom.op (Codiagonal.verIndexIso.inv.naturality _)).symm
  let i (s : SimplexCategory) := (Codiagonal.verIndexIso.symm.app s).op
  refine (isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_of_isIso (((T.obj a).obj r).mapIso (i ⦋1⦌)).hom)
    (isWeakEquivalence_of_isIso (((T.obj a).obj r).mapIso (i ⦋0⦌)).hom)
    (isWeakEquivalence_of_isIso (((T'.obj a).obj r).mapIso (i ⦋1⦌)).hom)
    (isWeakEquivalence_of_isIso (((T'.obj a).obj r).mapIso (i ⦋0⦌)).hom) ?_
    (((α.app a).app r).naturality (e ⦋1⦌)).symm (((α.app a).app r).naturality (e ⦋0⦌)).symm ?_
    h.w (((α.app a).app r).naturality _)).1 h
  · exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ hd)).trans (Functor.map_comp _ _ _)
  · exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ hd)).trans (Functor.map_comp _ _ _)

include hZ hZ' in
/-- **An edge of the strict line of the levels is determined along the end of the height by that
end and by its edge of the strict base.** -/
theorem isHomotopyPullback_strictLine_δ_zero :
    IsStrictLineSquare (toBase Z) (m : SegalGamma) 1 (op ⦋1⦌) :=
  isHomotopyPullback_lineMap_δ_zero (toBase Z) (m : SegalGamma) (op ⦋1⦌)
    (isHomotopyPullback_toBase_endStep hZ hZ')

omit hZ hZ' in
/-- The lift of a cell along a cartesian square of the strict line is a weak equivalence. -/
theorem IsStrictLineSquare.isWeakEquivalence_lift
    {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} {α : T ⟶ T'}
    {r : SegalGamma} {i : Fin 2} {a : SimplexCategoryᵒᵖ} (h : IsStrictLineSquare α r i a)
    (h₁ : SSet.KanComplex (((lineCells T r i).obj a).obj (op ⦋0⦌)))
    (h₂ : SSet.KanComplex (((lineCells T' r i).obj a).obj (op ⦋0⦌)))
    (h₃ : SSet.KanComplex (((lineCells T' r i).obj a).obj (op ⦋0 + 1⦌))) :
    IsWeakEquivalence (hoPullback.lift
      (((lineMap α r i).app a).naturality (SimplexCategory.δ (0 : Fin 2)).op)) :=
  IsHomotopyPullback.isWeakEquivalence_lift h

include hZ hZ' in
/-- The strict lines are Kan complexes at length one. -/
theorem kanComplex_lineCells_one (s : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((lineCells (levels Z) (m : SegalGamma) 1).obj (op ⦋1⦌)).obj s) ∧
      SSet.KanComplex (((lineCells (baseLevels Z) (m : SegalGamma) 1).obj (op ⦋1⦌)).obj s) :=
  ⟨kanComplex_levels_one hZ hZ' _, kanComplex_baseLevels_one hZ hZ' _⟩

include hZ hZ' in
/-- The lift of a strict cell along the projection to the strict base is a weak equivalence. -/
theorem isWeakEquivalence_strictLift :
    IsWeakEquivalence (hoPullback.lift
      (((lineMap (toBase Z) (m : SegalGamma) 1).app (op ⦋1⦌)).naturality
        (SimplexCategory.δ (0 : Fin 2)).op)) :=
  IsStrictLineSquare.isWeakEquivalence_lift (isHomotopyPullback_strictLine_δ_zero hZ hZ')
    (kanComplex_lineCells_one hZ hZ' (op ⦋0⦌)).1 (kanComplex_lineCells_one hZ hZ' (op ⦋0⦌)).2
    (kanComplex_lineCells_one hZ hZ' (op ⦋0 + 1⦌)).2

end FusionFieldTheory.CosliceTwo
