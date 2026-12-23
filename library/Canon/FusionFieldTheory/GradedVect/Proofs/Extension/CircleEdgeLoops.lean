/-
Loops of pinned edges whose 1-morphism over the circle is constant.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathHomotopy
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairClasses
import Canon.FusionFieldTheory.Proofs.Powers.CircleConstant
import Canon.FusionFieldTheory.Proofs.Powers.FamilyRealisers
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# Loops of pinned edges and 1-morphisms over the circle

Let a family of pinned edges have constant pins, and let it be restricted along a map of the
circle into its parameters. If the 1-morphism of the power over the circle on the restricted
family is isomorphic to the image of an edge by constants, the family is homotopic to a constant
one keeping the pins, so the arrow of its loop is an identity.

## Main results

* `FusionFieldTheory.Extension.exists_edge_of_markAt`: edges with given pins in a component.
* `FusionFieldTheory.Extension.pathArrow_map_eq_id_of_iso`: **the loop is trivial.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat hiding pinned pinnedMap
open HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Extension

/-- A constant family of maps, uncurried, is its map. -/
theorem uncurry_const_vertex {K L X : SSet.{0}} (u : K ⟶ X) :
    uncurry (SSet.const (Canon.ihomVertex u) : L ⟶ (ihom K).obj X) = fst K L ≫ u := by
  rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from L), Canon.ihomVertex,
    ← eq_const_yonedaEquiv, uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]

/-- The ends of a homotopy given by a path of maps. -/
theorem lift_const_comp_uncurry {K X : SSet.{0}} {R : Δ[1] ⟶ (ihom K).obj X} {u : K ⟶ X}
    (i : Fin 2) (h : intervalVertex i ≫ R = SSet.const (Canon.ihomVertex u)) :
    lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ uncurry R = u := by
  rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from K)
      (SSet.stdSimplex.obj₀Equiv.symm i), ← lift_whiskerLeft, Category.assoc,
    ← uncurry_natural_left]
  refine (congrArg (fun t ↦ lift (𝟙 K) _ ≫ uncurry t) h).trans ?_
  rw [uncurry_const_vertex, lift_fst_assoc, Category.id_comp]

variable {M : Local.Diagram 2} (hF : Canon.IsInjectivelyFibrant M)
  (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M))

include hF hM in
/-- **Edges with given pins.** Pins with the marks of the ends of an edge are those of an edge in
its component. -/
theorem exists_edge_of_markAt (E₀ : levelPoint (pinned (diagramCells M)) 1)
    (q : Fin 2 → levelPoint (pinned (diagramCells M)) 0)
    (hq : ∀ v, markAt (pinnedMark (diagramCells M)) E₀ v =
      markOf (pinnedMark (diagramCells M)) (q v)) :
    ∃ t : levelPoint (pinned (diagramCells M)) 1,
      (∀ v, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) t = q v) ∧
        SSet.π₀.mk t = SSet.π₀.mk E₀ := by
  let Y := diagramCells M
  have hr := isSegalSpace_cells_row hM (1 : ℕ)
  have := (isSegalSpace_pinned_row (Y := Y) hr (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  let P := (pinned Y _⦋0⦌) _⦋0⦌
  have := kanComplex_tensor P P
  have := fibration_squareColumns_objects hF
  let p := squareColumns (pinned Y) (op ⦋0⦌)
  have : Fibration p := fibration_of_isPullback (isPullback_pinned_columns (op ⦋0⦌))
  have hmark := fun v ↦ (isMarked_pinned hr (isSegalSpace_cells_column hM (1 : ℕ))).π₀_eq_of_mark_eq
    (hq v)
  have hp : SSet.π₀.mk (p.app (op ⦋0⦌) E₀) = SSet.π₀.mk ((q 0, q 1) : (P ⊗ P) _⦋0⦌) :=
    π₀_mk_prod_eq (hmark 0) (hmark 1)
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq hp
  obtain ⟨γ, hγ₀, hγ⟩ := exists_path_lift p (SSet.const E₀) (SSet.yonedaEquiv.symm e.edge)
    ((intervalVertex_zero_comp_edge e).trans (SSet.const_comp _ _).symm)
  have hend : p.app (op ⦋0⦌) (pathEnd γ 1) = (q 0, q 1) := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    exact (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hγ).trans
      (intervalVertex_one_comp_edge e)))).trans (SSet.yonedaEquiv_const _)
  refine ⟨pathEnd γ 1, fun v ↦ ?_, ?_⟩
  · fin_cases v
    exacts [congrArg Prod.fst hend, congrArg Prod.snd hend]
  · refine (π₀_mk_intervalVertex_comp γ 1 0).trans (congrArg SSet.π₀.mk ?_)
    rw [hγ₀, SSet.yonedaEquiv_const]

variable {hMK : IsSymmetricMonoidalComplete (Functor.curry.obj (M ⋙ ihom circle))}
  {S : SSet.{0}} {T : S ⟶ (pinned (diagramCells M) _⦋1⦌) _⦋0⦌}
  {q : Fin 2 → levelPoint (pinned (diagramCells M)) 0}

include hF hM in
/-- **The loop is trivial.** A family of pinned edges with constant pins whose 1-morphism over the
circle, after restriction along `r`, is isomorphic to the constant family of an edge has the
identity as arrow of its loop along `r`. -/
theorem pathArrow_map_eq_id_of_iso
    (hT : ∀ v, T ≫ vertexApp (pinned (diagramCells M)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (q v))
    {E : levelPoint (pinned (diagramCells (M ⋙ ihom S))) 1}
    (hE : mapPoint (pinnedι _) E =
      Canon.ihomVertex (T ≫ ((pinnedι (diagramCells M)).app (op ⦋1⦌)).app (op ⦋0⦌)))
    (hEv : ∀ v, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) E =
      mapPoint (pinnedMap (diagramCellsMap (constPower M S))) (q v))
    (r : circle ⟶ S) {a b : MarkedBicat (isMarked_label hMK oneLabel)} {X X₀ : a ⟶ b}
    (hX : X.edge = mapPoint (pinnedMap (diagramCellsMap (Functor.whiskerLeft M (pre r)))) E)
    {E₀ : levelPoint (pinned (diagramCells M)) 1}
    (hX₀ : X₀.edge = mapPoint (pinnedMap (diagramCellsMap (constPower M circle))) E₀)
    (h : Nonempty (X ≅ X₀)) :
    (pathArrow ((circleProj ≫ r) ≫ T)).map (constMap (pinned (diagramCells M) _⦋1⦌)) =
      HoArrow.id (T.app (op ⦋0⦌) (r.app (op ⦋0⦌) circleBase)) := by
  let MK := M ⋙ ihom circle
  let φc := diagramCellsMap (constPower M circle)
  let φr := diagramCellsMap (Functor.whiskerLeft M (pre r))
  have hFK : Canon.IsInjectivelyFibrant MK :=
    DimensionOne.isInjectivelyFibrant_power circle hF
  have hc : diagramCellsMap (constPower M S) ≫ φr = φc := by
    have := congrArg (fun t ↦ diagramCellsMap t) (constPower_whiskerLeft_pre M r)
    exact this
  have hXv : ∀ v, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) X.edge =
      mapPoint (pinnedMap φc) (q v) := fun v ↦ by
    rw [hX, levelMap_mapPoint, hEv v, ← mapPoint_comp, Bridge.pinnedMap_comp, hc]
  have hinj : Function.Injective (mapPoint φc (a := 0)) := fun x y e ↦ by
    have := congrArg (mapPoint (diagramCellsMap (DimensionOne.evalPower M circleBase))) e
    rw [← mapPoint_comp, ← mapPoint_comp] at this
    have hid : φc ≫ diagramCellsMap (DimensionOne.evalPower M circleBase) = 𝟙 _ :=
      congrArg (fun t ↦ diagramCellsMap t)
        (NatTrans.ext (funext fun _ ↦ Canon.constantFamilyMaps_evalVertex circleBase _) :
          constPower M circle ≫ DimensionOne.evalPower M circleBase = 𝟙 M)
    rwa [hid] at this
  have hmark : ∀ v, markAt (pinnedMark (diagramCells M)) E₀ v =
      markOf (pinnedMark (diagramCells M)) (q v) := fun v ↦ hinj (by
    refine (marksOf_mapPoint (ψ := φc) _ 0).symm.trans (Eq.trans ?_
      (marksOf_mapPoint (ψ := φc) (q v) 0))
    rw [← levelMap_mapPoint, ← hX₀, ← hXv v]
    fin_cases v
    exacts [(markAt_self X₀).1.trans (markAt_self X).1.symm,
      (markAt_self X₀).2.trans (markAt_self X).2.symm])
  obtain ⟨t, htv, ht⟩ := exists_edge_of_markAt hF hM E₀ q hmark
  let hP := isPinned_pinned (isSegalSpace_cells_row hMK (1 : ℕ))
    (isSegalSpace_cells_column hMK (1 : ℕ))
  -- the two edges are in one component
  obtain ⟨i⟩ := h
  have hc₁ : IsCompleteSegalSpace (pinned (diagramCells MK) _⦋1⦌) :=
    isCompleteSegalSpace_pinned_row (isCompleteSegalSpace_cells_row hMK (1 : ℕ)) _
  let θ₀ : MarkedArr.point X ⟶ MarkedArr.point X₀ := i.hom
  have : IsIso θ₀ := ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
  have hπ : SSet.π₀.mk X.edge = SSet.π₀.mk (mapPoint (pinnedMap φc) t) :=
    (π₀_eq_of_isIso_arrow hc₁ (HoPoint.arrow θ₀) ((HoPoint.isIso_iff θ₀).1 inferInstance)).trans
      ((congrArg SSet.π₀.mk hX₀).trans
        (π₀_mk_app_eq (((pinnedMap φc).app (op ⦋1⦌)).app (op ⦋0⦌)) ht.symm))
  obtain ⟨θ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hP.segal 1) (p := ⟨X.edge⟩)
    (q := ⟨mapPoint (pinnedMap φc) t⟩) hπ
  obtain ⟨R, hR₀, hR₁, hRv, -⟩ := exists_path_of_isIso_cell hFK hMK
    (fun v ↦ (hXv v).trans ((congrArg (mapPoint (pinnedMap φc)) (htv v)).symm.trans
      (levelMap_mapPoint (pinnedMap φc) _ t).symm)) θ.hom
  -- the homotopy
  let Z := diagramCells M
  let ι := ((pinnedι Z).app (op ⦋1⦌)).app (op ⦋0⦌)
  let ιK := ((pinnedι (diagramCells MK)).app (op ⦋1⦌)).app (op ⦋0⦌)
  let H : circle ⊗ Δ[1] ⟶ (Z _⦋1⦌) _⦋0⦌ := uncurry (X := (Z _⦋1⦌) _⦋0⦌) (R ≫ ιK)
  have hH₀ : SSet.ι₀ ≫ H = (r ≫ T) ≫ ι := by
    refine lift_const_comp_uncurry 0 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ιK) hR₀).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
    show mapPoint (pinnedι (diagramCells MK)) X.edge = _
    rw [hX, ← mapPoint_comp, pinnedMap_comp_pinnedι, mapPoint_comp, hE]
    refine (Canon.pre_app_ihomVertex r _).trans (congrArg Canon.ihomVertex ?_)
    exact (Category.assoc _ _ _).symm
  have hH₁ : SSet.ι₁ ≫ H = SSet.const (mapPoint (pinnedι Z) t) := by
    refine lift_const_comp_uncurry 1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ιK) hR₁).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
    show mapPoint (pinnedι (diagramCells MK)) (mapPoint (pinnedMap φc) t) = _
    rw [← mapPoint_comp, pinnedMap_comp_pinnedι, mapPoint_comp]
    exact (Powers.ihomVertex_const _).symm
  have hHv : ∀ v, (SSet.const (q v) : circle ⊗ Δ[1] ⟶ _) ≫
      ((pinnedι Z).app (op ⦋0⦌)).app (op ⦋0⦌) = H ≫ vertexApp Z (op ⦋1⦌) (op ⦋0⦌) v := by
    intro v
    refine ((SSet.const_comp _ _).trans ?_)
    have e : (R ≫ ιK) ≫ (ihom circle).map (vertexApp Z (op ⦋1⦌) (op ⦋0⦌) v) =
        SSet.const (Canon.ihomVertex (SSet.const (mapPoint (pinnedι Z) (q v)) :
          circle ⟶ (Z _⦋0⦌) _⦋0⦌)) := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (R ≫ ·) (congrArg (fun t ↦ t.app (op ⦋0⦌))
        ((pinnedι (diagramCells MK)).naturality
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hRv v)).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
      show mapPoint (pinnedι (diagramCells MK))
        (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) X.edge) = _
      rw [hXv v, ← mapPoint_comp, pinnedMap_comp_pinnedι, mapPoint_comp]
      exact (Powers.ihomVertex_const _).symm
    exact ((uncurry_natural_right _ _).symm.trans ((congrArg uncurry e).trans
      ((uncurry_const_vertex _).trans (SSet.comp_const _ _)))).symm
  obtain ⟨H', hH', hH'v⟩ := exists_pinned_lift (Y := Z) (a := op ⦋1⦌) (b := op ⦋0⦌) H
    (fun v ↦ (SSet.const (q v) : circle ⊗ Δ[1] ⟶ _)) hHv
  have hhom : Canon.IsHomotopic (r ≫ T) (SSet.const t) := by
    refine Canon.IsHomotopic.of_homotopy H' (pinned_hom_ext ?_ fun v ↦ ?_)
      (pinned_hom_ext ?_ fun v ↦ ?_)
    · rw [Category.assoc, hH', hH₀]
    · rw [Category.assoc, hH'v, SSet.comp_const, Category.assoc, hT, SSet.comp_const]
    · rw [Category.assoc, hH', hH₁, SSet.const_comp]
    · rw [Category.assoc, hH'v, SSet.comp_const, SSet.const_comp]
      exact congrArg SSet.const (htv v).symm
  have hbase : ∀ j, intervalVertex j ≫ circleProj = SSet.const circleBase := fun j ↦
    (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex j))
  have hsg := (isSegalSpace_pinned_row (Y := Z) (isSegalSpace_cells_row hM (1 : ℕ)) (op ⦋1⦌))
  have key := eq_of_pathArrow_eq hsg hhom.symm hbase
    (l' := SSet.const circleBase) (fun _ ↦ SSet.comp_const _ _) (by
      rw [SSet.comp_const, SSet.comp_const])
  rw [Category.assoc, key, SSet.const_comp, pathArrow_const, HoArrow.map_id_arrow,
    constMap_app_zero_apply]
  rfl

end FusionFieldTheory.Extension
