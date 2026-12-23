/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Labels.EmptyColumns
import Canon.Lemmas.CircleCore.States.FamilyUnits
import Canon.Lemmas.CircleCore.States.PairLaws
import Canon.Lemmas.CircleCore.States.RowPaths

/-!
# Rows with a single surface

A surface with a state may have lines on both sides. Its sheets then have columns without wells, and
the product with such an empty column is the change from one column to another.

## Main definitions and results

* `AdditionalLemmas.CircleCore.RowStates.single`: a state on a single surface with lines beside it.
* `AdditionalLemmas.CircleCore.Colouring.lineLabels`: the labels of the sheets with these lines.
* `AdditionalLemmas.CircleCore.isRightUnitAt_rowProduct`,
  `AdditionalLemmas.CircleCore.isLeftUnitAt_rowProduct`: products with an empty column.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Cells

variable {D : Type*} [Category* D] {Z : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ D}
  {X : D} {a : SimplexCategory} {b : SimplexCategoryᵒᵖ} {s : a ⟶ ⦋1⦌}
  {v : X ⟶ Z.obj ((1 : ℕ), op ⦋1⦌, b)}

/-- The only member of a row lies in its column. -/
theorem IsRow.eq_map {y : X ⟶ Z.obj ((1 : ℕ), op a, b)} (h : IsRow (fun _ => s) v y) :
    y = v ≫ Z.map (𝟙 _ ×ₘ s.op ×ₘ 𝟙 b) := by
  have e : (keep fun i : Fin 1 => id i = 0) = 𝟙 _ :=
    (keep_congr fun i => iff_true_intro (Fin.fin_one_eq_zero i)).trans keep_true
  have h' := h.group 0
  rw [e] at h'
  exact (Category.comp_id y).symm.trans ((congrArg (y ≫ ·) (Z.map_id _).symm).trans h')

/-- A cell with one member, put into a column. -/
theorem isRow_map (h₀ : ∀ {X x} (f g : X ⟶ Z.obj ((0 : ℕ), x)), f = g)
    (hv : ∀ j, IsUnitMap (v ≫ Z.map (𝟙 _ ×ₘ vertices 1 j ×ₘ 𝟙 b))) :
    IsRow (fun _ => s) v (v ≫ Z.map (𝟙 _ ×ₘ s.op ×ₘ 𝟙 b)) where
  group i := comp_map_comp_map v _ _
    (Prod.ext (Category.id_comp _) (Prod.ext (Category.comp_id _) (Category.comp_id _)))
  column α := by
    refine (comp_map_comp_map v _ _ (h := 𝟙 _ ×ₘ (α ≫ s).op ×ₘ 𝟙 b)
      (Prod.ext (Category.comp_id _) (Prod.ext rfl (Category.comp_id _)))).trans ?_
    by_cases h : α ≫ s = 𝟙 _
    · have e : between (fun _ : Fin 1 => s) α = 𝟙 _ :=
        (keep_congr fun _ => iff_true_intro h).trans keep_true
      exact (congrArg (fun t => v ≫ Z.map (𝟙 _ ×ₘ t.op ×ₘ 𝟙 b)) h).trans
        (congrArg (fun t => v ≫ Z.map (t ×ₘ 𝟙 _ ×ₘ 𝟙 b)) e).symm
    · have e (i) : (between (fun _ : Fin 1 => s) α).hom.toFun i = 0 := by
        induction i using Fin.cases with
        | zero => exact (between (fun _ : Fin 1 => s) α).hom.map_point
        | succ i => exact (between_succ _ α i).trans (if_neg h)
      refine IsUnitMap.eq h₀ ?_ (isUnitMap_comp_map v e _)
      obtain ⟨j, hj⟩ | ⟨i, i', hi, hi'⟩ := exists_const_or (α ≫ s)
      · exact (hv j).of_comp _ ((SimplexCategory.const _ ⦋0⦌ 0).op ×ₘ 𝟙 b)
          (Prod.ext (congrArg Quiver.Hom.op hj).symm (Category.comp_id _))
      · exact absurd (eq_of_comp_eq (t' := 𝟙 _) (α := 𝟙 ⦋1⦌)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (by decide) hi hi').2 h

end Cells

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h : IsAdapted f x) {a b l : ℕ} {Z : Stack b} {Y : Colouring Z 1}
  {s : ⦋a⦌ ⟶ ⦋1⦌} (hs : s.toOrderHom 0 = 0 ∧ s.toOrderHom (Fin.last _) = 1) {P : Y.Ground}
  {N : (Discs.Bord 1 b).Obj} (hN : Y.bordism 0 = N) {D : NUpleSimplicialSpace.{0} 1}
  (u : Fin (l + 1) → (Z.over (Y.site (fun _ => s) P)).space.carrier)
  (p : D ⟶ (Functor.const _).obj Δ[l]) (q : D ⟶ Fill f N)

include h in
theorem isUnitMap_fillingsι_comp {j k} {t : j ⟶ k} {g : Fill f N ⟶ (grids R).obj j}
    (e : g ≫ (grids R).map t = constHom (unitObj (exists_unique_of_subsingleton x h.target.point) k)
      _) :
    IsUnitMap ((q ≫ g) ≫ (grids R).map t) := by
  rw [Category.assoc, e, comp_constHom]
  exact isUnitMap_constHom _

/-- **A state on a single surface**, with lines on both sides of it. -/
def RowStates.single : RowStates f u p q where
  cell := (q ≫ fillingsι _) ≫ (grids R).map (𝟙 _ ×ₘ s.op ×ₘ 𝟙 _)
  isRow := isRow_map (hom_ext_of_subsingleton h.target.point) fun j =>
    isUnitMap_fillingsι_comp h q (fillingsι_side _ _ j)
  low := by
    have e := isUnitMap_fillingsι_comp h q (fillingsι_row _ (objMap ((gridsHom f).app _) N))
    rw [comp_map_comp_map _ _ _ (h := 𝟙 _ ×ₘ s.op ×ₘ vertices (b + 1) 0)
      (Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (Category.id_comp _)))]
    exact e.of_comp _ (s.op ×ₘ 𝟙 _) (Prod.ext (Category.id_comp _) (Category.comp_id _))
  upper := by
    have e := IsRow.eq_map ((Colouring.isGroupedRow_members (γ := id) (s := fun _ => s) u h.clusters
      (by norm_num) fun _ => hs).comp p)
    rw [Colouring.cellMap_bordism, comp_constHom, hN] at e
    have e' : (q ≫ fillingsι (objMap ((gridsHom f).app _) N)) ≫
        (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (δ 0).op) = constHom (objMap ((gridsHom f).app _) N) D :=
      (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_face _)).trans (comp_constHom q _))
    refine Eq.trans (map_comp_map_eq (s' := 𝟙 _ ×ₘ 𝟙 _ ×ₘ (δ 0).op) (t' := 𝟙 _ ×ₘ s.op ×ₘ 𝟙 _)
      (Prod.ext rfl (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)))) ?_
    exact (congrArg (· ≫ (grids R).map _) e').trans e.symm

/-- **A column without surfaces** has no wells. -/
theorem RowStates.label_eq_plain {m : ℕ} {Y : Colouring Z m} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)}
    {P : Y.Ground} {N : (Discs.Bord m b).Obj} {q : D ⟶ Fill f N}
    {u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier}
    (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (hf : IsConstantOnSheets f x)
    (X : RowStates f u p q) {φ : ⦋1⦌ ⟶ ⦋a⦌} (hφ : ∀ β, φ ≫ s β ≠ 𝟙 _) :
    X.label h₀ hf ≫ ColumnSystem.restrict φ = labelledWells.plain x ⦋1⦌ b D := by
  refine Stack.label_restrict_eq_plain Y.isInside_iUnion u φ (fun q hq => ?_) hf (X.states h₀) ?_
  · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hq
    exact (eq_one_or_eq_zero_of_ne_id (hφ β)).imp (fun e => Set.mem_biUnion (show β ∈ _ from e) hβ)
      fun e => Set.mem_biUnion (show β ∈ _ from e) hβ
  · refine IsUnitMap.eq_constAt h₀ ?_ fun _ => rfl
    have e (i) : (between s φ).hom.toFun i = 0 := by
      induction i using Fin.cases with
      | zero => exact (between s φ).hom.map_point
      | succ i => exact (between_succ _ φ i).trans (if_neg (hφ i))
    have h' : IsUnitMap (X.cell ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _)) :=
      (IsRow.column X.isRow φ).symm ▸ isUnitMap_comp_map _ e _
    have e' := comp_map_comp_map X.cell (mergeHom m ×ₘ 𝟙 (op ⦋a⦌) ×ₘ 𝟙 (op ⦋b + 1⦌))
      (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) (h := mergeHom m ×ₘ φ.op ×ₘ 𝟙 _)
        (Prod.ext (Category.comp_id _) (Prod.ext (Category.id_comp _) (Category.comp_id _)))
    exact e'.symm ▸ h'.of_comp (mergeHom m) (𝟙 _) (Category.comp_id _)

theorem RowStates.comp_single {l' : ℕ} {D' : NUpleSimplicialSpace.{0} 1} {q' : D' ⟶ Fill f N}
    (u' : Fin (l' + 1) → (Z.over (Y.site (fun _ => s) P)).space.carrier)
    (p' : D' ⟶ (Functor.const _).obj Δ[l']) (g : D' ⟶ D) (e : g ≫ q = q') :
    g ≫ (single h hs hN u p q).cell = (single h hs hN u' p' q').cell := by
  subst e
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _).symm)

/-- **The labels of the sheets over a surface with a state**, with lines on both sides of it. -/
def Colouring.lineLabels (P : Y.Ground := Y.wholePlate) :
    SimplexFamily (Z.over (Y.site (fun _ => s) P)).space.carrier (Fill f N)
      ((labelledWells b).space x ⦋a⦌) where
  map {l} u := (RowStates.single h hs hN u (cylinderParameter _ l) (cylinderPoint _ l)).label
    h.target.point h.sheets
  face u i := by
    refine labelledWells.hom_ext ?_ ?_ ?_
    · exact congrArg (· ≫ (grids R).map (mergeHom 1 ×ₘ 𝟙 (op ⦋a⦌) ×ₘ 𝟙 (op ⦋b + 1⦌)))
        (RowStates.comp_single h hs hN u (cylinderParameter _ _) _ (u ∘ i.succAbove)
          (cylinderParameter _ _) _ (simplexAct_point (δ i)))
    · exact (simplexAct_cellMap _ _).trans (congrArg (cylinderParameter _ _ ≫ cellMap f ·)
        (Pits.spatial_floor _ _ _ Fin.succAbove_right_injective))
    · exact (simplexAct_cellMap _ _).trans (congrArg (cylinderParameter _ _ ≫ cellMap f ·)
        (Pits.spatial_sheet _ _ _ Fin.succAbove_right_injective))

/-- To keep all colours changes nothing. -/
theorem fold_eq_id {m : ℕ} {z : (Discs.Bord m b).Obj} {γ : @Quiver.Hom SegalGamma _ m m}
    (hγ : γ = 𝟙 _) (hz : objMap (gridsMap γ (𝟙 _) (𝟙 _)) z = z) : Fill.fold f γ hz = 𝟙 _ := by
  subst hγ
  refine (cancel_mono (fillingsι _)).1 ((fillingsMap_ι _ _ _ _).trans ?_)
  exact (congrArg (fillingsι _ ≫ ·) ((grids R).map_id _)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem Colouring.isFold_self (Y : Colouring Z 1) : Y.IsFold Y fun _ => 1 where
  c_eq := rfl
  part j := by
    obtain rfl := Fin.fin_one_eq_zero j
    ext q
    simp
  graph j q t _ := by
    obtain rfl := Fin.fin_one_eq_zero j
    simp

variable {hs hN} {φ : ⦋1⦌ ⟶ ⦋a⦌} (hφ : φ ≫ s = 𝟙 _)

/-- The part of a sheet between two lines on both sides of the surface. -/
def Colouring.lineColumn (v : (Z.over (Y.site (fun _ => s) P)).space.carrier) : Y.Sheets P :=
  Y.isFold_self.column (s := fun _ => s) subset_rfl (φ := φ) (fun _ => (if_pos hφ).symm) v

/-- **The columns of the labels** are labels of the same state. -/
theorem isMap_column : (Y.lineLabels h hs hN P).IsMap
    ((h.cover N).family ⟨Z, Y, hN, P⟩) (ColumnSystem.restrict φ) (𝟙 _)
      (Colouring.lineColumn hφ) where
  map_comp {l} u := by
    have hz : objMap (gridsMap (SegalGamma.ofFun fun _ : Fin 1 => (1 : Fin 2)) (𝟙 _) (𝟙 _)) N =
        N := by
      rw [show SegalGamma.ofFun (fun _ : Fin 1 => (1 : Fin 2)) = 𝟙 _ from
        SegalGamma.hom_ext (by decide)]
      exact congrArg (fun t => objMap t N) ((grids _).map_id _)
    refine ((RowStates.single h hs hN u (cylinderParameter _ l) (cylinderPoint _ l)).label_column
      h.target.point h.sheets h.clusters (by norm_num) hN Y.isFold_self (P' := P) subset_rfl
        (fun _ => (if_pos hφ).symm) hz).trans ?_
    rw [fold_eq_id (SegalGamma.hom_ext (by decide)) hz, Category.comp_id]
    refine congrArg (· ≫ _) (NatTrans.ext (funext fun K => ?_))
    exact CartesianMonoidalCategory.hom_ext _ _
      ((CartesianMonoidalCategory.lift_fst _ _).trans (CartesianMonoidalCategory.whiskerLeft_fst _
        _).symm)
      ((CartesianMonoidalCategory.lift_snd _ _).trans
        ((CartesianMonoidalCategory.whiskerLeft_snd _ _).trans (Category.comp_id _)).symm)

/-- A sheet with further lines. -/
def Colouring.addLines (s : ⦋a⦌ ⟶ ⦋1⦌) (v : Y.Sheets P) :
    (Z.over (Y.site (fun _ => s) P)).space.carrier :=
  Y.isFold_self.sheet (s := fun _ => 𝟙 ⦋1⦌) (s' := fun _ => s) subset_rfl s
    (fun _ _ _ => (Category.comp_id s).symm) (fun _ e => absurd e one_ne_zero) v

theorem Colouring.lineColumn_addLines (v : Y.Sheets P) :
    (Colouring.lineColumn hφ (Colouring.addLines s v)).1 = v.1 := by
  refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun q => ?_)
  · match i with
    | 0 => exact congrArg (v.1.1 0) (DFunLike.congr_fun (congrArg (·.toOrderHom) hφ) j)
    | 1 => rfl
    | 2 => rfl
  · exact (Pits.flatten_of_notMem fun h => h.2 h.1).trans
      (Pits.flatten_of_notMem fun h => h.2 h.1)

/-- **Labels with further lines.** -/
theorem isMap_addLines : ((h.cover N).family ⟨Z, Y, hN, P⟩).IsMap (Y.lineLabels h hs hN P)
    (ColumnSystem.restrict s) (𝟙 _) (Colouring.addLines s) where
  map_comp {l} u := by
    have hP := Y.isFold_self.isPart (s := fun _ => 𝟙 ⦋1⦌) (s' := fun _ => s) s
      (fun _ _ _ => (Category.comp_id s).symm) (fun _ e => absurd e one_ne_zero) P P subset_rfl
    let X := RowStates.single h hs hN (Colouring.addLines s ∘ u) (cylinderParameter _ l)
      (cylinderPoint (Fill f N) l)
    refine (WellCell.label_restrict h.sheets s
      (hP.reindex_floor Y.isInside_iUnion Y.isInside_iUnion u fun i => by fin_cases i <;> rfl)
      (hP.reindex_sheet Y.isInside_iUnion Y.isInside_iUnion u)
      (t' := X.states h.target.point) ?_).trans ?_
    · have e₁ : mergeHom 1 = 𝟙 _ := SegalGamma.hom_ext (by decide)
      have e : mergeHom 1 ×ₘ 𝟙 (op ⦋a⦌) ×ₘ 𝟙 (op ⦋b + 1⦌) = 𝟙 _ := Prod.ext e₁ rfl
      exact ((congrArg (X.cell ≫ (grids R).map ·) e).trans ((congrArg (X.cell ≫ ·)
        ((grids R).map_id _)).trans (Category.comp_id _))).symm
    · exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (Functor.whiskerRight_id _).symm)

theorem objMap_addLines (v : Y.Sheets P) (T : (Fill f N).Obj) :
    objMap ((Y.lineLabels h hs hN P).obj (Colouring.addLines s v)) T =
      objMap (ColumnSystem.restrict s) (objMap (SheetOver.label h ⟨⟨Z, Y, hN, P⟩, v⟩) T) :=
  (isMap_addLines h).objMap_eq rfl

variable (hs hN) in
theorem lineLabels_eq_plain {φ : ⦋1⦌ ⟶ ⦋a⦌} (hφ : φ ≫ s ≠ 𝟙 _)
    (u : Fin (l + 1) → (Z.over (Y.site (fun _ => s) P)).space.carrier) :
    (Y.lineLabels h hs hN P).map u ≫ ColumnSystem.restrict φ = labelledWells.plain x ⦋1⦌ b _ :=
  (RowStates.single h hs hN u (cylinderParameter _ l) (cylinderPoint _ l)).label_eq_plain _
    h.target.point h.sheets fun _ => hφ

/-- A column between a line and itself has no wells. -/
theorem labelledWells.objMap_restrict_restrict {a a' a'' : SimplexCategory} {f : a' ⟶ a}
    {g : a'' ⟶ a'} {θ : a'' ⟶ ⦋0⦌} {v : ⦋0⦌ ⟶ a} (h : θ ≫ v = g ≫ f)
    (z : ((labelledWells b).space x a).Obj) :
    objMap (ColumnSystem.restrict g) (objMap (ColumnSystem.restrict f) z) = plainObj x a'' b :=
  (congrArg (fun t => objMap t z) ((ColumnSystem.restrict_comp_restrict f g).trans
    (restrict_eq_plain h))).trans (objMap_plain z)

section Units

variable {W : NUpleSimplicialSpace.{0} 1}

/-- The path of sheets without wells is constant. -/
theorem comp_plain_app (γ : Δ[1] ⟶ W.obj (op (zeroIndex 1))) :
    γ ≫ (labelledWells.plain x ⦋a⦌ b W).app _ = SSet.const (labelledWells.plainObj x ⦋a⦌ b) := by
  have e : labelledWells.plain x ⦋a⦌ b W =
      toPoint W ≫ labelledWells.plain x ⦋a⦌ b ((Functor.const _).obj Δ[0]) :=
    labelledWells.hom_ext rfl rfl rfl
  have e' : γ ≫ (toPoint W).app _ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e').trans (SSet.const_comp _ _))

variable {B : Type*} [Category* B] [MonoidalCategory B]
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  {i : 𝟙_ B ≅ F.obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌))}
  {τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F}

omit h in
theorem objMap_restrict_of_comp {φ : ⦋1⦌ ⟶ ⦋a⦌} (e : φ ≫ s = 𝟙 ⦋1⦌)
    (z : ((labelledWells b).space x ⦋1⦌).Obj) :
    objMap (ColumnSystem.restrict φ) (objMap (ColumnSystem.restrict s) z) = z :=
  congrArg (fun t => objMap t z) (restrict_comp_restrict_eq_id e)

theorem pathAt_lineLabels {φ : ⦋1⦌ ⟶ ⦋a⦌} (hφ : φ ≫ s ≠ 𝟙 _)
    (c c' : (Z.over (Y.site (fun _ => s) P)).space.carrier) (T : (Fill f N).Obj) :
    (Y.lineLabels h hs hN P).pathAt c c' T ≫ (ColumnSystem.restrict φ).app _ =
      SSet.const (labelledWells.plainObj x ⦋1⦌ b) :=
  (Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t.app _)
    (lineLabels_eq_plain h hs hN hφ ![c, c'])).trans (comp_plain_app _))

/-- Away from its column the label of a single surface is empty. -/
theorem objMap_lineLabels_eq_plain {φ : ⦋1⦌ ⟶ ⦋a⦌} (hφ : φ ≫ s ≠ 𝟙 _)
    (c : (Z.over (Y.site (fun _ => s) P)).space.carrier) (T : (Fill f N).Obj) :
    objMap (ColumnSystem.restrict φ) (objMap ((Y.lineLabels h hs hN P).obj c) T) =
      labelledWells.plainObj x ⦋1⦌ b := by
  have e := (congrArg (· ≫ ColumnSystem.restrict φ) (((Y.lineLabels h hs hN P).cylinderLift_comp_map
    c (𝟙 _)).trans (Category.id_comp _))).symm.trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (lineLabels_eq_plain h hs hN hφ fun _ => c)))
  exact (congrArg (fun t => objMap t T) e).trans (labelledWells.objMap_plain _)

/-- In its column the label of a single surface is that of a sheet over it. -/
theorem objMap_lineLabels_eq_label {φ : ⦋1⦌ ⟶ ⦋a⦌} (hφ : φ ≫ s = 𝟙 _)
    (c : (Z.over (Y.site (fun _ => s) P)).space.carrier) (T : (Fill f N).Obj) {c₁ : SheetOver N}
    (hc₁ : c₁.2.1 = (Colouring.lineColumn hφ c).1) :
    objMap (ColumnSystem.restrict φ) (objMap ((Y.lineLabels h hs hN P).obj c) T) =
      objMap (c₁.label h) T :=
  ((isMap_column h hφ).objMap_eq rfl).symm.trans (SimplexCover.objMap_eq (S := h.cover N) hc₁ rfl)

/-- **A row with an empty first column.** -/
theorem isRightUnitAt_rowProduct (hτ : IsRightUnit τ (strictGrids.map (σ 0) (𝟙 _)) i.hom)
    {hs : (σ (0 : Fin 2)).toOrderHom 0 = 0 ∧ (σ (0 : Fin 2)).toOrderHom (Fin.last _) = 1}
    (c : (Z.over (Y.site (fun _ => σ (0 : Fin 2)) P)).space.carrier) {T : (Fill f N).Obj}
    {L : ((labelledWells b).space x ⦋2⦌).Obj}
    (hL : objMap ((Y.lineLabels h hs hN P).obj c) T = L) {c₁ c₂ : SheetOver N}
    {h₀ : δ (0 : Fin 3) ≫ σ (0 : Fin 2) = 𝟙 ⦋1⦌} {h₁ : δ (1 : Fin 3) ≫ σ (0 : Fin 2) = 𝟙 ⦋1⦌}
    (hc₁ : c₁.2.1 = (Colouring.lineColumn h₀ c).1) (hc₂ : c₂.2.1 = (Colouring.lineColumn h₁ c).1) :
    SheetOver.IsRightUnitAt h (rowProduct h.target τ b) (sheetUnit h.target i b).hom L c₁ c₂ T := by
  subst hL
  let v := Colouring.lineColumn (P := P) h₀ c
  have n : δ (2 : Fin 3) ≫ σ (0 : Fin 2) ≠ 𝟙 ⦋1⦌ := fun e =>
    absurd (congrArg (fun t : ⦋1⦌ ⟶ ⦋1⦌ => t.toOrderHom 1) e) (by decide)
  refine ⟨objMap_lineLabels_eq_label h h₀ c T hc₁, objMap_lineLabels_eq_plain h n c T,
    objMap_lineLabels_eq_label h h₁ c T hc₂, (IsRightUnit.comp_productAt_eq (S := h.cover N)
    (hk := rfl) (hk' := rfl)
    (F := Y.lineLabels h hs hN P) (c' := Colouring.addLines (σ 0) v)
    (T := objMap (SheetOver.label h ⟨⟨Z, Y, hN, P⟩, v⟩) T) (objMap_addLines h v T)
    (isRightUnit_rowProduct h.target hτ) (isMap_column h h₀) (isMap_column h h₁)
    ((Colouring.lineColumn_addLines h₀ v).trans (Colouring.lineColumn_addLines h₁ v).symm)
    (pathAt_lineLabels h n _ _ T)
    (objMap_restrict_of_comp h₀ _)
    (labelledWells.objMap_restrict_restrict (θ := SimplexCategory.const _ _ 0)
      (v := SimplexCategory.const _ _ 0) (by ext i; fin_cases i <;> rfl) _)
    (objMap_restrict_of_comp h₁ _) _ _ _).trans ?_⟩
  exact congrArg (fun t : _ ≅ _ => (sheetValue h.target F b).map t.hom)
    (SheetOver.iso_eq_changeAt h (d₁ := ⟨⟨Z, Y, hN, P⟩, _⟩) (d₂ := ⟨⟨Z, Y, hN, P⟩, _⟩) hc₁ hc₂ _ _)

/-- **A row with an empty last column.** -/
theorem isLeftUnitAt_rowProduct (hτ : IsLeftUnit τ (strictGrids.map (σ 1) (𝟙 _)) i.hom)
    {hs : (σ (1 : Fin 2)).toOrderHom 0 = 0 ∧ (σ (1 : Fin 2)).toOrderHom (Fin.last _) = 1}
    (c : (Z.over (Y.site (fun _ => σ (1 : Fin 2)) P)).space.carrier) {T : (Fill f N).Obj}
    {L : ((labelledWells b).space x ⦋2⦌).Obj}
    (hL : objMap ((Y.lineLabels h hs hN P).obj c) T = L) {c₁ c₂ : SheetOver N}
    {h₂ : δ (2 : Fin 3) ≫ σ (1 : Fin 2) = 𝟙 ⦋1⦌} {h₁ : δ (1 : Fin 3) ≫ σ (1 : Fin 2) = 𝟙 ⦋1⦌}
    (hc₁ : c₁.2.1 = (Colouring.lineColumn h₂ c).1) (hc₂ : c₂.2.1 = (Colouring.lineColumn h₁ c).1) :
    SheetOver.IsLeftUnitAt h (rowProduct h.target τ b) (sheetUnit h.target i b).hom L c₁ c₂ T := by
  subst hL
  let v := Colouring.lineColumn (P := P) h₂ c
  have n : δ (0 : Fin 3) ≫ σ (1 : Fin 2) ≠ 𝟙 ⦋1⦌ := fun e =>
    absurd (congrArg (fun t : ⦋1⦌ ⟶ ⦋1⦌ => t.toOrderHom 0) e) (by decide)
  refine ⟨objMap_lineLabels_eq_plain h n c T, objMap_lineLabels_eq_label h h₂ c T hc₁,
    objMap_lineLabels_eq_label h h₁ c T hc₂, (IsLeftUnit.comp_productAt_eq (S := h.cover N)
    (hk := rfl) (hk' := rfl)
    (F := Y.lineLabels h hs hN P) (c' := Colouring.addLines (σ 1) v)
    (T := objMap (SheetOver.label h ⟨⟨Z, Y, hN, P⟩, v⟩) T) (objMap_addLines h v T)
    (isLeftUnit_rowProduct h.target hτ) (isMap_column h h₂) (isMap_column h h₁)
    ((Colouring.lineColumn_addLines h₂ v).trans (Colouring.lineColumn_addLines h₁ v).symm)
    (pathAt_lineLabels h n _ _ T)
    (labelledWells.objMap_restrict_restrict (θ := SimplexCategory.const _ _ 0)
      (v := SimplexCategory.const _ _ 1) (by ext i; fin_cases i <;> rfl) _)
    (objMap_restrict_of_comp h₂ _) (objMap_restrict_of_comp h₁ _) _ _ _).trans ?_⟩
  exact congrArg (fun t : _ ≅ _ => (sheetValue h.target F b).map t.hom)
    (SheetOver.iso_eq_changeAt h (d₁ := ⟨⟨Z, Y, hN, P⟩, _⟩) (d₂ := ⟨⟨Z, Y, hN, P⟩, _⟩) hc₁ hc₂ _ _)

end Units

end AdditionalLemmas.CircleCore

end
