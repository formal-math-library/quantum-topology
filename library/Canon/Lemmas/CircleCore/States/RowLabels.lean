/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Cylinders
import Canon.Lemmas.CircleCore.Geometry.ColourParts
import Canon.Lemmas.CircleCore.States.StateLabels

/-!
# Labels of sheets with states in a row

A state on a planar surface in several colours can be put into a row if lines of a sheet separate
the colours. So it gives a label of the sheet, and all labels of this kind are joined by paths.

## Main definitions and results

* `AdditionalLemmas.CircleCore.RowStates`: states in a row, separated by the lines of a sheet.
* `AdditionalLemmas.CircleCore.RowStates.label`: the label of the sheet.
* `AdditionalLemmas.CircleCore.exists_rowStates`, `AdditionalLemmas.CircleCore.exists_rowStates_path`
* `AdditionalLemmas.CircleCore.RowStates.label_column`: its columns are labels of sheets over the
  surfaces of some of the colours.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {a b l m : ℕ} {D : NUpleSimplicialSpace.{0} 1} {Z : Stack b}
  {Y : Colouring Z m} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {P : Y.Ground} {N : (Discs.Bord m b).Obj}

variable (f) in
/-- **States in a row** below a surface in several colours, separated by the lines of a simplex of
sheets. -/
structure RowStates (u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier)
    (p : D ⟶ (Functor.const _).obj Δ[l]) (q : D ⟶ Fill f N) where
  /-- The states, with the surface above them. -/
  cell : D ⟶ (grids R).obj ((m : ℕ), op ⦋a⦌, op ⦋b + 1⦌)
  isRow : IsRow s (q ≫ fillingsι _) cell
  low : IsUnitMap (cell ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0))
  upper : cell ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) =
    p ≫ cellMap f (j := (m, op ⦋a⦌, op ⦋b⦌)) (Y.members u).toTuple

variable {u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier}
  {p : D ⟶ (Functor.const _).obj Δ[l]} {q : D ⟶ Fill f N}
  (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (hf : IsConstantOnSheets f x)

/-- All colours together. -/
abbrev mergeHom (m : ℕ) : @Quiver.Hom SegalGamma _ m (1 : ℕ) := SegalGamma.ofFun fun _ => 1

/-- States in a row, as states in a sheet. -/
def RowStates.states (X : RowStates f u p q) :
    States x a b (p ≫ cellMap f (Stack.cell Y.isInside_iUnion u).base) :=
  X.isRow.states h₀ X.low (mergeHom m) ((congrArg (· ≫ _) X.upper).trans
    ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) ((cellMap_gamma f _ _).trans
      (congrArg (cellMap f) (Y.gamma_members u fun _ => rfl))))))

/-- **The label of a sheet with states in a row.** -/
def RowStates.label (X : RowStates f u p q) : D ⟶ (labelledWells b).space x ⦋a⦌ :=
  (Stack.cell Y.isInside_iUnion u).label hf p (X.states h₀)

theorem isUnitMap_constHom {j : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (h : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) :
    IsUnitMap (constHom (unitObj h j) D) :=
  ⟨constHom (pointObj h j.2) D, constHom_comp _ _⟩

variable (x) in
include x in
/-- **States can be put into a row**, also relative to a part of the diagram. Colours in the same
column may be taken together. -/
theorem exists_rowStates {ι : Type} [DecidableEq ι] [Finite ι] {γ : Fin m → ι}
    {s : ι → (⦋a⦌ ⟶ ⦋1⦌)} {M : ℕ} (hR : IsStrictTarget R) (hc : IsConstantOnClusters f M)
    (hm : m ≤ M) (hN : Y.bordism 0 = N)
    (hs : ∀ j, (s j).toOrderHom 0 = 0 ∧ (s j).toOrderHom (Fin.last _) = 1)
    (u : Fin (l + 1) → (Z.over (Y.site (fun β => s (γ β)) P)).space.carrier)
    (p : D ⟶ (Functor.const _).obj Δ[l]) (q : D ⟶ Fill f N) {A : NUpleSimplicialSpace.{0} 1}
    (i : A ⟶ D) [Mono i] {y : A ⟶ (grids R).obj ((m : ℕ), op ⦋a⦌, op ⦋b + 1⦌)}
    (hy : IsGroupedRow γ s (i ≫ q ≫ fillingsι _) y)
    (low : IsUnitMap (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)))
    (hy' : y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) =
      i ≫ p ≫ cellMap f (j := (m, op ⦋a⦌, op ⦋b⦌)) (Y.members u).toTuple) :
    ∃ X : RowStates f u p q, i ≫ X.cell = y ∧ IsGroupedRow γ s (q ≫ fillingsι _) X.cell := by
  have h₀ := exists_unique_of_subsingleton x hR.point
  have unit {j k} {g : Fill f N ⟶ (grids R).obj j} {t : j ⟶ k}
      (h : g ≫ (grids R).map t = constHom (unitObj h₀ k) _) :
      IsUnitMap ((q ≫ g) ≫ (grids R).map t) := by
    rw [Category.assoc, h, comp_constHom]
    exact isUnitMap_constHom h₀
  have hv (j) : IsUnitMap ((q ≫ fillingsι _) ≫ (grids R).map (𝟙 _ ×ₘ vertices 1 j ×ₘ 𝟙 _)) :=
    unit (fillingsι_side h₀ _ j)
  have hl : IsUnitMap ((q ≫ fillingsι _) ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)) :=
    unit (fillingsι_row h₀ _)
  have hu : IsGroupedRow γ s ((q ≫ fillingsι _) ≫ (grids R).map
      (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op))
      (p ≫ cellMap f (j := (m, op ⦋a⦌, op ⦋b⦌)) (Y.members u).toTuple) := by
    have h := (Colouring.isGroupedRow_members u hc hm hs).comp p
    rw [Colouring.cellMap_bordism, comp_constHom, hN] at h
    have e := (congrArg (q ≫ ·) (fillingsι_face (objMap ((gridsHom f).app _) N))).trans
      (comp_constHom q _)
    exact (((Category.assoc _ _ _).trans e).symm ▸ h)
  obtain ⟨y', hy₁, hs', hl', hu'⟩ := exists_state_isGroupedRow hR.fibrant hR.monoidal hR.point γ s i
    hv hl hy low hu hy'.symm
  exact ⟨⟨y', hs'.isRow, hl', hu'⟩, hy₁, hs'⟩

/-- A map to a cylinder over a simplex. -/
def cylinderLift {W : NUpleSimplicialSpace.{0} 1} (p : D ⟶ (Functor.const _).obj Δ[l]) (q : D ⟶ W) :
    D ⟶ W ⋙ tensorLeft (Δ[l] : SSet.{0}) where
  app K := CartesianMonoidalCategory.lift (p.app K) (q.app K)
  naturality K K' φ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simp

section Cylinder

variable {W : NUpleSimplicialSpace.{0} 1} (p : D ⟶ (Functor.const _).obj Δ[l]) (q : D ⟶ W)

@[reassoc]
theorem cylinderLift_parameter : cylinderLift p q ≫ cylinderParameter W l = p := by
  ext K : 2
  exact CartesianMonoidalCategory.lift_fst _ _

@[reassoc]
theorem cylinderLift_point : cylinderLift p q ≫ cylinderPoint W l = q := by
  ext K : 2
  exact CartesianMonoidalCategory.lift_snd _ _

variable (D) in
/-- The ends of a constant path. -/
@[reassoc]
theorem cylinderIncl_point (i : Fin 2) : cylinderIncl D i ≫ cylinderPoint D 1 = 𝟙 D := by
  ext K : 2
  exact CartesianMonoidalCategory.lift_snd _ _

end Cylinder

section Part

variable {a' m' : ℕ} {Z' : Stack b} {Y' : Colouring Z' m'} {γ : Fin m → Fin (m' + 1)}
  (h : Y.IsFold Y' γ) {s' : Fin m' → (⦋a'⦌ ⟶ ⦋1⦌)} {P' : Y'.Ground} (hP : P'.1 ⊆ P.1)
  (φ : ⦋a'⦌ ⟶ ⦋a⦌) (hs : ∀ β j, γ β = j.succ → s' j = φ ≫ s β)
  (hs₀ : ∀ β, γ β = 0 → (φ ≫ s β).toOrderHom 0 = 1 ∨ (φ ≫ s β).toOrderHom (Fin.last _) = 0)

/-- The sheets over some of the colours, between some of the lines. -/
def Colouring.IsFold.sheet (u : (Z.over (Y.site s P)).space.carrier) :
    (Z'.over (Y'.site s' P')).space.carrier :=
  (h.isPart φ hs hs₀ P P' hP).isPart_over.map u

/-- **Parts of a label of a sheet with states in a row.** -/
theorem RowStates.label_restrict (X : RowStates f u p q)
    {t : States x a' b (p ≫ cellMap f (Stack.cell Y'.isInside_iUnion
      fun r => h.sheet hP φ hs hs₀ (u r)).base)}
    (ht : X.cell ≫ (grids R).map (mergeHom m ×ₘ φ.op ×ₘ 𝟙 _) = t.cell) :
    X.label h₀ hf ≫ ColumnSystem.restrict φ =
      (Stack.cell Y'.isInside_iUnion fun r => h.sheet hP φ hs hs₀ (u r)).label hf p t :=
  WellCell.label_restrict hf φ
    ((h.isPart φ hs hs₀ P P' hP).reindex_floor Y.isInside_iUnion Y'.isInside_iUnion u
      fun i => by fin_cases i <;> rfl)
    ((h.isPart φ hs hs₀ P P' hP).reindex_sheet Y.isInside_iUnion Y'.isInside_iUnion u)
    ((comp_map_comp_map X.cell _ _ (Prod.ext (Category.comp_id _)
      (Prod.ext (Category.id_comp _) (Category.comp_id _)))).trans ht)

end Part

section Column

variable {Z' : Stack b} {Y' : Colouring Z' 1} {M : ℕ} (hc : IsConstantOnClusters f M) (hM : 1 ≤ M)
  {N' : (Discs.Bord 1 b).Obj} (hN' : Y'.bordism 0 = N') {P' : Y'.Ground}

/-- The labels of the sheets over a surface, for a state that depends on a parameter. -/
theorem cylinderLift_labels (q' : D ⟶ Fill f N') (v : Fin (l + 1) → Y'.Sheets P')
    {t : States x 1 b (p ≫ cellMap f (Stack.cell Y'.isInside_iUnion v).base)}
    (ht : q' ≫ fillingsι _ = t.cell) :
    cylinderLift p q' ≫ (Y'.labels h₀ hf hc hM hN' P').map v =
      (Stack.cell Y'.isInside_iUnion v).label hf p t := by
  exact labelledWells.hom_ext ((cylinderLift_point_assoc p q' _).trans ht)
    (cylinderLift_parameter_assoc p q' (cellMap f (Stack.cell Y'.isInside_iUnion v).floor))
    (cylinderLift_parameter_assoc p q' (cellMap f (Stack.cell Y'.isInside_iUnion v).sheet))

variable {γ : Fin m → Fin 2} (h : Y.IsFold Y' γ) (hP : P'.1 ⊆ P.1) {φ : ⦋1⦌ ⟶ ⦋a⦌}
  (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then 1 else 0)

/-- A map of an edge to itself that is not the identity is constant. -/
theorem eq_one_or_eq_zero_of_ne_id {t : ⦋1⦌ ⟶ ⦋1⦌} (ht : t ≠ 𝟙 _) :
    t.toOrderHom 0 = 1 ∨ t.toOrderHom (Fin.last _) = 0 := by
  by_contra! h
  refine ht (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
  change Fin 2 at i
  have key : ∀ j : Fin 2, j ≠ 1 → j = 0 := by decide
  have key' : ∀ j : Fin 2, j ≠ 0 → j = 1 := by decide
  fin_cases i
  exacts [key _ h.1, key' _ h.2]

include hφ in
theorem eq_comp_of_eq_succ (β : Fin m) (j : Fin 1) (hj : γ β = j.succ) : 𝟙 _ = φ ≫ s β := by
  by_contra h'
  exact Fin.succ_ne_zero j (hj.symm.trans ((hφ β).trans (if_neg fun e => h' e.symm)))

include hφ in
theorem eq_one_or_eq_zero_of_eq_zero (β : Fin m) (hβ : γ β = 0) :
    (φ ≫ s β).toOrderHom 0 = 1 ∨ (φ ≫ s β).toOrderHom (Fin.last _) = 0 :=
  eq_one_or_eq_zero_of_ne_id fun e => one_ne_zero (((if_pos e).symm.trans (hφ β).symm).trans hβ)

/-- The column of a sheet. -/
def Colouring.IsFold.column (u : (Z.over (Y.site s P)).space.carrier) : Y'.Sheets P' :=
  h.sheet hP φ (eq_comp_of_eq_succ hφ) (eq_one_or_eq_zero_of_eq_zero hφ) u

/-- **The columns of a label** of a sheet with states in a row are the labels of its columns with
the states of some of the colours. -/
theorem RowStates.label_column (X : RowStates f u p q)
    (hN : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N = N') :
    X.label h₀ hf ≫ ColumnSystem.restrict φ =
      cylinderLift p (q ≫ Fill.fold f (SegalGamma.ofFun γ) hN) ≫
        (Y'.labels h₀ hf hc hM hN' P').map fun r => h.column hP hφ (u r) := by
  let v (r) : Y'.Sheets P' := h.column hP hφ (u r)
  let t : States x 1 b (p ≫ cellMap f (Stack.cell Y'.isInside_iUnion v).base) :=
    fillStates h₀ (q ≫ Fill.fold f (SegalGamma.ofFun γ) hN) (by
      rw [Y'.cellMap_base hc hM v, comp_constHom, hN'])
  have e : between s φ ≫ mergeHom m = SegalGamma.ofFun γ := SegalGamma.hom_ext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      refine (congrArg (mergeHom m).hom.toFun (between_succ s φ i)).trans (Eq.trans ?_ (hφ i).symm)
      split_ifs
      exacts [rfl, rfl]
  refine (X.label_restrict h₀ hf h hP φ (eq_comp_of_eq_succ hφ) (eq_one_or_eq_zero_of_eq_zero hφ)
    (t := t) ?_).trans (cylinderLift_labels h₀ hf hc hM hN' _ v rfl).symm
  refine (comp_map_eq_comp_map (IsRow.column X.isRow φ) (mergeHom m ×ₘ 𝟙 _ ×ₘ 𝟙 _)
    (t' := SegalGamma.ofFun γ ×ₘ 𝟙 (op ⦋1⦌) ×ₘ 𝟙 (op ⦋b + 1⦌))
    (Prod.ext (Category.id_comp _) (Prod.ext (Category.comp_id _) (Category.comp_id _)))
    (Prod.ext e (Prod.ext (Category.comp_id _) (Category.comp_id _)))).trans ?_
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm

end Column

section Path

/-- Faces of the surfaces of the colours, with the lines of a simplex of sheets. -/
theorem Colouring.spatial_members {l' : ℕ} (u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier)
    {ι : Fin (l' + 1) → Fin (l + 1)} (hι : Function.Injective ι) :
    StableStrTuple.spatial ι (Y.members u).toTuple = (Y.members (u ∘ ι)).toTuple := by
  have hI : ((Y.members u).spatial ι).I = (Y.members (u ∘ ι)).I :=
    congrArg Sheet.I (Pits.spatial_outer u hι _)
  exact (PlanarFamily.toTuple_spatial _ _).trans (PlanarFamily.toTuple_eq hI fun β =>
    Set.ext fun x => and_congr Iff.rfl (by rw [hI]))

variable (D) in
theorem cylinderIncl_parameter (i : Fin 2) : cylinderIncl D i ≫ cylinderParameter D 1 =
    toPoint D ≫ (Functor.const _).map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) := by
  ext K : 2
  refine (CartesianMonoidalCategory.lift_fst _ _).trans (Eq.trans ?_ (congrArg (_ ≫ ·)
    (?_ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) = SSet.stdSimplex.map _)))
  · exact (SSet.comp_const _ _).symm
  · ext e t
    exact SSet.stdSimplex.objEquiv.injective rfl

/-- The ends of a path of bordisms. -/
theorem cylinderIncl_cellMap {a b m : ℕ} {T : BordFamily m a b 1} {T' : BordFamily m a b 0}
    {i : Fin 2} (h : StableStrTuple.spatial (fun _ => i) T = T') :
    cylinderIncl D i ≫ cylinderParameter D 1 ≫ cellMap f T = toPoint D ≫ cellMap f T' := by
  rw [← h, ← Category.assoc, cylinderIncl_parameter, Category.assoc]
  exact congrArg (toPoint D ≫ ·) (map_comp_cellMap f T (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))

variable {v : Fin 2 → (Z.over (Y.site s P)).space.carrier}

/-- The ends of a path of labels. -/
theorem RowStates.incl_label
    (X : RowStates f v (cylinderParameter D 1) (cylinderPoint D 1 ≫ q)) (i : Fin 2)
    (X' : RowStates f (fun _ : Fin 1 => v i) (toPoint D) q)
    (h : cylinderIncl D i ≫ X.cell = X'.cell) :
    cylinderIncl D i ≫ X.label h₀ hf = X'.label h₀ hf := by
  have hι : Function.Injective fun _ : Fin 1 => i := fun _ _ _ => Subsingleton.elim _ _
  refine labelledWells.hom_ext ?_ (cylinderIncl_cellMap (Pits.spatial_floor _ _ _ hι))
    (cylinderIncl_cellMap (Pits.spatial_sheet _ _ _ hι))
  exact congrArg (· ≫ (grids R).map (mergeHom m ×ₘ 𝟙 (op ⦋a⦌) ×ₘ 𝟙 (op ⦋b + 1⦌))) h

section Ends

variable {j : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}

theorem IsUnitMap.endsDesc {g g' : D ⟶ (grids R).obj j} (h : IsUnitMap g) (h' : IsUnitMap g') :
    IsUnitMap (endsDesc g g') := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨t', rfl⟩ := h'
  exact ⟨CircleCore.endsDesc t t', endsDesc_comp _ _ _⟩

theorem IsGroupedRow.endsDesc {ι : Type} [DecidableEq ι] {γ : Fin m → ι} {a : SimplexCategory}
    {b : SimplexCategoryᵒᵖ} {s : ι → (a ⟶ ⦋1⦌)} {g g' : D ⟶ (grids R).obj ((m : ℕ), op ⦋1⦌, b)}
    {y y' : D ⟶ (grids R).obj ((m : ℕ), op a, b)} (h : IsGroupedRow γ s g y)
    (h' : IsGroupedRow γ s g' y') : IsGroupedRow γ s (endsDesc g g') (endsDesc y y') where
  group j := by rw [endsDesc_comp, endsDesc_comp, h.group, h'.group]
  column α := by rw [endsDesc_comp, endsDesc_comp, h.column, h'.column]

end Ends

variable (x) in
include x in
/-- **States in a row are joined by paths** if they belong to the same states. -/
theorem exists_rowStates_path {M : ℕ} (hR : IsStrictTarget R) (hc : IsConstantOnClusters f M)
    (hm : m ≤ M) (hN : Y.bordism 0 = N)
    (hs : ∀ j, (s j).toOrderHom 0 = 0 ∧ (s j).toOrderHom (Fin.last _) = 1)
    (X : ∀ i, RowStates f (fun _ : Fin 1 => v i) (toPoint D) q) :
    ∃ H : RowStates f v (cylinderParameter D 1) (cylinderPoint D 1 ≫ q),
      ∀ i, cylinderIncl D i ≫ H.cell = (X i).cell := by
  have hι (i : Fin 2) : Function.Injective fun _ : Fin 1 => i := fun _ _ _ => Subsingleton.elim _ _
  have hu (i) := cylinderIncl_cellMap (D := D) (f := f) (Colouring.spatial_members v (hι i))
  have hq (i) : cylinderIncl D i ≫ (cylinderPoint D 1 ≫ q) ≫ fillingsι _ = q ≫ fillingsι _ := by
    rw [Category.assoc, cylinderIncl_point_assoc]
  obtain ⟨H, hH, -⟩ := exists_rowStates x (γ := id) hR hc hm hN hs v (cylinderParameter D 1)
    (cylinderPoint D 1 ≫ q) (cylinderEnds D) (y := endsDesc (X 0).cell (X 1).cell)
    (by
      rw [cylinderEnds_comp, hq, hq]
      exact (X 0).isRow.endsDesc (X 1).isRow)
    ((endsDesc_comp _ _ _).symm ▸ (X 0).low.endsDesc (X 1).low) (by
      rw [cylinderEnds_comp, endsDesc_comp]
      exact congrArg₂ endsDesc ((X 0).upper.trans (hu 0).symm) ((X 1).upper.trans (hu 1).symm))
  refine ⟨H, fun i => (cylinderIncl_comp hH i).trans ?_⟩
  fin_cases i <;> rfl

end Path

end AdditionalLemmas.CircleCore

end
