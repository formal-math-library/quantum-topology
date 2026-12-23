/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.RowCharts
import Canon.Lemmas.CircleCore.States.SurfaceValues

/-!
# Paths of states in a row

The columns of a sheet with states in a row are sheets over the surfaces of some of the colours.
Any two sheets over the same surface, with the same states in a row, are joined by a path over the
straight paths of their columns.

## Main results

* `AdditionalLemmas.CircleCore.RowStates.label_comp_restrict`: the columns.
* `AdditionalLemmas.CircleCore.exists_map_label`: the path.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open CartesianMonoidalCategory (lift)
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {a b l m : ℕ} {D D' : NUpleSimplicialSpace.{0} 1}
  {N : (Discs.Bord m b).Obj} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {p : D ⟶ (Functor.const _).obj Δ[l]}
  {q : D ⟶ Fill f N}

section States

variable {Z : Stack b} {Y : Colouring Z m} {P : Y.Ground}
  {u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier} (X : RowStates f u p q) (e : D' ⟶ D)
  {p' : D' ⟶ (Functor.const _).obj Δ[l]} {q' : D' ⟶ Fill f N} (hp : e ≫ p = p') (hq : e ≫ q = q')

theorem IsUnitMap.precomp {X X' : NUpleSimplicialSpace.{0} 1} {j : SegalGamma}
    {y : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {g : X ⟶ (grids R).obj (j, y)} (h : IsUnitMap g)
    (e : X' ⟶ X) : IsUnitMap (e ≫ g) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨e ≫ t, Category.assoc _ _ _⟩

/-- States in a row for other parameters. -/
def RowStates.comp : RowStates f u p' q' where
  cell := e ≫ X.cell
  isRow := hq ▸ (Category.assoc e q _).symm ▸ X.isRow.comp e
  low := (Category.assoc e X.cell _).symm ▸ X.low.precomp e
  upper := (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) X.upper).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)))

theorem RowStates.states_cell (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) :
    (X.states (x := x) h₀).cell =
      X.cell ≫ (grids R).map (mergeHom m ×ₘ 𝟙 (op ⦋a⦌) ×ₘ 𝟙 (op ⦋b + 1⦌)) := rfl

theorem RowStates.comp_label (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (hf : IsConstantOnSheets f x) : e ≫ X.label h₀ hf = (X.comp e hp hq).label h₀ hf := by
  subst hp hq
  exact WellCell.comp_label hf _ e ((congrArg (e ≫ ·) (X.states_cell h₀)).trans
    ((Category.assoc _ _ _).symm.trans ((X.comp e rfl rfl).states_cell h₀).symm))

end States

namespace Chart

variable {c c' : Chart N}

/-- States in a row in the same sheets with other pits. -/
def rowStates {u : Fin (l + 1) → c.Rows s} {u' : Fin (l + 1) → c'.Rows s}
    (hu : ∀ r, (u r).1 = (u' r).1) (X : RowStates f u p q) : RowStates f u' p q where
  cell := X.cell
  isRow := X.isRow
  low := X.low
  upper := X.upper.trans (congrArg (p ≫ cellMap f ·)
    (Colouring.members_congr (c.bordism_eq.trans c'.bordism_eq.symm) hu))

theorem label_rowStates {u : Fin (l + 1) → c.Rows s} {u' : Fin (l + 1) → c'.Rows s}
    (hu : ∀ r, (u r).1 = (u' r).1) (X : RowStates f u p q)
    (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (hf : IsConstantOnSheets f x) :
    (rowStates hu X).label h₀ hf = X.label h₀ hf :=
  WellCell.label_ext hf (((rowStates hu X).states_cell h₀).trans (X.states_cell h₀).symm)
    (congrArg (p ≫ cellMap f ·) (Stack.cell_floor_congr _ _ hu rfl fun _ _ ht =>
      Colouring.total_iff_of_bordism_eq (c.bordism_eq.trans c'.bordism_eq.symm) ht).symm)
    (congrArg (p ≫ cellMap f ·) (Stack.cell_sheet_congr _ _ hu).symm)

end Chart

/-- The map of a point of a family, for given parameters. -/
theorem SimplexFamily.cylinderLift_comp_map {C : Type*} {W Y : NUpleSimplicialSpace.{0} 1}
    (F : SimplexFamily C W Y) (c : C) (q : D ⟶ W) :
    cylinderLift (toPoint D) q ≫ F.map (fun _ : Fin 1 => c) = q ≫ F.obj c := by
  ext K : 2
  refine Eq.trans (congrArg (· ≫ (F.map fun _ : Fin 1 => c).app K) ?_) (Category.assoc _ _ _)
  refine CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  exact (CartesianMonoidalCategory.lift_snd _ _).trans (by simp)

/-- The path between two points of a family, for given parameters. -/
theorem SimplexFamily.pathOf_comp_eq {C : Type*} {W W' Y Y₂ : NUpleSimplicialSpace.{0} 1}
    {F : SimplexFamily C W Y} {c c' : C} {G : cylinder D ⟶ Y₂} {g : Y₂ ⟶ Y} {q : D ⟶ W'}
    {r : W' ⟶ W} {v : Fin 2 → C} (hv : v = ![c, c'])
    (h : G ≫ g = cylinderLift (cylinderParameter D 1) ((cylinderPoint D 1 ≫ q) ≫ r) ≫ F.map v)
    {t : D.Obj} {w : W.Obj} (hw : objMap (q ≫ r) t = w) :
    pathOf (Z := Y₂.obj (op (zeroIndex 1))) (objMap (cylinderPath G) t) ≫ g.app _ =
      F.pathAt c c' w := by
  subst hv hw
  refine (congrArg (· ≫ g.app _) (pathOf_curry _ _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (fun k => lift (𝟙 _) (SSet.const t) ≫ k.app (op (zeroIndex 1))) h).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (F.map ![c, c']).app _) ?_))))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [cylinderLift, cylinderParameter]
  · simp only [cylinderLift, cylinderPoint, Category.assoc, CartesianMonoidalCategory.lift_snd,
      NatTrans.comp_app, CartesianMonoidalCategory.lift_snd_assoc]
    exact SSet.const_comp t ((q ≫ r).app (op (zeroIndex 1)))

/-- The morphism of a path over the straight path between two points of a cover. -/
theorem SimplexCover.heq_iso_of_path {I V : Type*} {W Y Y₂ : NUpleSimplicialSpace.{0} 1}
    {S : SimplexCover I V W Y} {i : I} {c c' : S.carrier i} {w : W.Obj} {g : Y₂ ⟶ Y}
    {γ : Δ[1] ⟶ Y₂.obj (op (zeroIndex 1))} {L L' : Y₂.Obj}
    (e₀ : intervalVertex 0 ≫ γ = SSet.const L) (e₁ : intervalVertex 1 ≫ γ = SSet.const L')
    (hγ : γ ≫ g.app _ = (S.family i).pathAt c c' w)
    (k₀ : objMap g L = objMap ((S.family i).obj c) w)
    (k₁ : objMap g L' = objMap ((S.family i).obj c') w) :
    HEq ((hoCat.map g).map (pathHom (X := Y₂) γ e₀ e₁))
      (SimplexCover.iso (S := S) (c := c) (d := c') (w := w) rfl rfl).hom := by
  have key {l l' : Y.Obj} (h₀ : objMap g L = l) (h₁ : objMap g L' = l')
      (h₀' : objMap ((S.family i).obj c) w = l) (h₁' : objMap ((S.family i).obj c') w = l') :
      HEq ((hoCat.map g).map (pathHom (X := Y₂) γ e₀ e₁))
        (SimplexCover.iso (S := S) h₀' h₁').hom := by
    subst h₀ h₁
    rw [SimplexCover.iso_same]
    exact heq_of_eq ((map_pathHom g γ e₀ e₁ (hγ ▸ (S.family i).vertex_comp_pathAt 0 h₀')
      (hγ ▸ (S.family i).vertex_comp_pathAt 1 h₁')).trans (pathHom_congr hγ _ _))
  exact key k₀ k₁ rfl rfl

section Columns

variable (h : IsAdapted f x) {c : Chart N} {N' : (Discs.Bord 1 b).Obj} {γ : Fin m → Fin 2}
  (hN : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N = N') {φ : ⦋1⦌ ⟶ ⦋a⦌}
  (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then 1 else 0)

/-- The columns of a sheet, as sheets over the surfaces of some of the colours. -/
abbrev Chart.over (u : c.Rows s) : SheetOver N' :=
  ⟨c.fold hN, c.column hN hφ u⟩

/-- **The columns of the label** of a sheet with states in a row. -/
theorem RowStates.label_comp_restrict {u : c.Rows s}
    (X : RowStates f (fun _ : Fin 1 => u) (toPoint D) q) :
    X.label h.target.point h.sheets ≫ ColumnSystem.restrict φ =
      (q ≫ Fill.fold f (SegalGamma.ofFun γ) hN) ≫ (Chart.over hN hφ u).label h :=
  (X.label_column h.target.point h.sheets h.clusters (by norm_num) (c.fold hN).bordism_eq
    (c.isFold_fold hN) subset_rfl hφ hN).trans (SimplexFamily.cylinderLift_comp_map _ _ _)

/-- **Two choices of states in a row are joined** over the change of the columns. -/
theorem exists_map_label (hm : m ≤ 3)
    (hs : ∀ β, (s β).toOrderHom 0 = 0 ∧ (s β).toOrderHom (Fin.last _) = 1) {u v : c.Rows s}
    (X : RowStates f (fun _ : Fin 1 => u) (toPoint D) q)
    (X' : RowStates f (fun _ : Fin 1 => v) (toPoint D) q) (t : D.Obj) :
    ∃ ψ : hoCat.mk (objMap (X.label h.target.point h.sheets) t) ⟶
        hoCat.mk (objMap (X'.label h.target.point h.sheets) t),
      ∀ {N' : (Discs.Bord 1 b).Obj} {γ : Fin m → Fin 2}
        (hN : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N = N') {φ : ⦋1⦌ ⟶ ⦋a⦌}
        (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then 1 else 0) {t' : (Fill f N').Obj},
        objMap (q ≫ Fill.fold f (SegalGamma.ofFun γ) hN) t = t' →
          HEq ((hoCat.map (ColumnSystem.restrict φ)).map ψ)
            ((Chart.over hN hφ u).changeAt h (Chart.over hN hφ v) t').hom := by
  obtain ⟨H, hH⟩ := exists_rowStates_path x h.target h.clusters hm c.bordism_eq hs (v := ![u, v])
    fun i => match i with
      | 0 => X
      | 1 => X'
  have e₀ := vertex_comp_pathOf_objMap ((cylinderPath_ev _ 0).trans
    (H.incl_label h.target.point h.sheets 0 X (hH 0))) t
  have e₁ := vertex_comp_pathOf_objMap ((cylinderPath_ev _ 1).trans
    (H.incl_label h.target.point h.sheets 1 X' (hH 1))) t
  refine ⟨pathHom _ e₀ e₁, fun {N' γ} hN {φ} hφ {t'} ht => ?_⟩
  have hv : (fun r => (c.isFold_fold hN).column subset_rfl hφ (![u, v] r)) =
      ![c.column hN hφ u, c.column hN hφ v] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine SimplexCover.heq_iso_of_path (S := h.cover N') e₀ e₁
    (SimplexFamily.pathOf_comp_eq hv (H.label_column h.target.point h.sheets h.clusters
      (by norm_num) (c.fold hN).bordism_eq (c.isFold_fold hN) subset_rfl hφ hN) ht) ?_ ?_
  · exact (congrArg (fun k => objMap k t) (X.label_comp_restrict h hN hφ)).trans
      (congrArg (objMap ((Chart.over hN hφ u).label h)) ht)
  · exact (congrArg (fun k => objMap k t) (X'.label_comp_restrict h hN hφ)).trans
      (congrArg (objMap ((Chart.over hN hφ v).label h)) ht)

end Columns

end AdditionalLemmas.CircleCore

end
