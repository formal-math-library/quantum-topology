/-
States in two colours in a sheet over two families of surfaces.
-/
import Canon.Lemmas.CircleCore.Labels.PlanarColumns
import Canon.Lemmas.CircleCore.States.StateLabels

/-!
# States in two colours

A planar surface in two colours lies in the wells of a sheet with a middle level, the first colour
on the left and the second one on the right. States on it are states in the sheet.

## Main definitions and results

* `AdditionalLemmas.CircleCore.fillPairStates`: states in two colours, for sheets with one column.
* `AdditionalLemmas.CircleCore.IsRow.pairStates`: states in two colours, for rows of columns.
* `AdditionalLemmas.CircleCore.Colouring.IsSplit.base_pairCell`: the surfaces below a sheet with a middle
  level.
* `AdditionalLemmas.CircleCore.Colouring.IsSplit.isRow_base`,
  `AdditionalLemmas.CircleCore.Colouring.IsSplit.cellMap_base`: their values.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open SegalGamma (ofFun)
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {a b l m : ℕ} {W : NUpleSimplicialSpace.{0} 1}

section States

variable (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))

/-- **States in a row in two colours** as states in a sheet. -/
def IsRow.pairStates {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)}
    {v : W ⟶ (grids R).obj ((m : ℕ), op ⦋1⦌, op ⦋b + 1⦌)}
    {y : W ⟶ (grids R).obj ((m : ℕ), op ⦋a⦌, op ⦋b + 1⦌)} (h : IsRow s v y)
    (low : IsUnitMap (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)))
    (g : @Quiver.Hom SegalGamma _ m (2 : ℕ)) {t : W ⟶ (grids R).obj ((2 : ℕ), op ⦋a⦌, op ⦋b⦌)}
    (ht : (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (δ 0).op)) ≫ (grids R).map (g ×ₘ 𝟙 _ ×ₘ 𝟙 _) = t) :
    PairStates x a b t where
  cell := y ≫ (grids R).map (g ×ₘ 𝟙 _ ×ₘ 𝟙 _)
  upper := (map_comp_map_eq (label_comp_step _ _)).trans ht
  low := by
    refine Eq.trans (map_comp_map_eq (label_comp_step _ _)) ?_
    exact (low.comp_map g _).eq_constAt h₀ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  wall l := by
    refine IsUnitMap.eq_constAt h₀ ?_ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have e := comp_map_comp_map y (g ×ₘ 𝟙 (op ⦋a⦌) ×ₘ 𝟙 (op ⦋b + 1⦌)) (𝟙 _ ×ₘ l.op ×ₘ 𝟙 _)
      (h := g ×ₘ l.op ×ₘ 𝟙 _) (Prod.ext (Category.comp_id _)
        (Prod.ext (Category.id_comp _) (Category.comp_id _)))
    exact e.symm ▸ h.isUnitMap g l

include h₀ in
/-- A constant cell in two colours without a member. -/
theorem constHom_unitObj_eq (a b : SimplexCategoryᵒᵖ) : constHom
    (unitObj (exists_unique_of_subsingleton x h₀) _) W = constAt x (ofFun (m' := 2) ![0]) a b W :=
  (comp_map_eq_constHom (exists_unique_of_subsingleton x h₀) (toPoint W ≫ ColumnSystem.gridPoint x)
    (ofFun (m' := 2) ![0]) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) _).symm

/-- **States on surfaces in two colours** as states in a sheet. -/
def fillPairStates {s : (Discs.Bord 2 b).Obj} (q : W ⟶ Fill f s)
    {t : W ⟶ (grids R).obj ((2 : ℕ), op ⦋1⦌, op ⦋b⦌)}
    (ht : constHom (objMap ((gridsHom f).app _) s) W = t) : PairStates x 1 b t where
  cell := q ≫ fillingsι _
  upper := (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_face _)).trans
    ((comp_constHom _ _).trans ht))
  low := (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_row _ _)).trans
    ((comp_constHom _ _).trans (constHom_unitObj_eq h₀ _ _)))
  wall v := by
    obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i := ⟨v.toOrderHom 0, by
      ext j : 3
      obtain rfl := Fin.fin_one_eq_zero j
      rfl⟩
    exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_side _ _ i)).trans
      ((comp_constHom _ _).trans (constHom_unitObj_eq h₀ _ _)))

end States

namespace Colouring

variable {Z : Stack b} {Y : Colouring Z 2} {s : Fin 2 → (⦋a⦌ ⟶ ⦋1⦌)} {G : Y.Ground}
  {S : Middle (Y.site s G)}

variable (Y S) in
/-- The first colour lies on the left of the middle level, and the second one on the right. -/
structure IsSplit : Prop where
  left : ∀ q ∈ Y.part 0, q.1 ≤ S.lo
  right : ∀ q ∈ Y.part 1, S.hi ≤ q.1

namespace IsSplit

variable (h : Y.IsSplit S)

include h

theorem leftSite_pit : S.leftSite.pit = Y.part 0 := by
  ext q
  refine ⟨fun hq => ?_, fun hq => ⟨mem_iUnion.2 ⟨0, hq⟩, h.left q hq⟩⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq.1
  fin_cases β
  · exact hβ
  · exact (((h.right q hβ).trans hq.2).not_gt (S.lo_lt.trans S.lt_hi)).elim

theorem rightSite_pit : S.rightSite.pit = Y.part 1 := by
  ext q
  refine ⟨fun hq => ?_, fun hq => ⟨mem_iUnion.2 ⟨1, hq⟩, h.right q hq⟩⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq.1
  fin_cases β
  · exact ((le_trans hq.2 (h.left q hβ)).not_gt (S.lo_lt.trans S.lt_hi)).elim
  · exact hβ

/-- The surface of the first colour is that over the left pits. -/
theorem isPiece_left : Z.IsPiece S.leftSite.pit (Y.stack 0) := by
  rw [h.leftSite_pit]
  exact ⟨Y.c_eq 0, Y.agree 0, Y.isInside 0⟩

/-- The surface of the second colour is that over the right pits. -/
theorem isPiece_right : Z.IsPiece S.rightSite.pit (Y.stack 1) := by
  rw [h.rightSite_pit]
  exact ⟨Y.c_eq 1, Y.agree 1, Y.isInside 1⟩

/-- **The surfaces below a sheet** with a middle level are those of the colours. -/
theorem base_pairCell (u : Fin (l + 1) → (Z.pair S).space.carrier) :
    (Stack.pairCell h.isPiece_left h.isPiece_right u).base =
      (Y.members fun r => (S.isPart_over Y.isInside_iUnion).map (u r)).toTuple := by
  let v (r : Fin (l + 1)) : (Z.over (Y.site s G)).space.carrier :=
    (S.isPart_over Y.isInside_iUnion).map (u r)
  have hI : (Pits.line v).I = (Pits.outer u (Stack.lowerLevels a b)).I := by
    refine (congrArg Sheet.I ((S.isPart_over Y.isInside_iUnion).outer_map u _)).trans ?_
    exact congrArg (fun g => (Pits.outer u g).I) (funext fun i =>
      (Stack.levelMap_last_comp a b i).symm)
  have hv : HasGraph (Y.members v) (Pits.outer u (Stack.lowerLevels a b)).I
      fun β _ q t => (Y.stack β).M q = t := ⟨hI, fun _ _ _ _ _ => Iff.rfl⟩
  refine (Stack.hasGraph_floorFamily h.isPiece_left h.isPiece_right u).gamma_eq hv
    fun j p x t ht => ?_
  have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u p).1 := ((Z.pair S).space.mix u p).2
  have ht' : t 1 ∈ Icc (Z.c 0) (Z.c (Fin.last b) + 1) :=
    Ioo_subset_Icc_self (level_mem (Stack.isCutAt_line v) (hI.symm ▸ ht))
  have key (β : Fin 2) : (Y.stack β).M (x, t 0) = t 1 ↔
      (x, t 0) ∈ Y.part β ∧ ((Z.pair S).space.mix u p).1.2 (x, t 0) = t 1 :=
    (Y.eq_iff ht').trans (and_congr_right fun hq =>
      ((Stack.agree_pair H).eq_iff (mem_iUnion.2 ⟨β, hq⟩) ht').symm)
  fin_cases j
  · refine (key 0).trans ?_
    simp [Fin.exists_fin_succ, ofFun, Stack.floorPoints, h.leftSite_pit]
  · refine (key 1).trans ?_
    simp [Fin.exists_fin_succ, ofFun, Stack.floorPoints, h.rightSite_pit]

variable {M : ℕ} (hc : IsConstantOnClusters f M) (hM : 2 ≤ M)

include hc hM

/-- **The value of the surfaces below a sheet** is a row with their values in its columns. -/
theorem isRow_base (hs : ∀ β, (s β).toOrderHom 0 = 0 ∧ (s β).toOrderHom (Fin.last _) = 1)
    (u : Fin (l + 1) → (Z.pair S).space.carrier) :
    IsRow s (constHom (objMap ((gridsHom f).app _) (Y.bordism 0)) _)
      (cellMap f (Stack.pairCell h.isPiece_left h.isPiece_right u).base) := by
  rw [h.base_pairCell u, ← cellMap_bordism]
  exact isGroupedRow_members (γ := id) _ hc hM hs

end IsSplit

/-- The value of the surfaces below a sheet with one column. -/
theorem IsSplit.cellMap_base {M : ℕ} (hc : IsConstantOnClusters f M) (hM : 2 ≤ M)
    {S : Middle (Y.site (fun _ => 𝟙 ⦋1⦌) G)} (h : Y.IsSplit S)
    (u : Fin (l + 1) → (Z.pair S).space.carrier) :
    cellMap f (Stack.pairCell h.isPiece_left h.isPiece_right u).base =
      constHom (objMap ((gridsHom f).app _) (Y.bordism 0)) _ :=
  (h.isRow_base hc hM (fun _ => ⟨rfl, rfl⟩) u).eq

end Colouring

end AdditionalLemmas.CircleCore

end
