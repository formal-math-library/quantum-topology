/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Labels.ColumnParts
import Canon.Lemmas.CircleCore.States.PairStates
import Canon.Lemmas.CircleCore.States.RowLabels
import Canon.Lemmas.CircleCore.States.SomeColours
import Canon.Lemmas.CircleCore.States.SurfaceValues

/-!
# All sheets over a surface in two colours

A planar surface may have two colours, one on the left and one on the right. The sheets over it with
a middle level between the colours have labels, which depend on the sheets alone.

## Main definitions

* `AdditionalLemmas.CircleCore.PairChart s`: a height, pits and a middle level for the surface `s`.
* `AdditionalLemmas.CircleCore.PairChart.labels`: the labels of the sheets over a surface with states.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {b l : ℕ}

section Colours

variable {m : ℕ} {Z : Stack b}

/-- A sheet over a surface in one colour, given with other lines beside it. -/
theorem Stack.isSurface_colouring {P : Set (ℝ × ℝ)} (hZ : Z.IsInside P) (hP : IsCompact P)
    (hP' : P ⊆ plate) {G : (Z.colouring hZ hP hP').Ground} {X : Site 1}
    {c : (∀ i : Fin 3, Fin (steps 1 (b + 1) i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}
    (hc : (Z.over X).IsSurface c) (hX : X.pit = P) (hG : G.1 ⊆ X.ground) (hR : X.R ≤ 1)
    (h₀ : P ⊆ X.right 0) (h₁ : P ⊆ X.left 1) :
    (Z.over ((Z.colouring hZ hP hP').site (fun _ => 𝟙 ⦋1⦌) G)).IsSurface c :=
  isSurface_of_subset hc (hX.trans (iUnion_const (ι := Fin 1) P).symm).subset hG hR
    { lt := hc.lt
      mono := hc.mono
      left := fun j q hq => by
        obtain ⟨β, hj, hq'⟩ := mem_iUnion₂.1 hq
        obtain rfl : j = 1 := hj
        exact hc.left 1 q (h₁ hq')
      right := fun j q hq => by
        obtain ⟨β, hj, hq'⟩ := mem_iUnion₂.1 hq
        obtain rfl : j = 0 := hj
        exact hc.right 0 q (h₀ hq') } rfl
    (agree_self (Z.contDiff.differentiable (by simp))) (hX ▸ hZ)

namespace Colouring

variable (Y : Colouring Z m) {γ : Fin m → Fin 2}

/-- The surface of one of the colours. -/
def single (β : Fin m) : Colouring (Y.stack β) 1 :=
  (Y.stack β).colouring (Y.isInside β) (Y.isCompact β) (Y.subset β)

theorem isFold_single {β : Fin m} (hγ : ∀ β', γ β' = 1 ↔ β' = β) : Y.IsFold (Y.single β) γ where
  c_eq := Y.c_eq β
  part j := by
    obtain rfl := Fin.fin_one_eq_zero j
    simp [single, Stack.colouring, hγ]
  graph j q t _ := by
    obtain rfl := Fin.fin_one_eq_zero j
    exact ⟨fun h => ⟨β, (hγ β).2 rfl, h⟩, fun ⟨β', h, h'⟩ => (hγ β').1 h ▸ h'⟩

/-- The surfaces of all colours as one colour. -/
def merge : Colouring Z 1 :=
  Z.colouring Y.isInside_iUnion (isCompact_iUnion Y.isCompact) (iUnion_subset Y.subset)

theorem isFold_merge (hγ : ∀ β, γ β = 1) : Y.IsFold Y.merge γ where
  c_eq := rfl
  part j := by
    obtain rfl := Fin.fin_one_eq_zero j
    simp [merge, Stack.colouring, hγ]
  graph j q t ht := by
    obtain rfl := Fin.fin_one_eq_zero j
    exact (Y.eq_iff_exists (Ioo_subset_Icc_self ht)).trans
      (exists_congr fun β => (and_iff_right (hγ β)).symm)

end Colouring

end Colours

/-- The bordism `s` in two colours as the surface of a height, with pits round its colours and a
middle level between them. -/
structure PairChart (s : (Discs.Bord 2 b).Obj) extends Chart s where
  /-- The middle level. -/
  middle : Middle (colouring.site (fun _ => 𝟙 ⦋1⦌) ground)
  isSplit : colouring.IsSplit middle

namespace PairChart

variable {s : (Discs.Bord 2 b).Obj} (i j : PairChart s)

/-- The sheets over the surface. -/
abbrev Sheets : Type := (i.stack.pair i.middle).space.carrier

/-- Families of sheets over the surface. -/
def cell (u : Fin (l + 1) → i.Sheets) : PairCell 1 b l :=
  Stack.pairCell i.isSplit.isPiece_left i.isSplit.isPiece_right u

variable {i j} in
/-- The cells depend on the sheets alone. -/
theorem cell_congr {u : Fin (l + 1) → i.Sheets} {v : Fin (l + 1) → j.Sheets}
    (h : ∀ r, (u r).1 = (v r).1) : i.cell u = j.cell v :=
  Stack.pairCell_congr i.isSplit.isPiece_left i.isSplit.isPiece_right u j.isSplit.isPiece_left
    j.isSplit.isPiece_right rfl h

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {M : ℕ} (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
  (hf : IsConstantOnSheets f x) (hc : IsConstantOnClusters f M) (hM : 2 ≤ M)

theorem fillPairStates_cell {W : NUpleSimplicialSpace.{0} 1} (q : W ⟶ Fill f s)
    {t : W ⟶ (grids R).obj ((2 : ℕ), op ⦋1⦌, op ⦋b⦌)}
    (ht : constHom (objMap ((gridsHom f).app _) s) W = t) :
    (fillPairStates (x := x) h₀ q ht).cell = q ≫ fillingsι _ := rfl

include hc hM in
/-- The value of the surfaces below the sheets. -/
theorem constHom_eq_base {W : NUpleSimplicialSpace.{0} 1} (p : W ⟶ (Functor.const _).obj Δ[l])
    (u : Fin (l + 1) → i.Sheets) :
    constHom (objMap ((gridsHom f).app _) s) W = p ≫ cellMap f (i.cell u).base := by
  rw [cell, i.isSplit.cellMap_base hc hM u, comp_constHom, i.bordism_eq]

/-- **The labels of the sheets over a surface with states.** -/
def labels : SimplexFamily i.Sheets (Fill f s) ((labelledPairs b).space x ⦋1⦌) where
  map {l} u := (i.cell u).label hf (cylinderParameter _ l)
    (fillPairStates h₀ (cylinderPoint _ l) (i.constHom_eq_base hc hM _ u))
  face {l} u k := by
    have h {m b : ℕ} {T : BordFamily m 1 b (l + 1)} {T' : BordFamily m 1 b l}
        (e : StableStrTuple.spatial k.succAbove T = T') :
        simplexAct (Fill f s) (δ k) ≫ cylinderParameter _ (l + 1) ≫ cellMap f T =
          cylinderParameter _ l ≫ cellMap f T' :=
      (simplexAct_cellMap _ _).trans (congrArg (cylinderParameter _ _ ≫ cellMap f ·) e)
    have hk := Fin.succAbove_right_injective (p := k)
    refine labelledPairs.hom_ext ?_ (h (Stack.spatial_floor _ _ u hk))
      (h (Stack.spatial_lower _ _ u hk)) (h (Stack.spatial_sheet _ _ u hk))
      (h (Stack.spatial_rim _ _ u hk)) (h (Stack.spatial_side _ _ u hk))
    exact congrArg (· ≫ fillingsι _) (simplexAct_point (δ k))

variable {i j} in
/-- The labels depend on the sheets alone. -/
theorem labels_congr {u : Fin (l + 1) → i.Sheets} {v : Fin (l + 1) → j.Sheets}
    (h : ∀ r, (u r).1 = (v r).1) :
    (i.labels h₀ hf hc hM).map u = (j.labels h₀ hf hc hM).map v :=
  PairCell.label_congr hf (cell_congr h)
    ((fillPairStates_cell h₀ _ _).trans (fillPairStates_cell h₀ _ _).symm)

section Folds

variable {s' : (Discs.Bord 1 b).Obj}

/-- The surface on the left. -/
def left (hs : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s = s') : Chart s' where
  stack := i.colouring.stack 0
  colouring := i.colouring.single 0
  bordism_eq := ((i.colouring.isFold_single (by decide)).bordism_eq i.bordism_eq).symm.trans hs
  ground := ⟨i.ground, (iUnion_const (ι := Fin 1) (i.colouring.part 0)).subset.trans
    ((subset_iUnion _ 0).trans i.ground.2.1), i.ground.2.2⟩

/-- The surface on the right. -/
def right (hs : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s = s') : Chart s' where
  stack := i.colouring.stack 1
  colouring := i.colouring.single 1
  bordism_eq := ((i.colouring.isFold_single (by decide)).bordism_eq i.bordism_eq).symm.trans hs
  ground := ⟨i.ground.1 ∩ {q | i.middle.hi ≤ q.1},
    (iUnion_const (ι := Fin 1) (i.colouring.part 1)).subset.trans fun q hq =>
      ⟨i.ground.2.1 (mem_iUnion.2 ⟨1, hq⟩), i.isSplit.right q hq⟩,
    inter_subset_left.trans i.ground.2.2⟩

/-- The surfaces on both sides. -/
def both (hs : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s = s') : Chart s' where
  stack := i.stack
  colouring := i.colouring.merge
  bordism_eq := ((i.colouring.isFold_merge (by decide)).bordism_eq i.bordism_eq).symm.trans hs
  ground := ⟨i.ground, (iUnion_const (ι := Fin 1) _).subset.trans i.ground.2.1, i.ground.2.2⟩

variable (u : i.Sheets)

/-- The sheet over the surface on the left. -/
def leftSheet (hs : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s = s') :
    (i.left hs).Sheets :=
  ⟨((i.middle.leftMiddle.isPart_over i.isSplit.isPiece_left.isInside).map
      ((i.middle.isPart_left i.isSplit.isPiece_left).isPart_pair.map u)).1,
    Stack.isSurface_colouring _ _ _ (Subtype.prop _) i.isSplit.leftSite_pit subset_rfl le_rfl
      (fun _ hq => mem_iUnion₂.2 ⟨0, rfl, hq⟩) fun _ hq => mem_iUnion₂.2 ⟨0, rfl, hq⟩⟩

/-- The sheet over the surface on the right. -/
def rightSheet (hs : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s = s') :
    (i.right hs).Sheets :=
  ⟨((i.middle.isPart_right i.isSplit.isPiece_right).map u).1,
    Stack.isSurface_colouring _ _ _ (Subtype.prop _) i.isSplit.rightSite_pit subset_rfl le_rfl
      (fun _ hq => mem_iUnion₂.2 ⟨1, rfl, hq⟩) fun _ hq => mem_iUnion₂.2 ⟨1, rfl, hq⟩⟩

/-- The sheet over the surfaces on both sides. -/
def bothSheet (hs : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s = s') :
    (i.both hs).Sheets :=
  ⟨((i.middle.isPart_over i.colouring.isInside_iUnion).map u).1,
    Stack.isSurface_colouring _ _ _ (Subtype.prop _) rfl subset_rfl le_rfl
      (fun q hq => by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
        exact mem_iUnion₂.2 ⟨β, rfl, hβ⟩) fun q hq => by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
        exact mem_iUnion₂.2 ⟨β, rfl, hβ⟩⟩

section Values

theorem flatten_sdiff_self {k : Fin 3 → ℕ} {G : Pits k} {P : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} :
    Pits.flatten G (P \ P) w = w :=
  funext fun _ => Pits.flatten_of_notMem fun h => h.2 h.1

theorem leftSheet_val (hs : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s = s') :
    (i.leftSheet u hs).1 =
      (fun n m => u.1.1 n (levelMap 1 (δ (Fin.last (b + 1)).castSucc) n m),
        fun q => if (u.1.1 1 (Fin.last (b + 1)).castSucc).2 < (i.stack.pair i.middle).plain u.1.2 q
          then u.1.2 q else (i.stack.pair i.middle).plain u.1.2 q) := by
  refine Prod.ext rfl (flatten_sdiff_self.trans (funext fun q => ?_))
  refine Eq.trans ?_ (Stack.flatten_right_eq u.2)
  exact congrFun (congrArg (fun P => Pits.flatten _ P u.1.2) i.middle.pit_diff_leftSite) q

theorem rightSheet_val (hs : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s = s') :
    (i.rightSheet u hs).1 =
      (fun n m => u.1.1 n (levelMap 1 (δ (Fin.last (b + 2))) n m),
        fun q => if (u.1.1 1 (Fin.last (b + 1)).castSucc).2 < (i.stack.pair i.middle).plain u.1.2 q
          then (i.stack.pair i.middle).plain u.1.2 q else u.1.2 q) := by
  refine Prod.ext rfl (funext fun q => ?_)
  refine Eq.trans ?_ (Stack.flatten_left_eq u.2)
  exact congrFun (congrArg (fun P => Pits.flatten _ P u.1.2) i.middle.pit_diff_rightSite) q

theorem bothSheet_val (hs : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s = s') :
    (i.bothSheet u hs).1 =
      (fun n m => u.1.1 n (levelMap 1 (δ (Fin.last (b + 1)).castSucc) n m), u.1.2) :=
  Prod.ext rfl flatten_sdiff_self

variable {u} {j : PairChart s} {v : j.Sheets} (e : u.1 = v.1)

include e

/-- The sheet over the surface on the left depends on the whole sheet alone. -/
theorem leftSheet_congr (hs : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s = s') :
    (i.leftSheet u hs).1 = (j.leftSheet v hs).1 := by
  rw [leftSheet_val, leftSheet_val, e]
  rfl

/-- The sheet over the surface on the right depends on the whole sheet alone. -/
theorem rightSheet_congr (hs : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s = s') :
    (i.rightSheet u hs).1 = (j.rightSheet v hs).1 := by
  rw [rightSheet_val, rightSheet_val, e]
  rfl

/-- The sheet over the surfaces on both sides depends on the whole sheet alone. -/
theorem bothSheet_congr (hs : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s = s') :
    (i.bothSheet u hs).1 = (j.bothSheet v hs).1 := by
  rw [bothSheet_val, bothSheet_val, e]

end Values

variable {u}

theorem whiskerRight_eq_cylinderLift {W W' : NUpleSimplicialSpace.{0} 1} (k : W ⟶ W') :
    Functor.whiskerRight k (tensorLeft (Δ[l] : SSet.{0})) =
      cylinderLift (cylinderParameter W l) (cylinderPoint W l ≫ k) := by
  ext K : 2
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (whiskerLeft_fst _ _).trans (lift_fst _ _).symm
  · exact (whiskerLeft_snd _ _).trans (lift_snd _ _).symm

variable {h₀ hf hc hM i} in
/-- Maps of labels come from maps of cells with any states. -/
theorem isMap_of_label {γ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
    {hs : objMap (gridsMap γ (𝟙 _) (𝟙 _)) s = s'} {c : Chart s'}
    {g : (labelledPairs b).space x ⦋1⦌ ⟶ (labelledWells b).space x ⦋1⦌} {ψ : i.Sheets → c.Sheets}
    (hg : ∀ {l} (u : Fin (l + 1) → i.Sheets) {D : NUpleSimplicialSpace.{0} 1}
      {p : D ⟶ (Functor.const _).obj Δ[l]} {t : PairStates x 1 b (p ≫ cellMap f (i.cell u).base)}
      {t' : States x 1 b (p ≫ cellMap f (Stack.cell c.colouring.isInside_iUnion (ψ ∘ u)).base)},
      t.cell ≫ stepMap γ (𝟙 _) = t'.cell → (i.cell u).label hf p t ≫ g =
        (Stack.cell c.colouring.isInside_iUnion (ψ ∘ u)).label hf p t') :
    (i.labels h₀ hf hc hM).IsMap ((sheetCover h₀ hf hc (one_le_two.trans hM) s').family c) g
      (Fill.fold f γ hs) ψ where
  map_comp {l} u := by
    rw [whiskerRight_eq_cylinderLift]
    refine (hg u (t' := fillStates h₀ (cylinderPoint _ l ≫ Fill.fold f γ hs) ?_) ?_).trans
      (cylinderLift_labels h₀ hf hc (one_le_two.trans hM) c.bordism_eq _ _ rfl).symm
    · rw [Colouring.cellMap_base _ hc (one_le_two.trans hM), comp_constHom, c.bordism_eq]
    · exact (Category.assoc _ _ _).trans ((congrArg (cylinderPoint _ l ≫ ·)
        (fillingsMap_ι _ _ _ _).symm).trans (Category.assoc _ _ _).symm)

/-- **The labels of the sheets over the surface on the left.** -/
theorem isMap_left (hs : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s = s') :
    (i.labels h₀ hf hc hM).IsMap ((sheetCover h₀ hf hc (one_le_two.trans hM) s').family (i.left hs))
      labelledPairs.left (Fill.fold f (SegalGamma.ofFun ![1, 0]) hs) (i.leftSheet · hs) :=
  isMap_of_label fun u => PairCell.label_left hf
    ((Stack.reindex_rim_left i.isSplit.isPiece_left i.isSplit.isPiece_right u).trans
      (Stack.cell_floor_congr _ _ (fun _ => rfl) rfl fun _ _ _ => Iff.rfl))
    ((Stack.reindex_side_left i.isSplit.isPiece_left i.isSplit.isPiece_right u).trans
      (Stack.cell_sheet_congr _ _ fun _ => rfl))

/-- **The labels of the sheets over the surface on the right.** -/
theorem isMap_right (hs : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s = s') :
    (i.labels h₀ hf hc hM).IsMap ((sheetCover h₀ hf hc (one_le_two.trans hM) s').family
      (i.right hs)) labelledPairs.right (Fill.fold f (SegalGamma.ofFun ![0, 1]) hs)
        (i.rightSheet · hs) :=
  isMap_of_label fun u => PairCell.label_right hf
    ((Stack.gamma_floor_right i.isSplit.isPiece_left i.isSplit.isPiece_right u).trans
      (Stack.cell_floor_congr _ _ (fun _ => rfl) rfl fun _ _ _ => Iff.rfl))
    ((Stack.gamma_lower_right i.isSplit.isPiece_left i.isSplit.isPiece_right u).trans
      (Stack.cell_sheet_congr _ _ fun _ => rfl))

/-- **The labels of the sheets over the surfaces on both sides.** -/
theorem isMap_both (hs : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s = s') :
    (i.labels h₀ hf hc hM).IsMap ((sheetCover h₀ hf hc (one_le_two.trans hM) s').family (i.both hs))
      labelledPairs.both (Fill.fold f (SegalGamma.ofFun ![1, 1]) hs) (i.bothSheet · hs) :=
  isMap_of_label fun u => PairCell.label_both hf
    ((Stack.gamma_floor_both i.isSplit.isPiece_left i.isSplit.isPiece_right u
      i.colouring.isInside_iUnion).trans
        (Stack.cell_floor_congr _ _ (fun _ => rfl) rfl fun _ _ _ => Iff.rfl))
    ((Stack.reindex_sheet_both i.isSplit.isPiece_left i.isSplit.isPiece_right u
      i.colouring.isInside_iUnion).trans (Stack.cell_sheet_congr _ _ fun _ => rfl))

end Folds

end PairChart

end AdditionalLemmas.CircleCore

end
