/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Labels.OneSide
import Canon.Lemmas.CircleCore.States.ColumnProducts
import Canon.Lemmas.CircleCore.States.Isotopies
import Canon.Lemmas.CircleCore.States.SingleColumns
import Canon.Lemmas.CircleCore.States.SingleRows

/-!
# Products of states beside each other with an empty colour

A planar surface in two colours may have points in one of them alone. The product of a state on it
with the unit is then the change from one sheet to another.

## Main results

* `AdditionalLemmas.CircleCore.PairChart.isRightUnitAt`: the second colour is empty.
* `AdditionalLemmas.CircleCore.PairChart.isLeftUnitAt`: the first colour is empty.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion Set
open CartesianMonoidalCategory (lift lift_fst lift_snd)
open SegalGamma (ofFun)
open SimplexCategory (δ σ)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {a b l : ℕ} {D : NUpleSimplicialSpace.{0} 1}

namespace PairCell

variable (hf : IsConstantOnSheets f x) {w : PairCell a b l} {p : D ⟶ (Functor.const _).obj Δ[l]}
  {t : PairStates x a b (p ≫ cellMap f w.base)}

/-- **A sheet without surfaces on the right** is one over the surfaces on the left alone. -/
theorem label_toLeft {s : (labelledPairs b).space x ⦋a⦌ ⟶ (filledPairs b).space x ⦋a⦌}
    (hs : s ≫ toLabelledPairs = 𝟙 _)
    (ht : t.cell ≫ stepMap (ofFun (m' := 2) ![1, 0]) (𝟙 _) = t.cell)
    (hfloor : StableStrTuple.gamma (ofFun (m' := 3) ![1, 2]).hom.toFun
      (StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 1)))) w.rim) = w.floor)
    (hlower : w.rim = w.lower) (hsheet : w.side = w.sheet) :
    ((w.label hf p t ≫ labelledPairs.toLeft hs) ≫ labelledPairs.ofLeft) ≫
      labelledPairs.face (Fin.last (b + 1)) = w.label hf p t :=
  labelledPairs.comp_toLeft hs _ ht
    ((comp_stepMap_of_eq (comp_cellMap_right p w.rim (δ (Fin.last (b + 1)))) _ (𝟙 _)
      (Category.id_comp _) (Category.comp_id _)).trans ((comp_cellMap_gamma p _ _).trans
        (congrArg (p ≫ cellMap f ·) hfloor)))
    (congrArg (p ≫ cellMap f ·) hlower) (congrArg (p ≫ cellMap f ·) hsheet)

variable (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
  (ht : t.cell ≫ stepMap (ofFun (m' := 2) ![0, 2]) (𝟙 _) = t.cell)
  (hrim : IsPlain (a := a) (b := b + 1) (ofFun ![1]) w.rim)
  (hside : IsPlain (a := a) (b := b + 2) (𝟙 _) w.side)

include ht hrim hside

/-- **A sheet without surfaces on the left** that has passed the right ones at its top is one over
these surfaces alone. -/
theorem label_ofRight
    (hfloor : StableStrTuple.gamma (ofFun (m' := 3) ![1, 0, 3]).hom.toFun w.floor = w.floor)
    (hlower : StableStrTuple.gamma (ofFun (m' := 2) ![1, 0]).hom.toFun w.lower = w.lower)
    (hsheet : StableStrTuple.reindex (levelMap a (σ (Fin.last (b + 1))))
      (StableStrTuple.gamma (ofFun (m' := 1) ![1, 0]).hom.toFun w.lower) = w.sheet) :
    (w.label hf p t ≫ labelledPairs.right) ≫ labelledPairs.ofRight h₀ = w.label hf p t :=
  labelledPairs.comp_right_ofRight _ ht
    ((comp_cellMap_gamma p _ _).trans (congrArg (p ≫ cellMap f ·) hfloor))
    ((comp_cellMap_gamma p _ _).trans (congrArg (p ≫ cellMap f ·) hlower))
    ((comp_stepMap_of_eq (comp_cellMap_gamma p w.lower (ofFun ![1, 0])) (𝟙 _) _
      (Category.comp_id _) (Category.id_comp _)).trans ((comp_cellMap_right p _ _).trans
        (congrArg (p ≫ cellMap f ·) hsheet)))
    (hrim.comp_cellMap_eq hf p) (hside.comp_cellMap_eq hf p)

include h₀ in
/-- A sheet without surfaces on the left has no wells there. -/
theorem label_left_eq_plain :
    w.label hf p t ≫ labelledPairs.left = labelledWells.plain x ⦋a⦌ b D :=
  labelledWells.hom_ext
    ((congrArg (· ≫ stepMap (ofFun (m' := 1) ![1, 0]) (𝟙 _)) ht.symm).trans
      ((stepMap_stepMap _ _ _ _ _).trans (comp_stepMap_zero h₀ _ (by decide) _ (by decide))))
    ((congrArg (· ≫ stepMap (𝟙 _) (δ (Fin.last (b + 1))).op) (hrim.comp_cellMap_eq hf p)).trans
      ((constAt_comp_stepMap x _ (𝟙 _) _).trans (congrArg (constAt x · _ _ _)
        (SegalGamma.hom_ext (by decide)))))
    ((congrArg (· ≫ stepMap (𝟙 _) (δ (Fin.last (b + 1)).castSucc).op)
      (hside.comp_cellMap_eq hf p)).trans (constAt_comp_stepMap x _ (𝟙 _) _))

end PairCell

/-- The map of a point at an object. -/
theorem SimplexFamily.objMap_obj {C : Type*} {W Y : NUpleSimplicialSpace.{0} 1}
    (F : SimplexFamily C W Y) (c : C) (w : W.Obj) : objMap (F.obj c) w =
      objMap (simplexPoint w 0 ≫ F.map fun _ : Fin 1 => c) (SSet.stdSimplex.obj₀Equiv.symm 0) :=
  congrArg (fun v => ((F.map fun _ : Fin 1 => c).app (op (zeroIndex 1))).app (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm 0, v)) (objMap_constHom (W := (Functor.const _).obj Δ[0]) w
      (SSet.stdSimplex.obj₀Equiv.symm 0)).symm

/-- The state in some of the colours alone. -/
theorem objMap_fillingsι_fold {m m' : ℕ} {z : (Discs.Bord m b).Obj} {z' : (Discs.Bord m' b).Obj}
    {γ : @Quiver.Hom SegalGamma _ m m'} {κ : @Quiver.Hom SegalGamma _ m' m'} (hγ : γ ≫ κ = γ)
    (hz : objMap (gridsMap γ (𝟙 _) (𝟙 _)) z = z') (T : (Fill f z).Obj) :
    objMap (fillingsι _ ≫ stepMap κ (𝟙 _)) (objMap (Fill.fold f γ hz) T) =
      objMap (fillingsι _) (objMap (Fill.fold f γ hz) T) := by
  have e : stepMap (R := R) (a := ⦋1⦌) γ (𝟙 (op ⦋b + 1⦌)) ≫ stepMap κ (𝟙 _) = stepMap γ (𝟙 _) :=
    (stepMap_comp _ _ _ _).trans (congrArg (stepMap · _) hγ)
  exact congrArg (fun t => objMap t (objMap (fillingsι _) T)) e

/-- A state in some of the colours alone, with changes of the colours that agree on these. -/
theorem objMap_fold_eq {m m' : ℕ} {z : (Discs.Bord m b).Obj} {z' : (Discs.Bord m' b).Obj}
    {T : (Fill f z).Obj} {κ : @Quiver.Hom SegalGamma _ m m}
    (hT : objMap (fillingsι _ ≫ stepMap κ (𝟙 _)) T = objMap (fillingsι _) T)
    {γ γ' : @Quiver.Hom SegalGamma _ m m'} (hγ : κ ≫ γ = κ ≫ γ')
    (h : objMap (gridsMap γ (𝟙 _) (𝟙 _)) z = z') (h' : objMap (gridsMap γ' (𝟙 _) (𝟙 _)) z = z') :
    objMap (Fill.fold f γ h) T = objMap (Fill.fold f γ' h') T := by
  have key (g : @Quiver.Hom SegalGamma _ m m') : objMap (stepMap g (𝟙 _)) (objMap (fillingsι _) T) =
      objMap (stepMap (κ ≫ g) (𝟙 _)) (objMap (fillingsι _) T) := by
    refine (congrArg (objMap (stepMap g (𝟙 _))) hT.symm).trans ?_
    have e : stepMap (R := R) (a := ⦋1⦌) κ (𝟙 (op ⦋b + 1⦌)) ≫ stepMap g (𝟙 _) =
        stepMap (κ ≫ g) (𝟙 _) := stepMap_comp _ _ _ _
    exact congrArg (fun t => objMap t (objMap (fillingsι _) T)) e
  exact Subtype.ext ((key γ).trans ((congrArg (fun t => objMap (stepMap t (𝟙 _))
    (objMap (fillingsι _) T)) hγ).trans (key γ').symm))

namespace PairChart

variable {s : (Discs.Bord 2 b).Obj} (i : PairChart s)

section Labels

variable {M : ℕ} (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
  (hf : IsConstantOnSheets f x) (hc : IsConstantOnClusters f M) (hM : 2 ≤ M) (T : (Fill f s).Obj)
  (u : Fin (l + 1) → i.Sheets)

/-- A state in two colours in a family of sheets. -/
def pointStates : PairStates x 1 b (𝟙 ((Functor.const _).obj Δ[l]) ≫ cellMap f (i.cell u).base) :=
  fillPairStates h₀ (constHom T _) (by
    rw [cell, i.isSplit.cellMap_base hc hM u, i.bordism_eq, Category.id_comp])

variable {T} in
/-- A state in some of the colours alone. -/
theorem pointStates_comp {κ : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ)}
    (hT : objMap (fillingsι _ ≫ stepMap κ (𝟙 _)) T = objMap (fillingsι _) T) :
    (i.pointStates (x := x) h₀ hc hM T u).cell ≫ stepMap κ (𝟙 _) =
      (i.pointStates (x := x) h₀ hc hM T u).cell :=
  (Category.assoc _ _ _).trans ((constHom_comp T _).trans ((congrArg (constHom · _) hT).trans
    (constHom_comp T _).symm))

/-- The labels of the sheets over a surface for one state. -/
theorem simplexPoint_labels : simplexPoint T l ≫ (i.labels h₀ hf hc hM).map u =
    (i.cell u).label hf (𝟙 _) (i.pointStates h₀ hc hM T u) := by
  have h {j} (g : (Functor.const _).obj Δ[l] ⟶ (grids R).obj j) :
      simplexPoint T l ≫ cylinderParameter _ l ≫ g = 𝟙 _ ≫ g :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (simplexPoint_parameter T))
  exact labelledPairs.hom_ext (congrArg (· ≫ fillingsι _) (simplexPoint_point T))
    (h (cellMap f (i.cell u).floor)) (h (cellMap f (i.cell u).lower))
    (h (cellMap f (i.cell u).sheet)) (h (cellMap f (i.cell u).rim)) (h (cellMap f (i.cell u).side))

end Labels

variable (h : IsAdapted f x) (T : (Fill f s).Obj) (u : i.Sheets) {N : (Discs.Bord 1 b).Obj}
  {B : Type*} [Category* B] [MonoidalCategory B] {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  {e : 𝟙_ B ≅ F.obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌))}
  {τ : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ F}
  (hN₃ : objMap (gridsMap (ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s = N)

section Left

variable (hX : i.colouring.part 1 = ∅)
  (hT : objMap (fillingsι _ ≫ stepMap (ofFun (m' := 2) ![1, 0]) (𝟙 _)) T = objMap (fillingsι _) T)
  (hN₁ : objMap (gridsMap (ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s = N)

include hX

include hT in
/-- The label of a sheet over a surface in the first colour alone. -/
theorem objMap_toLeft {s' : (labelledPairs b).space x ⦋1⦌ ⟶ (filledPairs b).space x ⦋1⦌}
    (hs : s' ≫ toLabelledPairs = 𝟙 _) : objMap (labelledPairs.face (Fin.last (b + 1)))
      (objMap labelledPairs.ofLeft (objMap (labelledPairs.toLeft hs) (objMap (i.label h u) T))) =
        objMap (i.label h u) T := by
  have hX' := i.isSplit.rightSite_pit.trans hX
  have H := PairCell.label_toLeft h.sheets (p := 𝟙 _)
    (t := i.pointStates h.target.point h.clusters (by norm_num) T fun _ : Fin 1 => u) hs
    (i.pointStates_comp _ _ _ _ hT)
    (Stack.gamma_rim _ _ _ hX') (Stack.rim_eq_lower _ _ _ hX') (Stack.side_eq_sheet _ _ _ hX')
  rw [← i.simplexPoint_labels] at H
  have e := (i.labels h.target.point h.sheets h.clusters (by norm_num)).objMap_obj u T
  rw [label, e]
  exact congrArg (fun t => objMap t (SSet.stdSimplex.obj₀Equiv.symm 0)) H

/-- The sheets over the surface on the left and over all surfaces agree. -/
theorem leftSheet_eq_bothSheet : (i.leftSheet u hN₁).1 = (i.bothSheet u hN₃).1 := by
  have hX' := i.isSplit.rightSite_pit.trans hX
  refine Prod.ext rfl (funext fun q => (Pits.flatten_of_notMem fun h => h.2 h.1).trans
    ((Pits.flatten_of_notMem fun h => ?_).trans (Pits.flatten_of_notMem fun h => h.2 h.1).symm))
  exact hX'.subset (i.middle.pit_diff_leftSite.subset h)

include hT in
/-- **The product of a state in the first colour alone** with the unit. -/
theorem isRightUnitAt (hτ : IsRightUnit τ (strictGrids.map (𝟙 _) (σ 0)) e.hom) {t : (Fill f N).Obj}
    (ht : objMap (Fill.fold f _ hN₁) T = t) {L : ((labelledPairs b).space x ⦋1⦌).Obj}
    (hL : objMap (i.label h u) T = L)
    (k : objMap labelledPairs.right L = labelledWells.plainObj x ⦋1⦌ b) :
    SheetOver.IsRightUnitAt h (columnProduct h.target τ b) (sheetUnit h.target e b).hom L
      (i.leftOver u hN₁) (i.bothOver u hN₃) t := by
  obtain ⟨s', hs⟩ := exists_section (h.target.rlp_pairs (x := x) (b := b) (a := ⦋1⦌))
  have hP := i.objMap_toLeft h T u hX hT hs
  have hc := i.leftSheet_eq_bothSheet u hN₃ hX hN₁
  have k₁ := i.objMap_left h u hN₁ T ht
  have k₃ := i.objMap_both h u hN₃ T
    ((objMap_fold_eq hT (SegalGamma.hom_ext (by decide)) hN₃ hN₁).trans ht)
  rw [hL] at hP k₁ k₃
  have key {l₁ l₃ : ((labelledWells b).space x ⦋1⦌).Obj}
      (g₁ : objMap ((i.leftOver u hN₁).label h) t = l₁)
      (g₃ : objMap ((i.bothOver u hN₃).label h) t = l₃) (k₁ : objMap labelledPairs.left L = l₁)
      (k₃ : objMap labelledPairs.both L = l₃) : (ρ_ _).inv ≫ _ ◁ (sheetUnit h.target e b).hom ≫
          (productAt (columnProduct h.target τ b) L k₁ k k₃).hom =
        (sheetValue h.target F b).map (SimplexCover.iso (S := h.cover N) (i := i.left hN₁)
          (j := i.both hN₃) (c := i.leftSheet u hN₁) (d := i.bothSheet u hN₃) g₁ g₃).hom := by
    obtain rfl : l₁ = l₃ := (SimplexCover.objMap_eq (S := h.cover N) hc g₁).symm.trans g₃
    rw [SimplexCover.iso_of_eq (S := h.cover N) hc g₁ g₃, whiskerLeft_comp_columnProduct h.target hτ
      _ hP k₁ k k₃, Iso.inv_hom_id]
    exact ((sheetValue h.target F b).map_id _).symm
  exact ⟨k₁, k, k₃, key rfl rfl k₁ k₃⟩

end Left

section Right

variable (hX : i.colouring.part 0 = ∅) (hG : ∀ q ∈ i.ground.1, i.middle.hi ≤ q.1)
  (hT : objMap (fillingsι _ ≫ stepMap (ofFun (m' := 2) ![0, 2]) (𝟙 _)) T = objMap (fillingsι _) T)
  (hN₂ : objMap (gridsMap (ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s = N)

/-- A sheet over a surface in the second colour alone, with its highest level lowered. -/
def lowered : i.Sheets :=
  (Stack.isPart_lowered (i.isSplit.leftSite_pit.trans hX) i.colouring.isInside_iUnion hG).map u

theorem lowered_last : (i.lowered u hX hG).1.1 1 (Fin.last (b + 2)) =
    (i.lowered u hX hG).1.1 1 (Fin.last (b + 1)).castSucc :=
  congrArg (fun k => u.1.1 1 ((Fin.last (b + 2)).succAbove k))
    ((Fin.predAbove_right_last (i := Fin.last (b + 1))).trans
      (Fin.predAbove_last_castSucc (i := Fin.last (b + 1))).symm)

theorem rightSheet_lowered :
    (i.rightSheet (i.lowered u hX hG) hN₂).1 = (i.bothSheet (i.lowered u hX hG) hN₃).1 := by
  have hX' := i.isSplit.leftSite_pit.trans hX
  have e : δ (Fin.last (b + 2)) ≫ σ (Fin.last (b + 1)) =
      δ (Fin.last (b + 1)).castSucc ≫ σ (Fin.last (b + 1)) :=
    (SimplexCategory.δ_comp_σ_succ (i := Fin.last (b + 1))).trans
      (SimplexCategory.δ_comp_σ_self (i := Fin.last (b + 1))).symm
  refine Prod.ext (funext fun a => funext fun k => ?_) (funext fun q =>
    (Pits.flatten_of_notMem fun h => ?_).trans (Pits.flatten_of_notMem fun h => h.2 h.1).symm)
  · match a with
    | 0 => rfl
    | 1 =>
      exact congrArg (fun k => u.1.1 1 ((Fin.last (b + 2)).succAbove k))
        (DFunLike.congr_fun (congrArg (·.toOrderHom) e) k)
    | 2 => rfl
  · exact hX'.subset (i.middle.pit_diff_rightSite.subset h)

include hT in
/-- The label of a sheet over a surface in the second colour alone. -/
theorem objMap_ofRight :
    objMap (i.label h (i.lowered u hX hG)) T = objMap (labelledPairs.ofRight h.target.point)
      (objMap labelledPairs.right (objMap (i.label h (i.lowered u hX hG)) T)) := by
  have hX' := i.isSplit.leftSite_pit.trans hX
  have H := PairCell.label_ofRight h.sheets (p := 𝟙 _)
    (t := i.pointStates h.target.point h.clusters (by norm_num) T fun _ : Fin 1 =>
      i.lowered u hX hG) h.target.point
    (i.pointStates_comp _ _ _ _ hT)
    (Stack.isPlain_rim _ _ _ hX') (Stack.isPlain_side _ _ _ hX')
    (Stack.gamma_floor_eq_self _ _ _ hX') (Stack.gamma_lower_eq_self _ _ _ hX')
    (Stack.reindex_gamma_lower _ _ _ hX' fun _ => i.lowered_last u hX hG)
  rw [← i.simplexPoint_labels] at H
  have e := (i.labels h.target.point h.sheets h.clusters (by norm_num)).objMap_obj
    (i.lowered u hX hG) T
  rw [label, e]
  exact congrArg (fun t => objMap t (SSet.stdSimplex.obj₀Equiv.symm 0)) H.symm

include hX hT in
/-- Sheets over a surface in the second colour alone have no wells on the left. -/
theorem pathAt_comp_left (v : i.Sheets) :
    (i.labels h.target.point h.sheets h.clusters (by norm_num)).pathAt u v T ≫
      (labelledPairs.left (R := R) (x := x) (a := ⦋1⦌) (b := b)).app (op (zeroIndex 1)) =
        SSet.const (labelledWells.plainObj x ⦋1⦌ b) := by
  have hX' := i.isSplit.leftSite_pit.trans hX
  have H := PairCell.label_left_eq_plain h.sheets (p := 𝟙 _)
    (t := i.pointStates h.target.point h.clusters (by norm_num) T ![u, v]) h.target.point
    (i.pointStates_comp _ _ _ _ hT)
    (Stack.isPlain_rim _ _ _ hX') (Stack.isPlain_side _ _ _ hX')
  rw [← i.simplexPoint_labels] at H
  have e := simplexPoint_comp_map (i.labels h.target.point h.sheets h.clusters (by norm_num)) u v T
  refine (congrArg (· ≫ _) e.symm).trans ((congrArg (fun t => t.app (op (zeroIndex 1))) H).trans ?_)
  exact (Category.id_comp _).symm.trans (comp_plain_app _)

include hX hG hT in
/-- **The product of the unit with a state in the second colour alone.** -/
theorem isLeftUnitAt (hτ : IsLeftUnit τ (strictGrids.map (𝟙 _) (σ 1)) e.hom) {t : (Fill f N).Obj}
    (ht : objMap (Fill.fold f _ hN₂) T = t) {L : ((labelledPairs b).space x ⦋1⦌).Obj}
    (hL : objMap (i.label h u) T = L)
    (k : objMap labelledPairs.left L = labelledWells.plainObj x ⦋1⦌ b) :
    SheetOver.IsLeftUnitAt h (columnProduct h.target τ b) (sheetUnit h.target e b).hom L
      (i.rightOver u hN₂) (i.bothOver u hN₃) t := by
  subst hL
  have hM := i.objMap_ofRight h T u hX hG hT
  generalize objMap labelledPairs.right (objMap (i.label h (i.lowered u hX hG)) T) = M at hM
  have h₀ := (congrArg (fun t => objMap t M)
    (labelledPairs.ofRight_comp_left (hR₀ := h.target.point))).trans (labelledWells.objMap_plain M)
  have h₂ := congrArg (fun t => objMap t M)
    (labelledPairs.ofRight_comp_right (hR₀ := h.target.point))
  have h₁ := congrArg (fun t => objMap t M)
    (labelledPairs.ofRight_comp_both (hR₀ := h.target.point))
  have ht' := (objMap_fold_eq hT (SegalGamma.hom_ext (by decide)) hN₃ hN₂).trans ht
  exact ⟨k, i.objMap_right h u hN₂ T ht, i.objMap_both h u hN₃ T ht',
    IsLeftUnit.comp_productAt_eq (S := h.cover N) (hk := ht) (hk' := ht')
      (F := i.labels h.target.point h.sheets h.clusters (by norm_num)) (c := u) hM
      (isLeftUnit_columnProduct h.target hτ)
      (i.isMap_right h.target.point h.sheets h.clusters (by norm_num) hN₂)
      (i.isMap_both h.target.point h.sheets h.clusters (by norm_num) hN₃)
      (i.rightSheet_lowered u hN₃ hX hG hN₂) (i.pathAt_comp_left h T u hX hT _) h₀ h₂ h₁ k _ _⟩

end Right

end PairChart

end AdditionalLemmas.CircleCore

end
