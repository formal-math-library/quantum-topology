/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Columns.PairLevels
import Canon.Lemmas.CircleCore.Labels.WellCells

/-!
# Sheets over two families of surfaces

A sheet passes one family of surfaces after the other. A field theory that is constant on plain
sheets gives, together with states in two colours on these surfaces, a sheet over two families of
wells.

## Main definitions

* `AdditionalLemmas.CircleCore.PairCell a b l`: families of sheets over two families of surfaces.
* `AdditionalLemmas.CircleCore.PairStates x a b s`: states in two colours on surfaces with the value `s`.
* `AdditionalLemmas.CircleCore.PairCell.label`: the value of such a sheet.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open SegalGamma (ofFun)
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b l : ℕ}

/-- **Families of sheets over two families of surfaces.** The first `b` steps consist of a plain
sheet, the surfaces on the left and those on the right; in the next step the sheet passes the right
ones, and in the last step the left ones. -/
@[ext]
structure PairCell (a b l : ℕ) where
  /-- The plain sheet, the surfaces on the left and those on the right. -/
  floor : BordFamily 3 a b l
  /-- The sheet over the surfaces on the right, and those on the left. -/
  lower : BordFamily 2 a (b + 1) l
  /-- The sheet over all surfaces. -/
  sheet : BordFamily 1 a (b + 2) l
  /-- A plain sheet, and the surfaces on the left. -/
  rim : BordFamily 2 a (b + 1) l
  /-- The sheet over the surfaces on the left alone. -/
  side : BordFamily 1 a (b + 2) l
  lower_floor : StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 1)))) lower =
    StableStrTuple.gamma (ofFun (m' := 2) ![1, 2, 1]).hom.toFun floor
  sheet_lower : StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 2)))) sheet =
    StableStrTuple.gamma (ofFun (m' := 1) ![1, 1]).hom.toFun lower
  rim_lower : StableStrTuple.gamma (ofFun (m' := 1) ![0, 1]).hom.toFun rim =
    StableStrTuple.gamma (ofFun (m' := 1) ![0, 1]).hom.toFun lower
  rim_last :
    StableStrTuple.reindex (levelMap a (SimplexCategory.const ⦋0⦌ ⦋b + 1⦌ (Fin.last _))) rim =
      StableStrTuple.reindex (levelMap a (SimplexCategory.const ⦋0⦌ ⦋b + 1⦌ (Fin.last _))) lower
  side_rim : StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 2)))) side =
    StableStrTuple.gamma (ofFun (m' := 1) ![1, 1]).hom.toFun rim
  side_last : StableStrTuple.reindex (levelMap a (lastEdge (b + 1))) side =
    StableStrTuple.reindex (levelMap a (lastEdge (b + 1))) sheet
  floor_line : IsPlain (a := a) (b := b) (𝟙 _)
    (StableStrTuple.gamma (ofFun (m' := 1) ![1, 0, 0]).hom.toFun floor)
  lower_top : IsPlain (a := a) (b := 0) (𝟙 _)
    (StableStrTuple.reindex (levelMap a (SimplexCategory.const ⦋0⦌ ⦋b + 1⦌ (Fin.last _)))
      (StableStrTuple.gamma (ofFun (m' := 1) ![1, 0]).hom.toFun lower))
  sheet_top : IsPlain (a := a) (b := 0) (𝟙 _)
    (StableStrTuple.reindex (levelMap a (SimplexCategory.const ⦋0⦌ ⦋b + 2⦌ (Fin.last _))) sheet)
  rim_line : IsPlain (a := a) (b := b + 1) (𝟙 _)
    (StableStrTuple.gamma (ofFun (m' := 1) ![1, 0]).hom.toFun rim)
  floor_wall (v : ⦋0⦌ ⟶ ⦋a⦌) : IsPlain (a := 0) (b := b) (ofFun ![1])
    (StableStrTuple.reindex (columnMap v b) floor)
  lower_wall (v : ⦋0⦌ ⟶ ⦋a⦌) : IsPlain (a := 0) (b := b + 1) (ofFun ![1])
    (StableStrTuple.reindex (columnMap v (b + 1)) lower)
  sheet_wall (v : ⦋0⦌ ⟶ ⦋a⦌) : IsPlain (a := 0) (b := b + 2) (𝟙 _)
    (StableStrTuple.reindex (columnMap v (b + 2)) sheet)
  rim_wall (v : ⦋0⦌ ⟶ ⦋a⦌) : IsPlain (a := 0) (b := b + 1) (ofFun ![1])
    (StableStrTuple.reindex (columnMap v (b + 1)) rim)
  side_wall (v : ⦋0⦌ ⟶ ⦋a⦌) : IsPlain (a := 0) (b := b + 2) (𝟙 _)
    (StableStrTuple.reindex (columnMap v (b + 2)) side)

/-- The surfaces in both colours. -/
def PairCell.base (w : PairCell a b l) : BordFamily 2 a b l :=
  StableStrTuple.gamma (ofFun (m' := 2) ![0, 1, 2]).hom.toFun w.floor

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {X Y : NUpleSimplicialSpace.{0} 1}

/-- **States in two colours** below a chain `s` of cells, which may vary over `X`. -/
structure PairStates (x : (R.obj (1 : ℕ)).Obj) (a b : ℕ)
    (s : X ⟶ (grids R).obj ((2 : ℕ), op ⦋a⦌, op ⦋b⦌)) where
  /-- The states, together with the chain. -/
  cell : X ⟶ (grids R).obj ((2 : ℕ), op ⦋a⦌, op ⦋b + 1⦌)
  upper : cell ≫ stepMap (𝟙 _) (δ 0).op = s
  low : cell ≫ stepMap (𝟙 _) (vertices (b + 1) 0) = constAt x (ofFun ![0]) _ _ _
  wall : IsWalled x (ofFun ![0]) cell

section Values

variable {m m' b' : ℕ}

/-- The value of a family with other labels. -/
theorem comp_cellMap_gamma (p : X ⟶ (Functor.const _).obj Δ[l]) (T : BordFamily m a b l)
    (γ : @Quiver.Hom SegalGamma _ m m') : (p ≫ cellMap f T) ≫ stepMap γ (𝟙 _) =
      p ≫ cellMap f (j := (m', op ⦋a⦌, op ⦋b⦌)) (StableStrTuple.gamma γ.hom.toFun T) :=
  (Category.assoc _ _ _).trans (congrArg (p ≫ ·) (cellMap_gamma f T γ))

/-- The value of a family with selected levels. -/
theorem comp_cellMap_right (p : X ⟶ (Functor.const _).obj Δ[l]) (T : BordFamily m a b l)
    (β : ⦋b'⦌ ⟶ ⦋b⦌) : (p ≫ cellMap f T) ≫ stepMap (𝟙 _) β.op =
      p ≫ cellMap f (j := (m, op ⦋a⦌, op ⦋b'⦌)) (StableStrTuple.reindex (levelMap a β) T) :=
  (Category.assoc _ _ _).trans (congrArg (p ≫ ·) (cellMap_right f T β))

/-- The value of a family with selected lines. -/
theorem comp_cellMap_left (p : X ⟶ (Functor.const _).obj Δ[l]) (T : BordFamily m a b l) {a' : ℕ}
    (α : ⦋a'⦌ ⟶ ⦋a⦌) : (p ≫ cellMap f T) ≫ (grids R).map (𝟙 _ ×ₘ α.op ×ₘ 𝟙 _) =
      p ≫ cellMap f (j := (m, op ⦋a'⦌, op ⦋b⦌)) (StableStrTuple.reindex (columnMap α b) T) :=
  (Category.assoc _ _ _).trans (congrArg (p ≫ ·) (cellMap_left f T α))

/-- The value of a family of plain sheets. -/
theorem IsPlain.comp_cellMap_eq (hf : IsConstantOnSheets f x) (p : X ⟶ (Functor.const _).obj Δ[l])
    {r : @Quiver.Hom SegalGamma _ (1 : ℕ) m} {T : BordFamily m a b l} (hT : IsPlain r T) :
    p ≫ cellMap f T = constAt x r _ _ _ :=
  congrArg (p ≫ ·) (hT.cellMap_eq hf)

end Values

/-- **The value of a sheet over two families of surfaces**, with states on these surfaces. -/
def PairCell.label (w : PairCell a b l) (hf : IsConstantOnSheets f x)
    (p : X ⟶ (Functor.const _).obj Δ[l]) (t : PairStates x a b (p ≫ cellMap f w.base)) :
    X ⟶ (labelledPairs b).space x ⦋a⦌ :=
  labelledPairs.lift (v := t.cell) (l := p ≫ cellMap f w.floor) (q := p ≫ cellMap f w.lower)
    (z := p ≫ cellMap f w.sheet) (r := p ≫ cellMap f w.rim) (s := p ≫ cellMap f w.side) t.wall
    (fun v => (comp_cellMap_left p w.floor v).trans ((w.floor_wall v).comp_cellMap_eq hf p))
    (fun v => (comp_cellMap_left p w.lower v).trans ((w.lower_wall v).comp_cellMap_eq hf p))
    (fun v => (comp_cellMap_left p w.sheet v).trans ((w.sheet_wall v).comp_cellMap_eq hf p))
    (fun v => (comp_cellMap_left p w.rim v).trans ((w.rim_wall v).comp_cellMap_eq hf p))
    (fun v => (comp_cellMap_left p w.side v).trans ((w.side_wall v).comp_cellMap_eq hf p))
    (t.upper.trans (comp_cellMap_gamma p w.floor _).symm)
    ((comp_cellMap_right p w.lower _).trans ((congrArg (p ≫ cellMap f ·) w.lower_floor).trans
      (comp_cellMap_gamma p w.floor _).symm))
    ((comp_cellMap_right p w.sheet _).trans ((congrArg (p ≫ cellMap f ·) w.sheet_lower).trans
      (comp_cellMap_gamma p w.lower _).symm))
    ((comp_cellMap_gamma p w.rim _).trans ((congrArg (p ≫ cellMap f ·) w.rim_lower).trans
      (comp_cellMap_gamma p w.lower _).symm))
    ((comp_cellMap_right p w.rim _).trans ((congrArg (p ≫ cellMap f ·) w.rim_last).trans
      (comp_cellMap_right p w.lower _).symm))
    ((comp_cellMap_right p w.side _).trans ((congrArg (p ≫ cellMap f ·) w.side_rim).trans
      (comp_cellMap_gamma p w.rim _).symm))
    ((comp_cellMap_right p w.side _).trans ((congrArg (p ≫ cellMap f ·) w.side_last).trans
      (comp_cellMap_right p w.sheet _).symm))
    t.low
    ((comp_cellMap_gamma p w.floor _).trans (w.floor_line.comp_cellMap_eq hf p))
    ((comp_stepMap_of_eq (comp_cellMap_gamma p w.lower (ofFun ![1, 0])) (𝟙 _) _
      (Category.comp_id _) (Category.id_comp _)).trans ((comp_cellMap_right p _ _).trans
        (w.lower_top.comp_cellMap_eq hf p)))
    ((comp_cellMap_right p w.sheet _).trans (w.sheet_top.comp_cellMap_eq hf p))
    ((comp_cellMap_gamma p w.rim _).trans (w.rim_line.comp_cellMap_eq hf p))

namespace PairCell

variable (hf : IsConstantOnSheets f x) {l' : ℕ}

/-- The values of sheets agree if their cells do. -/
theorem label_ext {w : PairCell a b l} {w' : PairCell a b l'} {p : X ⟶ (Functor.const _).obj Δ[l]}
    {p' : X ⟶ (Functor.const _).obj Δ[l']} {t : PairStates x a b (p ≫ cellMap f w.base)}
    {t' : PairStates x a b (p' ≫ cellMap f w'.base)} (ht : t.cell = t'.cell)
    (hfloor : p ≫ cellMap f w.floor = p' ≫ cellMap f w'.floor)
    (hlower : p ≫ cellMap f w.lower = p' ≫ cellMap f w'.lower)
    (hsheet : p ≫ cellMap f w.sheet = p' ≫ cellMap f w'.sheet)
    (hrim : p ≫ cellMap f w.rim = p' ≫ cellMap f w'.rim)
    (hside : p ≫ cellMap f w.side = p' ≫ cellMap f w'.side) : w.label hf p t = w'.label hf p' t' :=
  labelledPairs.hom_ext ht hfloor hlower hsheet hrim hside

theorem label_congr {w w' : PairCell a b l} (e : w = w') {p : X ⟶ (Functor.const _).obj Δ[l]}
    {t : PairStates x a b (p ≫ cellMap f w.base)} {t' : PairStates x a b (p ≫ cellMap f w'.base)}
    (ht : t.cell = t'.cell) : w.label hf p t = w'.label hf p t' := by
  subst e
  exact label_ext hf ht rfl rfl rfl rfl rfl

/-- The value of a sheet with other states. -/
theorem comp_label (w : PairCell a b l) (g : Y ⟶ X) {p : X ⟶ (Functor.const _).obj Δ[l]}
    {t : PairStates x a b (p ≫ cellMap f w.base)}
    {t' : PairStates x a b ((g ≫ p) ≫ cellMap f w.base)} (ht : g ≫ t.cell = t'.cell) :
    g ≫ w.label hf p t = w.label hf (g ≫ p) t' :=
  labelledPairs.hom_ext ht (Category.assoc g p (cellMap f w.floor)).symm
    (Category.assoc g p (cellMap f w.lower)).symm (Category.assoc g p (cellMap f w.sheet)).symm
    (Category.assoc g p (cellMap f w.rim)).symm (Category.assoc g p (cellMap f w.side)).symm

/-- The value of a sheet where one of the lower levels is forgotten. -/
theorem label_face {w : PairCell a (b + 1) l} {w' : PairCell a b l} (i : Fin (b + 2))
    (hfloor : StableStrTuple.reindex (levelMap a (δ i)) w.floor = w'.floor)
    (hlower : StableStrTuple.reindex (levelMap a (δ i.castSucc)) w.lower = w'.lower)
    (hsheet : StableStrTuple.reindex (levelMap a (δ i.castSucc.castSucc)) w.sheet = w'.sheet)
    (hrim : StableStrTuple.reindex (levelMap a (δ i.castSucc)) w.rim = w'.rim)
    (hside : StableStrTuple.reindex (levelMap a (δ i.castSucc.castSucc)) w.side = w'.side)
    {p : X ⟶ (Functor.const _).obj Δ[l]} {t : PairStates x a (b + 1) (p ≫ cellMap f w.base)}
    {t' : PairStates x a b (p ≫ cellMap f w'.base)}
    (ht : t.cell ≫ stepMap (𝟙 _) (δ i.succ).op = t'.cell) :
    w.label hf p t ≫ labelledPairs.face i = w'.label hf p t' :=
  have h {m b b' : ℕ} {T : BordFamily m a b l} {T' : BordFamily m a b' l} {β : ⦋b'⦌ ⟶ ⦋b⦌}
      (e : StableStrTuple.reindex (levelMap a β) T = T') :
      (p ≫ cellMap f T) ≫ stepMap (𝟙 _) β.op = p ≫ cellMap f T' :=
    (comp_cellMap_right p T β).trans (congrArg (p ≫ cellMap f ·) e)
  labelledPairs.hom_ext ht (h hfloor) (h hlower) (h hsheet) (h hrim) (h hside)

/-- The value of a sheet with selected lines. -/
theorem label_restrict {a' : ℕ} {w : PairCell a b l} {w' : PairCell a' b l} (φ : ⦋a'⦌ ⟶ ⦋a⦌)
    (hfloor : StableStrTuple.reindex (columnMap φ b) w.floor = w'.floor)
    (hlower : StableStrTuple.reindex (columnMap φ (b + 1)) w.lower = w'.lower)
    (hsheet : StableStrTuple.reindex (columnMap φ (b + 2)) w.sheet = w'.sheet)
    (hrim : StableStrTuple.reindex (columnMap φ (b + 1)) w.rim = w'.rim)
    (hside : StableStrTuple.reindex (columnMap φ (b + 2)) w.side = w'.side)
    {p : X ⟶ (Functor.const _).obj Δ[l]} {t : PairStates x a b (p ≫ cellMap f w.base)}
    {t' : PairStates x a' b (p ≫ cellMap f w'.base)}
    (ht : t.cell ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) = t'.cell) :
    w.label hf p t ≫ ColumnSystem.restrict φ = w'.label hf p t' :=
  have h {m b : ℕ} {T : BordFamily m a b l} {T' : BordFamily m a' b l}
      (e : StableStrTuple.reindex (columnMap φ b) T = T') :
      (p ≫ cellMap f T) ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) = p ≫ cellMap f T' :=
    (comp_cellMap_left p T φ).trans (congrArg (p ≫ cellMap f ·) e)
  labelledPairs.hom_ext ht (h hfloor) (h hlower) (h hsheet) (h hrim) (h hside)

section Families

variable {w : PairCell a b l} {w' : WellCell a b l} {p : X ⟶ (Functor.const _).obj Δ[l]}
  {t : PairStates x a b (p ≫ cellMap f w.base)} {t' : States x a b (p ≫ cellMap f w'.base)}

/-- The value of the sheet over the surfaces on the right. -/
theorem label_right
    (hfloor : StableStrTuple.gamma (ofFun (m' := 2) ![1, 0, 2]).hom.toFun w.floor = w'.floor)
    (hsheet : StableStrTuple.gamma (ofFun (m' := 1) ![1, 0]).hom.toFun w.lower = w'.sheet)
    (ht : t.cell ≫ stepMap (ofFun ![0, 1]) (𝟙 _) = t'.cell) :
    w.label hf p t ≫ labelledPairs.right = w'.label hf p t' :=
  labelledWells.hom_ext ht
    ((comp_cellMap_gamma p w.floor _).trans (congrArg (p ≫ cellMap f ·) hfloor))
    ((comp_cellMap_gamma p w.lower _).trans (congrArg (p ≫ cellMap f ·) hsheet))

/-- The value of the sheet over the surfaces on the left. -/
theorem label_left
    (hfloor : StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 1)))) w.rim = w'.floor)
    (hsheet : StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 1)).castSucc)) w.side = w'.sheet)
    (ht : t.cell ≫ stepMap (ofFun ![1, 0]) (𝟙 _) = t'.cell) :
    w.label hf p t ≫ labelledPairs.left = w'.label hf p t' :=
  labelledWells.hom_ext ht
    ((comp_cellMap_right p w.rim _).trans (congrArg (p ≫ cellMap f ·) hfloor))
    ((comp_cellMap_right p w.side _).trans (congrArg (p ≫ cellMap f ·) hsheet))

/-- The value of the sheet over all surfaces. -/
theorem label_both
    (hfloor : StableStrTuple.gamma (ofFun (m' := 2) ![1, 2, 2]).hom.toFun w.floor = w'.floor)
    (hsheet : StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 1)).castSucc)) w.sheet =
      w'.sheet)
    (ht : t.cell ≫ stepMap (ofFun ![1, 1]) (𝟙 _) = t'.cell) :
    w.label hf p t ≫ labelledPairs.both = w'.label hf p t' :=
  labelledWells.hom_ext ht
    ((comp_cellMap_gamma p w.floor _).trans (congrArg (p ≫ cellMap f ·) hfloor))
    ((comp_cellMap_right p w.sheet _).trans (congrArg (p ≫ cellMap f ·) hsheet))

end Families

end PairCell

end AdditionalLemmas.CircleCore

end
