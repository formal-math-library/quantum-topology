/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Labels.Levels
import Canon.Lemmas.CircleCore.Labels.Values

/-!
# Sheets with wells and states on the surfaces in them

A sheet with wells consists in its lower part of a line and of the surfaces in the wells. A field
theory that is constant on plain sheets gives, together with states on these surfaces, a sheet with
wells and states in them.

## Main definitions

* `AdditionalLemmas.CircleCore.WellCell a b l`: families of sheets with wells.
* `AdditionalLemmas.CircleCore.States x a b s`: states on surfaces with the value `s`.
* `AdditionalLemmas.CircleCore.WellCell.label`: the value of a sheet with wells.

## Main results

* `AdditionalLemmas.CircleCore.WellCell.label_face`, `AdditionalLemmas.CircleCore.WellCell.label_restrict`:
  the values of sheets with selected levels and lines.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b l : ℕ}

/-- **Families of sheets with wells**: at the highest level and on the lines `t₀ = const` the sheet
is plain, and below the last step it consists of a plain sheet, the floor's first part, and the
surfaces in the wells, the floor's second part. -/
structure WellCell (a b l : ℕ) where
  /-- The sheet. -/
  sheet : BordFamily 1 a (b + 1) l
  /-- The plain sheet beside the surfaces in the wells. -/
  floor : BordFamily 2 a b l
  fold : StableStrTuple.gamma SegalGamma.fold.hom.toFun floor =
    StableStrTuple.reindex (levelMap a (SimplexCategory.δ (Fin.last (b + 1)))) sheet
  line : IsPlain (a := a) (b := b) (𝟙 _)
    (StableStrTuple.gamma (SegalGamma.segalMorphism 2 0).hom.toFun floor)
  top : IsPlain (a := a) (b := 0) (𝟙 _) (StableStrTuple.reindex
    (levelMap a (SimplexCategory.const ⦋0⦌ ⦋b + 1⦌ (Fin.last (b + 1)))) sheet)
  sheet_wall (v : ⦋0⦌ ⟶ ⦋a⦌) : IsPlain (a := 0) (b := b + 1) (𝟙 _)
    (StableStrTuple.reindex (columnMap v (b + 1)) sheet)
  floor_wall (v : ⦋0⦌ ⟶ ⦋a⦌) : IsPlain (a := 0) (b := b) (SegalGamma.insertion 0)
    (StableStrTuple.reindex (columnMap v b) floor)

/-- The surfaces in the wells. -/
def WellCell.base (w : WellCell a b l) : BordFamily 1 a b l :=
  StableStrTuple.gamma (SegalGamma.segalMorphism 2 1).hom.toFun w.floor

/-- Pairs of bordisms agree if their members do. -/
theorem ext_of_members {T T' : BordFamily 2 a b l}
    (h : ∀ i : Fin 2, StableStrTuple.gamma (SegalGamma.segalMorphism 2 i).hom.toFun T =
      StableStrTuple.gamma (SegalGamma.segalMorphism 2 i).hom.toFun T') : T = T' := by
  have hi (T : BordFamily 2 a b l) (i : Fin 2) :
      (StableStrTuple.gamma (SegalGamma.segalMorphism 2 i).hom.toFun T).1.2 0 = T.1.2 i := by
    refine Set.ext fun z => ⟨fun hz => ?_,
      fun hz => Set.mem_iUnion₂.2 ⟨i, by fin_cases i <;> rfl, hz⟩⟩
    obtain ⟨β, hβ, hz⟩ := Set.mem_iUnion₂.1 hz
    have : β = i := by
      fin_cases i <;> fin_cases β
      · rfl
      · exact absurd hβ (by decide)
      · exact absurd hβ (by decide)
      · rfl
    exact this ▸ hz
  refine Subtype.ext (Prod.ext (congrArg (fun t => t.1.1) (h 0)) (funext fun i => ?_))
  exact (hi T i).symm.trans ((congrArg (fun t => t.1.2 0) (h i)).trans (hi T' i))

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {X Y : NUpleSimplicialSpace.{0} 1}

/-- **States** below a chain `s` of cells, which may vary over `X`. -/
structure States (x : (R.obj (1 : ℕ)).Obj) (a b : ℕ)
    (s : X ⟶ (grids R).obj ((1 : ℕ), op ⦋a⦌, op ⦋b⦌)) where
  /-- The states, together with the chain. -/
  cell : X ⟶ (grids R).obj ((1 : ℕ), op ⦋a⦌, op ⦋b + 1⦌)
  upper : cell ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) = s
  low : cell ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0) =
    constAt x SegalGamma.collapse _ _ _
  wall (v : ⦋0⦌ ⟶ ⦋a⦌) : cell ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) =
    constAt x SegalGamma.collapse _ _ _

/-- **The value of a sheet with wells**, with states on the surfaces in the wells. -/
def WellCell.label (w : WellCell a b l) (hf : IsConstantOnSheets f x)
    (p : X ⟶ (Functor.const _).obj Δ[l]) (t : States x a b (p ≫ cellMap f w.base)) :
    X ⟶ (labelledWells b).space x ⦋a⦌ :=
  have h {j j' : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
      {g : (Functor.const _).obj Δ[l] ⟶ (grids R).obj j} {φ : j ⟶ j'}
      {c : (Functor.const _).obj Δ[l] ⟶ (grids R).obj j'} (e : g ≫ (grids R).map φ = c) :
      (p ≫ g) ≫ (grids R).map φ = p ≫ c :=
    (Category.assoc _ _ _).trans (congrArg (p ≫ ·) e)
  labelledWells.lift t.cell (p ≫ cellMap f w.floor) (p ≫ cellMap f w.sheet)
    (t.upper.trans (h (cellMap_gamma f w.floor _)).symm)
    ((h ((cellMap_gamma f w.floor _).trans ((congrArg (cellMap f) w.fold).trans
      (cellMap_right f w.sheet _).symm))).trans (Category.assoc _ _ _).symm) t.low
    (h ((cellMap_gamma f w.floor _).trans (w.line.cellMap_eq hf)))
    (h ((cellMap_right f w.sheet _).trans (w.top.cellMap_eq hf))) t.wall
    (fun v => h ((cellMap_left f w.floor v).trans ((w.floor_wall v).cellMap_eq hf)))
    fun v => h ((cellMap_left f w.sheet v).trans ((w.sheet_wall v).cellMap_eq hf))

namespace WellCell

variable (hf : IsConstantOnSheets f x) {l' : ℕ}

/-- The values of sheets agree if their cells do. -/
theorem label_ext {w : WellCell a b l} {w' : WellCell a b l'} {p : X ⟶ (Functor.const _).obj Δ[l]}
    {p' : X ⟶ (Functor.const _).obj Δ[l']} {t : States x a b (p ≫ cellMap f w.base)}
    {t' : States x a b (p' ≫ cellMap f w'.base)} (ht : t.cell = t'.cell)
    (hfloor : p ≫ cellMap f w.floor = p' ≫ cellMap f w'.floor)
    (hsheet : p ≫ cellMap f w.sheet = p' ≫ cellMap f w'.sheet) :
    w.label hf p t = w'.label hf p' t' :=
  labelledWells.hom_ext ht hfloor hsheet

/-- The value of a sheet with other states. -/
theorem comp_label (w : WellCell a b l) (g : Y ⟶ X) {p : X ⟶ (Functor.const _).obj Δ[l]}
    {t : States x a b (p ≫ cellMap f w.base)} {t' : States x a b ((g ≫ p) ≫ cellMap f w.base)}
    (ht : g ≫ t.cell = t'.cell) : g ≫ w.label hf p t = w.label hf (g ≫ p) t' :=
  labelledWells.hom_ext ht (Category.assoc g p (cellMap f w.floor)).symm
    (Category.assoc g p (cellMap f w.sheet)).symm

/-- The value of a sheet where a level is forgotten. -/
theorem label_face {w : WellCell a (b + 1) l} {w' : WellCell a b l} (i : Fin (b + 2))
    (hfloor : StableStrTuple.reindex (levelMap a (SimplexCategory.δ i)) w.floor = w'.floor)
    (hsheet : StableStrTuple.reindex (levelMap a (SimplexCategory.δ i.castSucc)) w.sheet = w'.sheet)
    {p : X ⟶ (Functor.const _).obj Δ[l]} {t : States x a (b + 1) (p ≫ cellMap f w.base)}
    {t' : States x a b (p ≫ cellMap f w'.base)}
    (ht : t.cell ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i.succ).op) = t'.cell) :
    w.label hf p t ≫ labelledWells.face i = w'.label hf p t' :=
  labelledWells.hom_ext ht
    ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) ((cellMap_right f w.floor _).trans
      (congrArg (cellMap f) hfloor))))
    ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) ((cellMap_right f w.sheet _).trans
      (congrArg (cellMap f) hsheet))))

/-- The value of a sheet with selected lines. -/
theorem label_restrict {a' : ℕ} {w : WellCell a b l} {w' : WellCell a' b l} (φ : ⦋a'⦌ ⟶ ⦋a⦌)
    (hfloor : StableStrTuple.reindex (columnMap φ b) w.floor = w'.floor)
    (hsheet : StableStrTuple.reindex (columnMap φ (b + 1)) w.sheet = w'.sheet)
    {p : X ⟶ (Functor.const _).obj Δ[l]} {t : States x a b (p ≫ cellMap f w.base)}
    {t' : States x a' b (p ≫ cellMap f w'.base)}
    (ht : t.cell ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) = t'.cell) :
    w.label hf p t ≫ ColumnSystem.restrict φ = w'.label hf p t' :=
  labelledWells.hom_ext ht
    ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) ((cellMap_left f w.floor _).trans
      (congrArg (cellMap f) hfloor))))
    ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) ((cellMap_left f w.sheet _).trans
      (congrArg (cellMap f) hsheet))))

end WellCell

end AdditionalLemmas.CircleCore

end
