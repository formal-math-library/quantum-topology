/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Labels.EmptyColumns
import Canon.Lemmas.CircleCore.States.ContinuationProducts
import Canon.Lemmas.CircleCore.States.PairLines
import Canon.Lemmas.CircleCore.States.SheetUnits

/-!
# The value of a disc without holes

A sheet over a surface without points has no wells. So the unit, as a state on such a surface, has
the unit of the products of sheets as its value. This is also the value of a disc without holes, as
a state on the bounding circle.

## Main definitions and results

* `AdditionalLemmas.CircleCore.exists_part_eq_empty`: surfaces without points have sheets without pits.
* `AdditionalLemmas.CircleCore.objMap_label_eq_plainObj`: the labels of these sheets.
* `AdditionalLemmas.CircleCore.emptyValue`: the value of the unit, as a state without circles.
* `AdditionalLemmas.CircleCore.discValue`: the value of a disc without holes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion Set
open AdditionalLemmas.Discs (Chain Continuation Filled SurfaceFamily circle)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h : IsAdapted f x) {b : ℕ}

/-- **A surface without points** has no wells: its sheets with the unit as a state are plain. -/
theorem objMap_label_eq_plainObj {s : (Discs.Bord 1 b).Obj} (e : SheetOver s)
    (he : ∀ β, e.1.colouring.part β = ∅) {T : (Fill f s).Obj}
    (hT : objMap (fillingsι _) T = unitObj (exists_unique_of_subsingleton x h.target.point) _) :
    objMap (e.label h) T = labelledWells.plainObj x ⦋1⦌ b := by
  obtain ⟨⟨Z, Y, hs, P⟩, c⟩ := e
  let t := pointStates (x := x) h.target.point h.clusters (by norm_num) Y hs T fun _ : Fin 1 => c
  have ht : t.cell = constHom (objMap (fillingsι _) T) _ := constHom_comp _ _
  have h₁ := simplexPoint_labels h.target.point h.sheets h.clusters (by norm_num) Y hs T _ ht
  have h₂ := Stack.label_restrict_eq_plain Y.isInside_iUnion (fun _ : Fin 1 => c) (𝟙 _)
    (fun q hq => by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
      exact absurd hβ (he β ▸ notMem_empty q)) h.sheets t ((congrArg (t.cell ≫ ·)
        ((grids R).map_id _)).trans ((Category.comp_id _).trans (ht.trans
          (hT ▸ constAt_collapse h.target.point _ _))))
  rw [restrict_eq_id rfl, Category.comp_id, ← h₁] at h₂
  have h₃ := (simplexPoint_comp_map_const ((h.cover s).family ⟨Z, Y, hs, P⟩) c T).symm.trans
    (congrArg (fun t => t.app (op (zeroIndex 1))) h₂)
  have h₄ {X : SSet.{0}} (y : X _⦋0⦌) (p) : (SSet.const y : Δ[0] ⟶ X).app (op ⦋0⦌) p = y := by simp
  exact (h₄ _ _).symm.trans
    (congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h₃)

/-- The surface without points, with given levels. -/
def Stack.empty (c : Fin (b + 1) →o ℝ) : Stack b where
  M _ := c (Fin.last b) + 2
  c := c
  contDiff := contDiff_const
  mono := c.monotone
  regular j q hq := absurd hq.2 (by have := c.monotone (Fin.le_last j); linarith)

/-- It has no pits. -/
def Stack.emptyColouring (c : Fin (b + 1) →o ℝ) : Colouring (Stack.empty c) 1 :=
  (Stack.empty c).colouring (P := ∅)
    (fun q hq => absurd (show c (Fin.last b) + 2 ≤ c (Fin.last b) + 1 from hq) (by norm_num))
    isCompact_empty (empty_subset _)

/-- **Surfaces without points** have sheets without pits. -/
theorem exists_part_eq_empty {s : (Discs.Bord 1 b).Obj} (hs : s.1.2 0 = ∅) (e : SheetOver s) :
    ∃ e' : SheetOver s, ∀ β, e'.1.colouring.part β = ∅ := by
  let c : Fin (b + 1) →o ℝ := ⟨e.1.stack.c, e.1.stack.mono⟩
  have h : (Stack.emptyColouring c).bordism 0 = s := by
    refine Subtype.ext (Prod.ext (congrArg (fun t => t.1.1) e.1.bordism_eq) (funext fun β => ?_))
    obtain rfl := Fin.fin_one_eq_zero β
    refine Eq.trans (eq_empty_of_forall_notMem fun z hz => ?_) hs.symm
    obtain ⟨q, hq, -⟩ := Colouring.exists_of_mem _ hz
    exact hq
  let i : Chart s := ⟨_, _, h, Colouring.wholePlate _⟩
  exact ⟨⟨i, i.nonempty_sheets.some⟩, fun _ => rfl⟩

section Value

variable {B : Type*} [Category* B] [MonoidalCategory B] {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (u : 𝟙_ B ≅ F.obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌)))

/-- **The value of the unit**, as a state on a surface without points. -/
def emptyValue {w : Filled f 1 b 0} (hw : w.bordism.1.2 0 = ∅) (hw' : objMap (fillingsι _) w.cell =
    unitObj (exists_unique_of_subsingleton x h.target.point) _) (e : SheetOver w.bordism) :
    𝟙_ B ≅ valueAt h F w e :=
  have h₁ := (exists_part_eq_empty hw e).choose_spec
  sheetUnit h.target u b ≪≫ eqToIso (congrArg (fun l => (sheetValue h.target F b).obj (hoCat.mk l))
    (objMap_label_eq_plainObj h _ h₁ hw').symm) ≪≫ changeAt h F w _ e

/-- A disc without holes has no circles at its lower end. -/
theorem lower_end_eq_empty {Z : SurfaceFamily 0} (hZ : Z.discs = ∅) :
    (objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) Z.bordism).1.2 0 = ∅ := by
  obtain ⟨S, hS, -, h⟩ := exists_lower_end Z
  refine hS.graph.trans (eq_empty_of_forall_notMem ?_)
  rintro _ ⟨y, -, hy, hq, -⟩
  rw [hS.cuts] at hy
  obtain ⟨d, hd, -⟩ := h _ (hq.trans_le (hy 1).2.le)
  exact notMem_empty d (hZ ▸ hd)

/-- **The value of a disc without holes**, with the unit as the state at its lower end. -/
def discValue (D : SheetOver circle) {r : Chain (Fill f circle) 0} {c : Continuation f r}
    (hc : c.surface.discs = ∅) (hc' : (c.chain.face 1).cell.1 ∈ (unitCells R _ _).obj _) :
    𝟙_ B ≅ (D.value h F).obj (hoCat.mk r) :=
  let p := ascent c rfl
  emptyValue h u (w := c.chain.face 1) (lower_end_eq_empty hc) (hc'.choose_spec.symm.trans
    (congrArg _ (grids_zero_ext (exists_unique_of_subsingleton x h.target.point) _ _)))
      p.lowSheet ≪≫ (p.value h F D p.lowSheet).symm

end Value

end AdditionalLemmas.CircleCore

end
