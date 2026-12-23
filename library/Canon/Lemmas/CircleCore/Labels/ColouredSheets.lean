/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Colours
import Canon.Lemmas.CircleCore.Labels.Surfaces

/-!
# Sheets over surfaces in several colours

A surface in several colours lies in the wells of a sheet whose lines may run between the colours.

## Main definitions and results

* `AdditionalLemmas.CircleCore.Colouring.members`: the surfaces of the colours, with the lines of a
  sheet.
* `AdditionalLemmas.CircleCore.Colouring.gamma_members`: the colours, with the lines of a sheet, form
  what is in its wells.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b l m : ℕ} {Z : Stack b}

/-- The levels and lines of a sheet over a surface. -/
theorem Stack.isCutAt_line {X : Site a} (u : Fin (l + 1) → (Z.over X).space.carrier) :
    Z.IsCutAt X.pit (Pits.line u).I where
  levels i := by
    have h (s) : (Z.over X).IsSurface ((Z.over X).space.mix u s).1 := ((Z.over X).space.mix u s).2
    fin_cases i
    · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
        (funext fun j => funext fun s => ?_)
      · exact (Pits.line_levels u j s).1.trans (levels_over (h s) j).1
      · exact (Pits.line_levels u j s).2.trans (levels_over (h s) j).2
    · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
        (funext fun j => funext fun s => ?_)
      · exact congrArg Prod.fst (congrFun (h s).two _)
      · exact congrArg Prod.snd (congrFun (h s).two _)
  line j s q hq hj := by
    have h : (Z.over X).IsSurface ((Z.over X).space.mix u s).1 := ((Z.over X).space.mix u s).2
    exact h.notMem (j := j) hj hq

namespace Colouring

variable (Y : Colouring Z m) {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {P : Y.Ground}
  (u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier)

/-- The surfaces of the colours, with the lines of a sheet. -/
def members : PlanarFamily m (steps a b) l :=
  Y.family (Stack.isCutAt_line u)

/-- **Together the surfaces of the colours are what is in the wells.** -/
theorem gamma_members {f : Fin (m + 1) → Fin 2} (hf : ∀ β : Fin m, f β.succ = 1) :
    (Y.members u).toTuple.gamma f = (Stack.cell Y.isInside_iUnion u).base := by
  refine (PlanarFamily.toTuple_gamma _ f (Pits.lower u (Stack.isOver_over Y.isInside_iUnion)) rfl
    fun j => Set.ext fun x => ?_).trans (Pits.base_sheetCell _ _ _).symm
  obtain rfl := Fin.fin_one_eq_zero j
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨hx, hb⟩
    have ht := Colouring.level_mem (Stack.isCutAt_line u) hb
    have hx' : Z.M (x.1 0, x.2.1 0) = x.2.1 1 := hx
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (interior_subset (Y.isInside_iUnion _ (hx'.trans_le ht.2.le)))
    exact ⟨β, hf β, (Y.eq_iff (Ioo_subset_Icc_self ht)).2 ⟨hβ, hx'⟩, hb⟩
  · rintro ⟨β, -, hx, hb⟩
    have ht := Colouring.level_mem (Stack.isCutAt_line u) hb
    exact ⟨((Y.eq_iff (Ioo_subset_Icc_self ht)).1 hx).2, hb⟩

end Colouring

end AdditionalLemmas.CircleCore

end
