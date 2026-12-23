/-
Columns of sheets without pits.
-/
import Canon.Lemmas.CircleCore.Columns.PlainLabels
import Canon.Lemmas.CircleCore.Labels.ColumnParts

/-!
# Columns without pits

Between lines without pits a sheet over a surface is plain. So its label has no wells there.

## Main results

* `AdditionalLemmas.CircleCore.Stack.label_restrict_eq_plain`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore.Stack

variable {a a' b l : ℕ} {Z : Stack b} {X : Site a} (hZ : Z.IsInside X.pit)
  (u : Fin (l + 1) → (Z.over X).space.carrier) (φ : ⦋a'⦌ ⟶ ⦋a⦌)
  (hX : ∀ q ∈ X.pit, q ∈ X.left (φ.toOrderHom 0) ∨ q ∈ X.right (φ.toOrderHom (Fin.last _)))

include hX

omit hZ in
theorem notMem_of_mem_column (c : (Z.over X).space.carrier) {q : ℝ × ℝ}
    (hq : q.2 ∈ Ioo (c.1.1 0 (φ.toOrderHom 0)).1 (c.1.1 0 (φ.toOrderHom (Fin.last _))).2) :
    q ∉ X.pit := fun h => by
  have H : (Z.over X).IsSurface c.1 := c.2
  exact (hX q h).elim (fun e => (H.left _ q e).not_gt hq.1) fun e => (H.right _ q e).not_gt hq.2

theorem isPlain_reindex_sheet : IsPlain (a := a') (b := b + 1) (𝟙 _)
    (StableStrTuple.reindex (columnMap φ (b + 1)) (cell hZ u).sheet) := by
  refine Pits.isPlain_of_hasGraph u (g := fun _ => OrderHom.id) (Pits.hasGraph_simplex u) _
    fun j s x t ht => ?_
  have H : (Z.over X).IsSurface ((Z.over X).space.mix u s).1 := ((Z.over X).space.mix u s).2
  have hq : (x, t 0) ∉ X.pit := notMem_of_mem_column φ hX ((Z.over X).space.mix u s) (ht 0)
  fin_cases j
  exact (Eq.congr_left (H.sheet_eq.2.2.2.1 _ hq)).trans (and_iff_right rfl).symm

theorem isPlain_reindex_floor : IsPlain (a := a') (b := b) (SegalGamma.insertion 0)
    (StableStrTuple.reindex (columnMap φ b) (cell hZ u).floor) := by
  refine Pits.isPlain_of_hasGraph u (Pits.hasGraph_floor (Z.isWell_over X) (isOver_over hZ) u) _
    fun j s x t ht => ?_
  have hq : (x, t 0) ∉ X.pit := notMem_of_mem_column φ hX ((Z.over X).space.mix u s) (ht 0)
  fin_cases j
  · exact (and_iff_right rfl).symm
  · exact iff_of_false (fun h => hq h.1) fun h => absurd h.1 (by decide)

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {D : NUpleSimplicialSpace.{0} 1} {p : D ⟶ (Functor.const _).obj Δ[l]}

/-- **Between lines without pits there are no wells.** -/
theorem label_restrict_eq_plain (hf : IsConstantOnSheets f x)
    (t : States x a b (p ≫ cellMap f (cell hZ u).base))
    (ht : t.cell ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) = constAt x SegalGamma.collapse _ _ _) :
    (cell hZ u).label hf p t ≫ ColumnSystem.restrict φ = labelledWells.plain x ⦋a'⦌ b D :=
  labelledWells.hom_ext ht
    ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) ((cellMap_left f (cell hZ u).floor φ).trans
      ((isPlain_reindex_floor hZ u φ hX).cellMap_eq hf))))
    ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) ((cellMap_left f (cell hZ u).sheet φ).trans
      ((isPlain_reindex_sheet hZ u φ hX).cellMap_eq hf))))

end AdditionalLemmas.CircleCore.Stack

end
