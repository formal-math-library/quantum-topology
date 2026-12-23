import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Intrinsic

/-!
# Charts of star families along maps of parameters

A chart of a star family read along a map of simplices is one of the reindexed family, positive
when the chart is.  So two positive charts of a family and of a reindexing of it have, along the
map, the same fold, critical values, centres, points, frames and labels.

## Main definitions

* `CobordismLow.Sites.BirthChart.reindex`: the chart of a reindexed family.

## Main results

* `CobordismLow.Sites.BirthChart.frame_reindex`, `IsPositive.reindex`.
* `CobordismLow.Sites.BirthChart.fold_eq_reindex`, `centre_eq_reindex`, `point_eq_reindex`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)

noncomputable section

namespace CobordismLow.Sites.BirthChart

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a} (C : BirthChart ε σ) (f : b ⟶ a)

/-- The chart of the reindexed family. -/
def reindex : BirthChart ε (σ.reindex some (fun _ ↦ OrderHom.id) f) :=
  C.piece (Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f)
    (fun s j ↦ ⟨j, le_rfl⟩) fun s j v _ x hx _ ↦ by
      obtain ⟨β, hβ⟩ := mem_iUnion.1
        (C.point_mem (q := (![x, 0], Canon.TopologicalSimplex.map f s)) hx)
      refine mem_iUnion.2 ⟨β, (σ.family.mem_reindex_part_iff f).2 ?_⟩
      simpa [point, inclPoint_eq] using hβ

/-- The fold of the reindexed chart. -/
theorem foldSet_reindex (s : Canon.TopologicalSimplex b.len) :
    (C.reindex f).foldSet s = C.foldSet (Canon.TopologicalSimplex.map f s) := by
  refine Set.ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.point_mem (q := (![x, 0], Canon.TopologicalSimplex.map f s)) hx)
  refine mem_iUnion.2 ⟨β, (σ.family.mem_reindex_part_iff f).2 ?_⟩
  simpa [point, inclPoint_eq] using hβ

/-- The centres of the reindexed chart. -/
theorem centre_reindex (s : Canon.TopologicalSimplex b.len) :
    (C.reindex f).centre s = C.centre (Canon.TopologicalSimplex.map f s) := by
  refine (C.isStarFold.eq_levelPoint (isLevel_lowerLevel (θ := 1 / 2) (by norm_num) (by norm_num))
      ?_ ?_ :)
  · rw [← C.foldSet_reindex f s]
    exact (C.reindex f).centre_mem s
  · exact ((C.reindex f).isStarFold.levelPoint_spec
      (isLevel_lowerLevel (by norm_num) (by norm_num)) s).2

/-- The frames and labels of the reindexed chart. -/
theorem frame_reindex {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len}
    (hq : q ∈ (C.reindex f).dom) :
    (C.reindex f).frame q = C.frame (q.1, Canon.TopologicalSimplex.map f q.2) ∧
      (C.reindex f).tag q = C.tag (q.1, Canon.TopologicalSimplex.map f q.2) :=
  C.frame_piece _ _ _ hq

/-- A reindexed positive chart is positive. -/
theorem IsPositive.reindex {C : BirthChart ε σ} (h : C.IsPositive) :
    (C.reindex f).IsPositive := fun s ↦ by
  rw [(C.frame_reindex f ((C.reindex f).centre_mem s)).1, C.centre_reindex f s]
  exact h _

variable {τ : StructuredFamily (fieldStructure labelType) m k b}
  (hτ : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : BirthChart ε τ)
include hτ

/-- Charts of a family and of a reindexing have, along the map, the same fold and there the same
critical values with all derivatives. -/
theorem fold_eq_reindex (s : Canon.TopologicalSimplex b.len) :
    C'.foldSet s = C.foldSet (Canon.TopologicalSimplex.map f s) ∧
      ∀ x ∈ C'.foldSet s, ∀ j, iteratedDeriv j (fun X ↦ C'.profile (X, s)) x =
        iteratedDeriv j (fun X ↦ C.profile (X, Canon.TopologicalSimplex.map f s)) x := by
  subst hτ
  exact ⟨((C.reindex f).foldSet_eq C' s).trans (C.foldSet_reindex f s),
    fun x hx j ↦ ((C'.fold_eq (C.reindex f) hx).2.2 j).symm⟩

/-- Charts of a family and of a reindexing have, along the map, the same centres. -/
theorem centre_eq_reindex (s : Canon.TopologicalSimplex b.len) :
    C'.centre s = C.centre (Canon.TopologicalSimplex.map f s) := by
  subst hτ
  exact ((C.reindex f).centre_eq C' s).trans (C.centre_reindex f s)

/-- Positive charts of a family and of a reindexing have, along the map, the same points, frames
and labels over the fold. -/
theorem point_eq_reindex (hC : C.IsPositive) (hC' : C'.IsPositive)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ C'.dom)
    (hx : q.1 0 ∈ C'.foldSet q.2) :
    (q.1, Canon.TopologicalSimplex.map f q.2) ∈ C.dom ∧
      (C'.point q).1 = (C.point (q.1, Canon.TopologicalSimplex.map f q.2)).1 ∧
      C'.frame q = C.frame (q.1, Canon.TopologicalSimplex.map f q.2) ∧
      C'.tag q = C.tag (q.1, Canon.TopologicalSimplex.map f q.2) := by
  subst hτ
  have hR := hC.reindex f
  obtain ⟨hq', hp⟩ := C'.point_eq (C.reindex f) hC' hR hq hx
  obtain ⟨hF, ht⟩ := C'.frame_eq (C.reindex f) hC' hR hq hx
  obtain ⟨hF', ht'⟩ := C.frame_reindex f hq'
  refine ⟨hq'.1, ?_, hF.symm.trans hF', ht.symm.trans ht'⟩
  rw [← hp]
  simp [point, reindex, piece, ofLevels, inclPoint_eq]

end CobordismLow.Sites.BirthChart
