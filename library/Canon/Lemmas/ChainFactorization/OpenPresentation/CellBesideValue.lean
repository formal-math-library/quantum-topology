/-
The value of the cell of a disc beside strips.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.BesideValue
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscValue
import Canon.Lemmas.ChainFactorization.OpenPresentation.ReindexValue

/-!
# The value of a disc beside strips

The cell of a generating disc beside strips is, up to the weight of the disc, the operation of
the disc at those intervals.

## Main results

* `ChainFactorization.Disc.value_cellBeside`: the value of the cell of a disc beside strips.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

variable {L : Type u}

/-- Juxtaposition of lists of intervals keeps every position. -/
theorem intervalPerm_appendIso (a b : List (L × L)) :
    (appendIso a b).intervalPerm =
      IntervalPerm.ofEq ((openIntervals_union _ _).trans (by
        rw [openIntervals_openBoundary, openIntervals_openBoundary, openIntervals_openBoundary])) :=
  IntervalPerm.ext_val fun _ => rfl

namespace Disc

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

/-- The value of the cell of a disc beside strips is the weight times the operation of the
disc. -/
theorem value_cellBeside (g : Disc L) (α : List (L × L)) (x : Φ.obj (α ++ g.source)) :
    (g.cellBeside α).value (discValues Φ)
        (Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary (α ++ g.source)).symm) x) =
      g.weight • Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary (α ++ g.target)).symm)
        (Φ.act g α x) := by
  have hs : α ++ g.source =
      openIntervals (openBoundary α) ++ openIntervals (openBoundary g.source) := by
    rw [openIntervals_openBoundary, openIntervals_openBoundary]
  set m := (openBoundary g.target).numOpen with hm
  set A := bystanderTags (openBoundary α) m with hA
  have hα : A.map Prod.snd = α :=
    (map_snd_bystanderTags _ _).trans (openIntervals_openBoundary α)
  have hN : ((A ++ g.cell.inTags) ++ emitted (g.cell.emitters Φ)).Nodup := by
    rw [List.append_assoc]
    refine List.nodup_append.2 ⟨?_, g.isNodal_cell.nodup_phase (Φ := Φ) rfl, ?_⟩
    · refine (List.nodup_finRange _).map fun i k h => Fin.ext ?_
      simp at h
      omega
    · intro t ht s hs' e
      subst e
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 ht
      have hmem := (g.isNodal_cell.perm_phase (discValues Φ) rfl rfl).mem_iff.1 hs'
      rcases List.mem_append.1 hmem with h | h
      · obtain ⟨i, -, hi⟩ := List.mem_map.1 h
        have := i.isLt
        simp at hi
        omega
      · rw [absorbers_cell] at h
        simp [absorbed, (discValues Φ).tags_disc, cornerTags_cornerWord, sourceTag,
          closingTag] at h
  have hsurf : (CellList.relabelling (openBoundary α) (openBoundary α) (Equiv.refl _)
      (Equiv.refl _)).IsNodal :=
    CellList.isNodal_relabelling _ _ _ _ (fun _ => rfl) fun _ => rfl
  have h₁ := (hsurf.disjointUnion g.isNodal_cell).value_reindex Φ (appendIso α g.source)
    (appendIso α g.target) rfl rfl
    (Φ.perm (IntervalPerm.ofEq (openIntervals_union _ _).symm)
      (Φ.perm (IntervalPerm.ofEq hs) x))
  have h₂ := g.isNodal_cell.value_relabelling_disjointUnion Φ
    (BoundaryIso.refl (openBoundary α)) rfl rfl rfl (Φ.perm (IntervalPerm.ofEq hs) x)
  have h₃ := phaseMap_cell Φ g hN (Φ.perm (IntervalPerm.ofEq (congrArg (· ++ g.source) hα.symm)) x)
  rw [intervalPerm_appendIso, intervalPerm_appendIso] at h₁
  simp only [Φ.perm_ofEq_trans] at h₁
  rw [act_ofEq Φ hα.symm g x] at h₃
  simp only [Φ.perm_ofEq_trans] at h₃
  rw [phaseExp_cell, Int.negOnePow_zero, one_smul] at h₂
  simp only [Φ.perm_ofEq_trans] at h₂
  erw [h₃] at h₂
  rw [BoundaryIso.intervalPerm_refl] at h₂
  simp only [map_zsmul, Φ.perm_ofEq_trans] at h₂
  rw [show ((IntervalPerm.refl (openIntervals (openBoundary α))).append
      (IntervalPerm.refl (openIntervals (openBoundary g.target)))) = IntervalPerm.refl _ from
    IntervalPerm.ext_val fun i => by simp [IntervalPerm.val_append]; omega, Φ.perm_refl,
    Φ.perm_ofEq_trans] at h₂
  refine h₁.trans ((congrArg _ h₂).trans ?_)
  rw [map_zsmul, Φ.perm_ofEq_trans]

end Disc

end ChainFactorization
