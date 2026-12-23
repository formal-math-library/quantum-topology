/-
Units beside intervals.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CellSurface
import Canon.Lemmas.ChainFactorization.ClosedSector.BlockDisc

/-!
# The unit of a generator as the generating unit disc beside intervals

* `ChainFactorization.ClosedSector.chainClass_unitDisc`: the equation of chains.
-/

universe w u

namespace ChainFactorization.ClosedSector

open CellList

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ}

/-- **The unit at an interval is the unit disc beside the others.** -/
theorem chainClass_unitDisc {T : OpenClosedBoundary L} (hT : T.numClosed = 0) (j : Fin T.numOpen)
    {P : List (L × L)} {a : L}
    (e : BoundaryIso (openBoundary (P ++ (Disc.unit a).source)) (dropBoundary T j))
    (f : BoundaryIso (openBoundary (P ++ (Disc.unit a).target)) T)
    (hout : discOut f rfl = j)
    (hbeside : ∀ m, (besideIn e f m).2 = dropSlot j (besideIn e f m).1) :
    chainClass K d (((Disc.unit a).cellBeside P).reindex e f) = chainClass K d (unitCell T j) := by
  set rest : List (Fin (T.numOpen - 1) × Fin T.numOpen) :=
    (List.finRange (T.numOpen - 1)).map fun i => (i, dropSlot j i) with hrestdef
  have hP : P.length = T.numOpen - 1 := by
    have := Fintype.card_congr e.intervals
    simpa [openBoundary, Disc.source] using this
  have hrest : rest.Perm ((List.finRange P.length).map (besideIn e f)) := by
    rw [show besideIn e f = (fun i => (i, dropSlot j i)) ∘ fun m => (besideIn e f m).1 from
      funext fun m => Prod.ext rfl (hbeside m), ← List.map_map]
    refine List.Perm.map _ ((List.perm_ext_iff_of_nodup (List.nodup_finRange _) ?_).2 fun i => ?_)
    · exact (List.nodup_finRange _).map fun m m' h => Fin.castAdd_injective _ _
        ((appendIso P (Disc.unit a).source).intervals.injective (e.intervals.injective h))
    · simp only [List.mem_finRange, true_iff, List.mem_map, true_and]
      obtain ⟨x, rfl⟩ := e.intervals.surjective i
      refine ⟨⟨x.val, x.isLt.trans_eq (by simp [openBoundary, Disc.source])⟩,
        congrArg _ (Fin.ext rfl)⟩
  obtain ⟨e₁, h₁⟩ := chainClass_cellBeside (K := K) (d := d) e f rfl rest hrest
  have hsrc : T.src j = T.tgt j := by
    have h₂ : T.src (discOut f rfl) = a :=
      ((f.src_eq _).trans ((appendIso P _).src_eq _)).trans (Fin.append_right _ _ _)
    have h₃ : T.tgt (discOut f rfl) = a :=
      ((f.tgt_eq _).trans ((appendIso P _).tgt_eq _)).trans (Fin.append_right _ _ _)
    rw [← hout]
    exact h₂.trans h₃.symm
  let r : ℕ → ℕ := fun x => if x = 0 then 2 else if x % 2 = 1 then x + 4 else x + 2
  have e₂ := chainClass_map_mapSlots_of_injOn (K := K) (d := d)
    (isNodal_unitCell j hT hsrc) (g := r) fun x _ y _ h => by
      simp only [r] at h
      split_ifs at h <;> omega
  have hr : ∀ i : ℕ, r (2 * i + 1) = 2 * i + 5 ∧ r (2 * i + 2) = 2 * i + 4 := fun i => by
    simp [r]
  rw [e₁, ← e₂, hout]
  refine congrArg _ ?_
  simp [blockCell, unitCell, unitStrips, hrestdef, stripItems, Disc.source, CellItem.mapSlots,
    List.flatMap_map, List.map_flatMap, hr, show r 0 = 2 from rfl]
  rfl

end ChainFactorization.ClosedSector
