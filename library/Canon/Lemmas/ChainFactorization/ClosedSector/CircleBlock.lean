/-
The blocks of the boundary at one circle as discs beside intervals.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CircleBoundary
import Canon.Lemmas.ChainFactorization.ClosedSector.BlockDisc

/-!
# The blocks at one circle as generating discs

The disc of a block in the boundary of the generator of a cyclic word is, as a chain, a generating
disc beside intervals, for any relabellings of the two ends that number the intervals as the
rotated word does.

* `ChainFactorization.ClosedSector.chainClass_blockDisc`: the equation of chains.
-/

universe w u

namespace ChainFactorization.ClosedSector

open CellList

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ}

/-- The place in a word of the letter at place `k` of the word rotated by `j`. -/
theorem val_blockSlots (u : List L) (j k : ℕ) (hk : k < (blockSlots u j).length) :
    ((blockSlots u j)[k]).val = (k + (u.length - j)) % u.length := by
  simp [blockSlots, List.getElem_rotate]

/-- **A block disc is a generating disc beside intervals**: here the intervals of the disc are at
the places from `i` on of the rotated word, the others keep their order. -/
theorem chainClass_blockDisc {u : List L} {s i j : ℕ} (hi : i + s ≤ u.length)
    (h : i < (blockWord (u.rotate (u.length - j)) i s).length) {P : List (L × L)} {g : Disc L}
    (e : BoundaryIso (openBoundary (P ++ g.source)) (circleTarget u))
    (f : BoundaryIso (openBoundary (P ++ g.target))
      (circleTarget (blockWord (u.rotate (u.length - j)) i s)))
    (hs : g.source.length = s) (ht : g.target.length = 1) (hP : P.length + s = u.length)
    (hin : ∀ k : Fin g.source.length,
      (discIn e k).val = (i + k.val + (u.length - j)) % u.length)
    (hbeside : ∀ m : Fin P.length,
      (besideIn e f m).1.val =
          ((if m.val < i then m.val else m.val + s) + (u.length - j)) % u.length ∧
        (besideIn e f m).2.val = if m.val < i then m.val else m.val + 1)
    (hout : (discOut f ht).val = i) :
    chainClass K d ((g.cellBeside P).reindex e f) = chainClass K d (blockDisc u s i j h) := by
  have hu : (circleWord u 0).length = u.length := rfl
  have hR : (blockSlots u j).length = u.length := by simp
  have hins : ((blockSlots u j).drop i).take s = (List.finRange g.source.length).map (discIn e) :=
    List.ext_getElem (by simp [hs, hu]; omega) fun k hk _ => Fin.ext (by
      rw [List.getElem_take, List.getElem_drop, val_blockSlots]
      simp [hin])
  have ho : circleSlot _ (⟨i, h⟩ : Fin (blockWord (u.rotate (u.length - j)) i s).length) =
      discOut f ht := Fin.ext (by rw [val_circleSlot, hout])
  rw [(chainClass_cellBeside (K := K) (d := d) e f ht _ (List.Perm.refl _)).1, blockDisc, hins, ho]
  congr 2
  have hv : (circleTarget (blockWord (u.rotate (u.length - j)) i s)).numOpen = P.length + 1 := by
    have := Fintype.card_congr f.intervals
    simp [openBoundary, ht] at this
    simp [← this]
  have hfilter : (List.finRange
      (circleTarget (blockWord (u.rotate (u.length - j)) i s)).numOpen).filter
        (fun o' => decide (o' ≠ discOut f ht)) =
      (List.finRange P.length).map fun m => (besideIn e f m).2 := by
    refine List.Perm.eq_of_pairwise' (r := fun a b => a.val < b.val) ?_ ?_
      ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ?_).2 fun a => ?_)
    · exact List.Pairwise.filter _ (List.pairwise_lt_finRange _)
    · exact List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun {m m'} (hm : m < m') => by
        show (besideIn e f m).2.val < (besideIn e f m').2.val
        rw [(hbeside m).2, (hbeside m').2]
        split_ifs <;> omega)
    · exact (List.nodup_finRange _).map fun m m' hm => Fin.ext (by
        have := congrArg Fin.val hm
        rw [(hbeside m).2, (hbeside m').2] at this
        split_ifs at this <;> omega)
    · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      refine ⟨fun ha => ?_, ?_⟩
      · have hne : a.val ≠ i := fun e' => ha (Fin.ext (e'.trans hout.symm))
        have := a.isLt
        refine
          ⟨⟨if a.val < i then a.val else a.val - 1, by split_ifs <;> omega⟩, Fin.ext ?_⟩
        rw [(hbeside _).2]
        simp only
        split_ifs <;> omega
      · rintro ⟨m, rfl⟩ e'
        have := congrArg Fin.val e'
        rw [(hbeside m).2, hout] at this
        split_ifs at this <;> omega
  rw [hfilter]
  refine List.ext_getElem (by simp [hu]; omega) fun m hm hm' => ?_
  simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange]
  refine Prod.ext (Fin.ext ?_) rfl
  rw [(hbeside _).1]
  have hm'' : m < P.length := by simpa using hm
  have htake : ((blockSlots u j).take i).length = i := by simp [hu]; omega
  by_cases hmi : m < i
  · rw [List.getElem_append_left (htake.symm ▸ hmi), List.getElem_take, val_blockSlots]
    simp [hmi]
  · rw [List.getElem_append_right (by omega), List.getElem_drop, val_blockSlots]
    simp only [htake, Fin.val_cast, if_neg hmi]
    congr 1
    omega

end ChainFactorization.ClosedSector
