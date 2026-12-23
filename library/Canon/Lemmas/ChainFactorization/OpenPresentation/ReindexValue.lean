/-
The value of a cell with relabelled boundaries.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.RelabellingValue
import Canon.Lemmas.ChainFactorization.OpenPresentation.UnionValue

/-!
# The value of a cell with relabelled boundaries

Relabelling the boundaries of a cell renames the tags of its outgoing boundaries and lists the
tags of both boundaries in another order.

## Main results

* `CellList.IsNodal.value_reindex`: relabelling conjugates the value by the permutations.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

variable {L : Type u} {α β α' β' : OpenClosedBoundary L} {K : Type w} [CommRing K] {dim : ℤ}
  (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

namespace CellList

/-- Relabelling the boundaries of a cell conjugates its value by the permutations of intervals. -/
theorem IsNodal.value_reindex {l : CellList α β} (hl : l.IsNodal) (e : BoundaryIso α α')
    (e' : BoundaryIso β β') (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (x : Φ.obj (openIntervals α)) :
    (l.reindex e e').value (discValues Φ) (Φ.perm e.intervalPerm x) =
      Φ.perm e'.intervalPerm (l.value (discValues Φ) x) := by
  classical
  set g := l.reindex e e' with hg
  have hgs : g.IsNodal := hl.reindex e e'
  have hα' : α'.numClosed = 0 := by
    rw [← Fintype.card_fin α'.numClosed, ← Fintype.card_congr e.closed, Fintype.card_fin, hα]
  have hO : β'.numOpen = β.numOpen := by
    rw [← Fintype.card_fin β'.numOpen, ← Fintype.card_congr e'.intervals, Fintype.card_fin]
  set n : ℕ → ℕ := fun i => if h : i < β.numOpen then (e'.intervals ⟨i, h⟩).val else i
    with hn
  have hninj : Function.Injective n := fun i k h => by
    simp only [hn] at h
    split_ifs at h with hi hk hk
    · exact Fin.mk.inj_iff.1 (e'.intervals.injective (Fin.ext h))
    · have := (e'.intervals ⟨i, hi⟩).isLt; omega
    · have := (e'.intervals ⟨k, hk⟩).isLt; omega
    · exact h
  set j : CornerTag L → CornerTag L := Prod.map (Sum.map id n) id with hj
  have hj2 : ∀ i, Prod.snd (j i) = Prod.snd i := fun _ => rfl
  have hjinj : Function.Injective j :=
    (Function.injective_id.sumMap hninj).prodMap Function.injective_id
  have hno : ∀ o : Fin β.numOpen, (e'.intervals o).val = n o.val := fun o => by
    simp [hn]
  have hslot : g.slotTags = l.slotTags.map j :=
    slotTags_transport (f := id) (fun _ _ => rfl) _ _ _ _
  obtain ⟨hc, hf⟩ := hl.retags_transport Φ hα hβ hj2 hjinj (f := id) (fun _ _ => rfl)
    (fW := e'.closed) (fCI := e.closed) (fOI := e.intervals) (fOO := e'.intervals)
    (fun o i => by simp [j, hno]) g.intervalAt
    fun a ha => by
      obtain ⟨i, hi, hm⟩ := hl.exists_mem_slotTags hα ha
      refine (hgs.intervalAt_of_mem hα' ?_).trans hi.symm
      rw [hslot]
      exact List.mem_map.2 ⟨_, hm, rfl⟩
  have hcj : List.Forall₂ (Emitter.Retags (lab := Prod.snd) (lab' := Prod.snd) (j := j) hj2)
      (l.emitters Φ) (g.emitters Φ) := hc
  have hfj : List.Forall₂ (Absorber.Retags (lab := Prod.snd) (lab' := Prod.snd) (j := j) hj2)
      (l.absorbers (discValues Φ)) (g.absorbers (discValues Φ)) := hf
  -- the boundaries in their old order
  have hinj' : l.inTags.map j = l.inTags := by
    rw [inTags, List.map_map]
    rfl
  have hcomp : ∀ o,
      ((Sum.inl (((g.filterMap CellItem.openInIndex).lookup (e.intervals o)).getD 0),
      (α'.src (e.intervals o), α'.tgt (e.intervals o))) : CornerTag L) =
      (Sum.inl (((l.filterMap CellItem.openInIndex).lookup o).getD 0), (α.src o, α.tgt o)) := by
    intro o
    obtain ⟨a, -, hm⟩ := hl.exists_inSlot o
    have hm' : CellItem.openIn (e.intervals o) a ∈ g := List.mem_map.2 ⟨_, hm, rfl⟩
    rw [hgs.lookup_openIn hm', hl.lookup_openIn hm, e.src_eq, e.tgt_eq]
  have hin : l.inTags.Perm g.inTags := by
    have hl' : l.inTags = ((List.finRange α.numOpen).map e.intervals).map fun o =>
        ((Sum.inl (((g.filterMap CellItem.openInIndex).lookup o).getD 0),
          (α'.src o, α'.tgt o)) : CornerTag L) := by
      rw [inTags, List.map_map]
      exact List.map_congr_left fun o _ => (hcomp o).symm
    rw [hl']
    exact (map_finRange_perm_equiv e.intervals).map _
  have hout : ((outTags β).map j).Perm (outTags β') := by
    have h' : (outTags β).map j = ((List.finRange β.numOpen).map e'.intervals).map fun o =>
        ((Sum.inr o.val, (β'.src o, β'.tgt o)) : CornerTag L) := by
      rw [outTags, List.map_map, List.map_map]
      refine List.map_congr_left fun o _ => ?_
      simp [j, hno, e'.src_eq, e'.tgt_eq]
    rw [h']
    exact (map_finRange_perm_equiv e'.intervals).map _
  have hp : (l.inTags.map j ++ emitted (g.emitters Φ)).Perm
      ((outTags β).map j ++ absorbed (g.absorbers (discValues Φ))) := by
    have h := (hl.perm_phase (discValues Φ) hα hβ).map j
    rwa [List.map_append, List.map_append, ← emitted_retag _ hcj, ← absorbed_retag _ hfj] at h
  have hN : (l.inTags.map j ++ emitted (g.emitters Φ)).Nodup := by
    have h := (hl.nodup_phase (Φ := Φ) hα).map hjinj
    rwa [List.map_append, ← emitted_retag _ hcj] at h
  set x₀ := Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x with hx₀
  have hR := phaseMap_retag hj2 hjinj hcj hfj (hl.perm_phase (discValues Φ) hα hβ)
    (hl.nodup_phase hα) x₀
  have hrel := phaseMap_relabel (show (l.inTags.map j).Perm g.inTags by rw [hinj']; exact hin) hout
    hp hN (retag hj2 l.inTags x₀)
  rw [hR] at hrel
  -- the two reorderings are the permutations
  set σ : IntervalPerm ((l.inTags.map j).map Prod.snd) (g.inTags.map Prod.snd) :=
    ((IntervalPerm.ofEq (show (l.inTags.map j).map Prod.snd = openIntervals α by
      rw [hinj']; exact l.map_snd_inTags)).trans e.intervalPerm).trans
      (IntervalPerm.ofEq g.map_snd_inTags.symm) with hσdef
  set τ : IntervalPerm (((outTags β).map j).map Prod.snd) ((outTags β').map Prod.snd) :=
    ((IntervalPerm.ofEq (show ((outTags β).map j).map Prod.snd = openIntervals β by
      rw [List.map_map]; exact map_snd_outTags)).trans e'.intervalPerm).trans
      (IntervalPerm.ofEq map_snd_outTags.symm) with hτdef
  have hσ : σ.KeepsTags Prod.snd := fun i => by
    have h := hcomp ⟨i.val, by simpa [inTags] using i.isLt⟩
    simp [σ, IntervalPerm.trans, IntervalPerm.ofEq, BoundaryIso.intervalPerm, inTags, j,
      List.get_eq_getElem] at h ⊢
    exact h
  have hτ : τ.KeepsTags Prod.snd := fun i => by
    simp [τ, IntervalPerm.trans, IntervalPerm.ofEq, BoundaryIso.intervalPerm, outTags, j,
      List.get_eq_getElem]
    exact ⟨hno _, e'.src_eq _, e'.tgt_eq _⟩
  have hnout : ((outTags β).map j).Nodup := (hp.nodup_iff.1 hN).of_append_left
  rw [Φ.relabel_eq_perm (show (l.inTags.map j).Perm g.inTags by rw [hinj']; exact hin)
      hN.of_append_left hσ, Φ.relabel_eq_perm hout hnout hτ, hσdef, hτdef] at hrel
  simp only [retag, hx₀, Φ.perm_trans, Φ.perm_ofEq_trans, Φ.perm_ofEq_self] at hrel
  have hexp : phaseExp dim g = phaseExp dim l := by
    have key : ∀ u : CellList α β, discDegree dim (u.reindex e e') = discDegree dim u ∧
        phaseExp dim (u.reindex e e') = phaseExp dim u := by
      intro u
      induction u with
      | nil => exact ⟨rfl, rfl⟩
      | cons z u ih =>
        simp only [CellList.reindex] at ih ⊢
        cases z <;> simp [CellItem.transport, discDegree_cons, phaseExp_cons,
          CellItem.emitDegree, CellItem.absorbDegree, CellItem.degree, CellItem.cellDim,
          CellItem.detCount, ih]
    exact (key l).2
  simp only [value, LinearMap.smul_apply, LinearMap.comp_apply, ← Units.smul_def,
    LinearMap.map_smul_of_tower, hexp]
  rw [hrel, Φ.perm_ofEq_trans, Φ.perm_ofEq_self]

end CellList

end ChainFactorization
