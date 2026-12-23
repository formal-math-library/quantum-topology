/-
The class of a plat of a frame with its two rows of leaves exchanged.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.FrameClass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SwapWords

/-!
# Frames with exchanged rows as plats

The crossings of a frame between the crossing of its two rows of leaves undone and that crossing
make a plat with the rows in the other order, with the linking of the frame renumbered.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.swapBottom`: the bottom arcs with the rows exchanged.
* `FiniteTypeFoundations.CylinderLie.swappedCrossings`: the crossings of that plat.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_isPlatClass_swap`.
-/

open TangleB Matrix
open FiniteTypeFoundations.DeltaTangle (dirWeight)
open FiniteTypeFoundations.LinkedRings (blockWord permuteBy_blockWord)

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g m n : ℕ}

/-- The bottom arcs with the two rows of leaves exchanged. -/
def swapBottom (g m n : ℕ) : Fin (g + (n + m)) ≃ Fin (g + (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin g)) finAddFlip).trans finSumFinEquiv)

/-- The crossing of the rows undone, the crossings of a frame and the crossing of the rows. -/
def swappedCrossings (m n : ℕ) (col : Fin (n + m) → LeafSite g (n + m)) : List (ℕ × Bool) :=
  undoCrossings (shiftBy (2 * g) (pairsBlock m n)) ++ frameCrossings col ++
    shiftBy (2 * g) (pairsBlock m n)

theorem lt_of_mem_shiftBy_pairsBlock {c : ℕ × Bool}
    (h : c ∈ shiftBy (2 * g) (pairsBlock m n)) : c.1 + 1 < 2 * (g + (m + n) + g) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
  have := lt_of_mem_blockWord hd
  simp only
  omega

/-- The crossings of a frame are on its strands. -/
theorem lt_of_mem_frameCrossings {M : ℕ} {col : Fin M → LeafSite g M} {c : ℕ × Bool}
    (h : c ∈ frameCrossings col) : c.1 + 1 < 2 * (g + M + g) := by
  obtain ⟨v, hv, -⟩ := exists_word_frameBraid col
  exact lt_of_mem_positions (hv.symm ▸ h)

theorem lt_of_mem_swappedCrossings {col : Fin (n + m) → LeafSite g (n + m)} {c : ℕ × Bool}
    (h : c ∈ swappedCrossings m n col) : c.1 + 1 < 2 * (g + (m + n) + g) := by
  simp only [swappedCrossings, List.mem_append] at h
  rcases h with (h | h) | h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact lt_of_mem_shiftBy_pairsBlock (c := d) (List.mem_reverse.1 hd)
  · have := lt_of_mem_frameCrossings h
    omega
  · exact lt_of_mem_shiftBy_pairsBlock h

/-- The ends of renamed arcs. -/
private theorem pairEnds_map {α β : Type*} (e : α → β) (l : List α) :
    pairEnds (l.map e) = (pairEnds l).map (Prod.map e id) := by
  simp [pairEnds, List.flatMap_map, List.map_flatMap]

/-- The ends below a plat with the rows exchanged, brought to their order. -/
private theorem permuteBy_pairEnds_swap (g m n : ℕ) :
    permuteBy (shiftBy (2 * g) (pairsBlock m n))
        ((pairEnds (platArcs g (g + (n + m)))).map
          (Prod.map (Sum.map id (swapBottom g m n)) id)) =
      pairEnds (platArcs g (g + (m + n))) := by
  have hf : ∀ {β : Type} {a b : ℕ} (F : Fin (a + b) → β), (List.finRange (a + b)).map F =
      (List.finRange a).map (fun i => F (Fin.castAdd b i)) ++
        (List.finRange b).map (fun i => F (Fin.natAdd a i)) := fun F => by
    simpa [← List.map_eq_flatMap] using flatMap_finRange_add fun x => [F x]
  have happ : ∀ {α : Type} (a b : List α), pairEnds (a ++ b) = pairEnds a ++ pairEnds b :=
    fun a b => List.flatMap_append
  have hlen : ∀ {α : Type} [DecidableEq α] (l : List α), (pairEnds l).length = 2 * l.length :=
    fun l => by
      rw [← List.length_map (as := pairEnds l) Prod.snd, map_snd_pairEnds, length_pairSigns]
  have hbot : ∀ {T : Type} (F : Fin (g + (m + n)) → T), (List.finRange (g + (n + m))).map
      (fun a => F (swapBottom g m n a)) = (List.finRange g).map (fun i => F (Fin.castAdd _ i)) ++
        ((List.finRange n).map (fun b => F (Fin.natAdd g (Fin.natAdd m b))) ++
          (List.finRange m).map (fun a => F (Fin.natAdd g (Fin.castAdd n a)))) := fun F => by
    rw [hf, hf]
    simp [swapBottom]
  rw [← pairEnds_map, platArcs, platArcs, List.map_append, List.map_map, List.map_map]
  simp only [Function.comp_def, Sum.map_inr, Sum.map_inl, id_eq]
  rw [hbot fun a => (Sum.inr a : ArcIndex g (g + (m + n))), hf, hf]
  simp only [happ, List.append_assoc]
  rw [show 2 * g = (pairEnds ((List.finRange g).map fun i =>
      (Sum.inr (Fin.castAdd (m + n) i) : ArcIndex g (g + (m + n))))).length by simp [hlen],
    permuteBy_shiftBy]
  refine congrArg (_ ++ ·) ?_
  have h := permuteBy_blockWord true
    (pairEnds ((List.finRange n).map fun b =>
      (Sum.inr (Fin.natAdd g (Fin.natAdd m b)) : ArcIndex g (g + (m + n)))))
    (pairEnds ((List.finRange m).map fun a =>
      (Sum.inr (Fin.natAdd g (Fin.castAdd n a)) : ArcIndex g (g + (m + n)))))
    (pairEnds ((List.finRange g).map fun i => (Sum.inl i : ArcIndex g (g + (m + n)))))
  simpa [pairsBlock, hlen] using h

/-- **A frame with its rows exchanged has a plat class.** -/
theorem exists_isPlatClass_swap {col : Fin (n + m) → LeafSite g (n + m)}
    (hcol : IsFramePlaces col)
    {ts : Fin (g + (m + n)) → ℤ} (hts : ∀ a, ts (swapBottom g m n a) = frameTwists col a) :
    ∃ R : LagrangianClass g (g + (m + n)),
      IsPlatClass ts (swappedCrossings m n col) R.1 := by
  let B := shiftBy (2 * g) (pairsBlock m n)
  let e : ArcIndex g (g + (n + m)) ≃ ArcIndex g (g + (m + n)) :=
    Equiv.sumCongr (Equiv.refl (Fin g)) (swapBottom g m n)
  let E' := pairEnds (platArcs g (g + (n + m)))
  have hps : ∀ pq ∈ framePairs col, pq.1 < pq.2 ∧ pq.2 < E'.length := fun pq hpq => by
    rw [← List.length_map (as := E') Prod.snd, map_snd_pairEnds, length_pairSigns]
    have := lt_of_mem_framePairs hpq
    simp [platArcs]
    omega
  have hB : permuteBy B (E'.map (Prod.map e id)) = pairEnds (platArcs g (g + (m + n))) :=
    permuteBy_pairEnds_swap g m n
  have hU : permuteBy (undoCrossings B) (pairEnds (platArcs g (g + (m + n)))) =
      E'.map (Prod.map e id) := by
    rw [← hB, permuteBy_undoCrossings]
  have hkeep : permuteBy (frameCrossings col) E' = E' := by
    cases hE : E' with
    | nil =>
      rw [frameCrossings_eq, show framePairs col = [] from List.eq_nil_iff_forall_not_mem.2
        fun pq hpq => by have := hps pq hpq; simp [hE] at this]
      rfl
    | cons d E =>
      rw [← hE, frameCrossings_eq]
      exact (clasps_keep (G := fun _ _ => 0) (fun _ _ => rfl) E' d _ hps).1
  refine Exists.imp (fun _ h => h.1) (exists_isPlatClass_hasLinking ts (swappedCrossings m n col)
    (fun c hc => by have := lt_of_mem_swappedCrossings hc; omega) ?_
    (L := (frameLinking col).submatrix e.symm e.symm)
    ((isSymm_frameLinking hcol).submatrix _)
    (fun i j => by simp [e, frameLinking, frameArc, siteMatrix]) fun u v => ?_)
  · rw [swappedCrossings, permuteBy_append, permuteBy_append, hU, ← map_permuteBy, hkeep]
    exact hB
  · obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨x, rfl⟩ := (frameArc g (n + m)).surjective u
    obtain ⟨y, rfl⟩ := (frameArc g (n + m)).surjective v
    set u := frameArc g (n + m) x
    set v := frameArc g (n + m) y
    have hlab : ∀ a b, labelPair (e u) (e v) (e a) (e b) = labelPair u v a b := fun a b => by
      simp [labelPair, e.injective.eq_iff]
    have hG : ∀ a b, dirWeight (labelPair (e u) (e v)) a b =
        dirWeight (labelPair (e u) (e v)) b a :=
      DeltaTangle.dirWeight_symm (labelPair_symm _ _)
    have hundo : signSum (dirWeight (labelPair (e u) (e v))) (undoCrossings B)
        (pairEnds (platArcs g (g + (m + n)))) =
          -signSum (dirWeight (labelPair (e u) (e v))) B (E'.map (Prod.map e id)) := by
      rw [← hB, signSum_undoCrossings hG]
    have hmap :
        (fun a b => dirWeight (labelPair (e u) (e v)) (Prod.map e id a) (Prod.map e id b)) =
        dirWeight (labelPair u v) := by
      funext a b
      simp [dirWeight, hlab]
    have hsum : ∑ a, ts a * labelPair (e u) (e v) (.inr a) (.inr a) =
        ∑ a, frameTwists col a * labelPair u v (.inr a) (.inr a) := by
      rw [← (swapBottom g m n).sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hts,
        show (Sum.inr (swapBottom g m n a) : ArcIndex g (g + (m + n))) = e (.inr a) from rfl,
        hlab]
    rw [swappedCrossings, signSum_append, signSum_append, permuteBy_append, hU, ← map_permuteBy,
      hkeep, hundo, signSum_map _ _ (frameCrossings col), hmap, frameCrossings_eq,
      (clasps_keep (DeltaTangle.dirWeight_symm (labelPair_symm u v)) E' (u, true) _ hps).2]
    have h := frame_weights hcol (u, true) x y
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, e.injective.eq_iff]
    rw [hsum]
    have hL : frameLinking col u v = siteMatrix col x y := by simp [frameLinking, u, v]
    rw [hL, show (if u = v then (1 : ℤ) else 2) = if x = y then 1 else 2 from
      if_congr (frameArc g (n + m)).injective.eq_iff rfl rfl, ← h]
    simp only [u, v, B, E']
    ring

end FiniteTypeFoundations.CylinderLie

end
