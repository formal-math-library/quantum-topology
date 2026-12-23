/-
Gluing two families of circles, one inside the other, in either order.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleCommute

/-!
# Families of circles

Let circles `ts` and `us` of a list be such that the corners of each family avoid its own annuli
and those of `us` avoid the annuli of `ts` as well; the corners of `ts` may lie on annuli of `us`.
Then gluing `ts` before `us` and `us` before `ts` gives the same lists, with multiplicity.

* `ChainFactorization.glueCircles`: the lists got by gluing circles one after another.
* `ChainFactorization.IsStack`: the hypotheses, which gluing any one circle keeps.
* `ChainFactorization.IsStack.glueCircles_comm`: the two orders agree.
-/

universe u

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type} [DecidableEq W] [DecidableEq CI]

/-- All lists got by gluing the circles `ts` one after another. -/
def glueCircles (ts : List (W × CI)) (G : List (CellItem L W CI OI OO)) :
    List (List (CellItem L W CI OI OO)) :=
  ts.foldl (fun Gs t => Gs.flatMap (glueCircle t)) [G]

/-- Gluing from several lists is gluing from each. -/
theorem foldl_glueCircle (ts : List (W × CI)) (Gs : List (List (CellItem L W CI OI OO))) :
    ts.foldl (fun Gs t => Gs.flatMap (glueCircle t)) Gs = Gs.flatMap (glueCircles ts) := by
  induction ts generalizing Gs with
  | nil => exact (List.flatMap_singleton' Gs).symm
  | cons t ts ih =>
    rw [List.foldl_cons, ih, List.flatMap_assoc]
    refine congrArg (fun f => Gs.flatMap f) (funext fun G => ?_)
    rw [glueCircles, List.foldl_cons, List.flatMap_singleton, ih]

/-- Gluing a first circle and then the others. -/
theorem glueCircles_cons (t : W × CI) (ts : List (W × CI)) (G : List (CellItem L W CI OI OO)) :
    glueCircles (t :: ts) G = (glueCircle t G).flatMap (glueCircles ts) := by
  rw [glueCircles, List.foldl_cons, List.flatMap_singleton, foldl_glueCircle]

/-- Gluing two families one after another. -/
theorem glueCircles_append (ts us : List (W × CI)) (G : List (CellItem L W CI OI OO)) :
    glueCircles (ts ++ us) G = (glueCircles ts G).flatMap (glueCircles us) := by
  rw [glueCircles, List.foldl_append, foldl_glueCircle]
  rfl

/-- The lists got by gluing a circle. -/
theorem exists_of_mem_glueCircle {t : W × CI} {G G' : List (CellItem L W CI OI OO)}
    (hG : G' ∈ glueCircle t G) :
    ∃ first rest P, wordAt G t.1 = first :: rest ∧
      P ∈ fillings (hasRoom G) (cornersOf G (slotAt G t.2)) rest ∧
      G' = G.map (glueItem t.1 (slotAt G t.2) first P) := by
  unfold glueCircle at hG
  cases hw : wordAt G t.1 with
  | nil => simp [hw] at hG
  | cons first rest =>
    rw [hw] at hG
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hG
    exact ⟨first, rest, P, rfl, hP, rfl⟩

namespace HasCircle

variable {t : W × CI} {G : List (CellItem L W CI OI OO)} (h : HasCircle t G)
  {first : ℕ × Option L} {rest : List (ℕ × Option L)}
  (hw : wordAt G t.1 = first :: rest) (hoff : CornersOff t t G)
  {P : List (ℕ × List (ℕ × Option L))}
  (hP : P ∈ fillings (hasRoom G) (cornersOf G (slotAt G t.2)) rest)
include h hw hoff hP

/-- The slots of a widened word are its own or slots of the glued annulus. -/
theorem mem_widened_word {w : List (ℕ × Option L)} {x : ℕ}
    (hx : x ∈ (w.flatMap (expandSlot (slotAt G t.2) first P)).map Prod.fst) :
    x ∈ w.map Prod.fst ∨ x ∈ (wordAt G t.1).map Prod.fst := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨z, hz, haz⟩ := List.mem_flatMap.1 ha
  rw [hw]
  rcases List.mem_cons.1 haz with rfl | haz
  · rw [(h.insertion hw hoff hP).cornerRelabel_fst, renameMark]
    split
    · exact Or.inr (by simp)
    · exact Or.inl (List.mem_map_of_mem hz)
  · refine Or.inr (List.mem_map_of_mem (List.mem_cons_of_mem _ ?_))
    rw [← (mem_fillings.1 hP).2.1]
    exact mem_flatMap_of_mem_blockAt haz

omit h hw hoff in
/-- A word off the corners of the glued circle stays. -/
theorem word_eq_of_off {u : W × CI} (hu : CornersOff t u G) :
    (wordAt G u.1).flatMap (expandSlot (slotAt G t.2) first P) = wordAt G u.1 := by
  conv_rhs => rw [← List.flatMap_singleton' (wordAt G u.1)]
  simp only [List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun z hz => ?_)
  refine IsCircleInsertion.expandSlot_of_notMem ?_
  rw [(mem_fillings.1 hP).1]
  exact fun hm => hu _ hm (List.mem_map_of_mem hz)

end HasCircle

/-- Circles `ts` whose corners may lie on the annuli of `us`, and on no other annulus of either
family; the corners of `us` lie on none. -/
structure IsStack (ts us : List (W × CI)) (G : List (CellItem L W CI OI OO)) : Prop where
  circle : ∀ t ∈ ts ++ us, HasCircle t G
  distinct : (ts ++ us).Pairwise fun t u => t.1 ≠ u.1 ∧ t.2 ≠ u.2
  off_inner : ∀ t ∈ ts, ∀ u ∈ ts, CornersOff t u G
  off_outer : ∀ u ∈ us, ∀ t ∈ ts ++ us, CornersOff u t G

namespace IsStack

variable {ts us : List (W × CI)} {G G' : List (CellItem L W CI OI OO)}

/-- Gluing a circle of the first family keeps the stack. -/
theorem glue_inner {t : W × CI} (h : IsStack (t :: ts) us G) (hG : G' ∈ glueCircle t G) :
    IsStack ts us G' := by
  obtain ⟨first, rest, P, hw, hP, rfl⟩ := exists_of_mem_glueCircle hG
  have ht : HasCircle t G := h.circle t (by simp)
  have htt : CornersOff t t G := h.off_inner t (by simp) t (by simp)
  have hd := h.distinct
  rw [List.cons_append, List.pairwise_cons] at hd
  have hg : ∀ u ∈ ts ++ us, _ := fun u hu =>
    ht.hasCircle_glued hw htt hP (h.circle u (List.mem_cons_of_mem _ hu)) (hd.1 u hu).1.symm
  have hcor : ∀ u ∈ ts ++ us, cornersOf (G.map (glueItem t.1 (slotAt G t.2) first P))
      (slotAt G u.2) = cornersOf G (slotAt G u.2) := fun u hu =>
    ht.cornersOf_glued hw htt hP (h.circle u (List.mem_cons_of_mem _ hu)) (hd.1 u hu).1.symm
      (hd.1 u hu).2.symm (by
        rcases List.mem_append.1 hu with hu | hu
        · exact h.off_inner u (List.mem_cons_of_mem _ hu) t (by simp)
        · exact h.off_outer u hu t (by simp))
  refine ⟨fun u hu => (hg u hu).1, hd.2, fun u hu v hv x hx hm => ?_,
    fun u hu v hv x hx hm => ?_⟩
  · rw [(hg u (List.mem_append_left _ hu)).2.2, hcor u (List.mem_append_left _ hu)] at hx
    rw [(hg v (List.mem_append_left _ hv)).2.1,
      HasCircle.word_eq_of_off hP (h.off_inner t (by simp) v (List.mem_cons_of_mem _ hv))] at hm
    exact h.off_inner u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) x hx hm
  · rw [(hg u (List.mem_append_right _ hu)).2.2, hcor u (List.mem_append_right _ hu)] at hx
    rw [(hg v hv).2.1] at hm
    rcases ht.mem_widened_word hw htt hP hm with hm | hm
    · exact h.off_outer u hu v (List.mem_cons_of_mem _ hv) x hx hm
    · exact h.off_outer u hu t (by simp) x hx hm

/-- A circle of the first family and one of the second form a pair. -/
theorem circlePair {t u : W × CI} (h : IsStack ts us G) (ht : t ∈ ts) (hu : u ∈ us) :
    CirclePair t u G := by
  obtain ⟨h1, -, h3⟩ := List.pairwise_append.1 h.distinct
  exact ⟨h.circle t (List.mem_append_left _ ht), h.circle u (List.mem_append_right _ hu),
    (h3 t ht u hu).1, (h3 t ht u hu).2, h.off_inner t ht t ht,
    h.off_outer u hu u (List.mem_append_right _ hu), h.off_outer u hu t (List.mem_append_left _ ht)⟩

/-- Gluing a circle of the second family keeps the stack. -/
theorem glue_outer {u : W × CI} (h : IsStack ts (u :: us) G) (hG : G' ∈ glueCircle u G) :
    IsStack ts us G' := by
  obtain ⟨first, rest, P, hw, hP, rfl⟩ := exists_of_mem_glueCircle hG
  have hmem : ∀ v ∈ ts ++ us, v ∈ ts ++ u :: us := fun v hv => by
    simp only [List.mem_append, List.mem_cons] at hv ⊢
    tauto
  have huu : u ∈ ts ++ u :: us := by simp
  have hu : HasCircle u G := h.circle u huu
  have hoff : CornersOff u u G := h.off_outer u (by simp) u huu
  obtain ⟨hd1, hd2, hd3⟩ := List.pairwise_append.1 h.distinct
  rw [List.pairwise_cons] at hd2
  have hne : ∀ v ∈ ts ++ us, v.1 ≠ u.1 ∧ v.2 ≠ u.2 := fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · exact hd3 v hv u (by simp)
    · exact ⟨(hd2.1 v hv).1.symm, (hd2.1 v hv).2.symm⟩
  have hg : ∀ v ∈ ts ++ us, _ := fun v hv =>
    hu.hasCircle_glued hw hoff hP (h.circle v (hmem v hv)) (hne v hv).1
  have hword : ∀ v ∈ ts ++ us, wordAt (G.map (glueItem u.1 (slotAt G u.2) first P)) v.1 =
      wordAt G v.1 := fun v hv =>
    (hg v hv).2.1.trans (HasCircle.word_eq_of_off hP (h.off_outer u (by simp) v (hmem v hv)))
  refine ⟨fun v hv => (hg v hv).1,
    List.pairwise_append.2 ⟨hd1, hd2.2, fun a ha b hb => hd3 a ha b (List.mem_cons_of_mem _ hb)⟩,
    fun t ht v hv x hx hm => ?_, fun w hw' v hv x hx hm => ?_⟩
  · rw [hword v (List.mem_append_left _ hv)] at hm
    have hp := h.circlePair ht (List.mem_cons_self (a := u))
    set Q := P.map fun b => (b.1, b.2.map Prod.fst) with hQ
    have hPQ : P = pairBlocks G Q := by
      rw [hQ, pairBlocks, List.map_map]
      conv_lhs => rw [← List.map_id P]
      refine List.map_congr_left fun b hb => Prod.ext rfl ?_
      refine (map_slotPair_word hu.wellFormed.nodup_slots hu.annulus_mem fun z hz => ?_).symm
      rw [CellItem.word, hw]
      exact List.mem_cons_of_mem _ ((mem_fillings.1 hP).2.1 ▸ List.mem_flatMap.2 ⟨b, hb, hz⟩)
    have hQf : Q ∈ fillings (hasRoom G) (cornersOf G (slotAt G u.2)) (rest.map Prod.fst) := by
      obtain ⟨hk, hf, hr⟩ := mem_fillings.1 hP
      refine mem_fillings.2 ⟨?_, ?_, ?_⟩
      · rw [hQ, List.map_map]
        exact hk
      · rw [hQ, List.flatMap_map, ← hf, List.map_flatMap]
      · intro b hb hbr
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        simp [hr a ha hbr]
    obtain ⟨hk, hf, -⟩ := hp.spreading_data hw hQf
    rw [(hg t (List.mem_append_left _ ht)).2.2, hPQ, hp.cornersOf_recut hw hQf] at hx
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx
    rcases Recut.mem_segment hp.isValid hk hf hxy with rfl | ⟨-, hxm⟩
    · exact h.off_inner t ht v hv x hy hm
    · exact h.off_outer u (by simp) v (List.mem_append_left _ hv) x
        (List.mem_of_mem_tail hxm) hm
  · have hcor := hu.cornersOf_glued hw hoff hP (h.circle w (hmem w (List.mem_append_right _ hw')))
      (hne w (List.mem_append_right _ hw')).1 (hne w (List.mem_append_right _ hw')).2
      (h.off_outer w (List.mem_cons_of_mem _ hw') u huu)
    rw [(hg w (List.mem_append_right _ hw')).2.2, hcor] at hx
    rw [hword v hv] at hm
    exact h.off_outer w (List.mem_cons_of_mem _ hw') v (hmem v hv) x hx hm

/-- A circle of the first family passes those of the second. -/
theorem glueCircles_move {t : W × CI} (h : IsStack (t :: ts) us G) :
    (glueCircles (t :: us) G).Perm (glueCircles (us ++ [t]) G) := by
  induction us generalizing G with
  | nil => rfl
  | cons u us ih =>
    have e1 : glueCircles (t :: u :: us) G =
        ((glueCircle t G).flatMap (glueCircle u)).flatMap (glueCircles us) := by
      rw [glueCircles_cons, List.flatMap_assoc]
      exact congrArg (fun f => (glueCircle t G).flatMap f) (funext fun H => glueCircles_cons u us H)
    have e2 : ((glueCircle u G).flatMap (glueCircle t)).flatMap (glueCircles us) =
        (glueCircle u G).flatMap (glueCircles (t :: us)) := by
      rw [List.flatMap_assoc]
      exact congrArg (fun f => (glueCircle u G).flatMap f)
        (funext fun H => (glueCircles_cons t us H).symm)
    rw [e1, List.cons_append, glueCircles_cons u (us ++ [t])]
    refine (((h.circlePair List.mem_cons_self List.mem_cons_self).glueCircle_comm).symm
      |>.flatMap_right _).trans ?_
    rw [e2]
    exact List.Perm.flatMap_left _ fun H hH => ih (h.glue_outer hH)

/-- **The two families can be glued in either order.** -/
theorem glueCircles_comm (h : IsStack ts us G) :
    (glueCircles (ts ++ us) G).Perm (glueCircles (us ++ ts) G) := by
  induction ts generalizing G with
  | nil => simp
  | cons t ts ih =>
    rw [List.cons_append, glueCircles_cons]
    refine (List.Perm.flatMap_left _ fun H hH => ih (h.glue_inner hH)).trans ?_
    rw [← glueCircles_cons t (us ++ ts), ← List.cons_append, glueCircles_append,
      show us ++ t :: ts = (us ++ [t]) ++ ts by simp, glueCircles_append (us ++ [t])]
    exact h.glueCircles_move.flatMap_right _

end IsStack

end ChainFactorization
