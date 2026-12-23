/-
Strands round a crossing or across a loop are pulled away.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.MoveChain

/-!
# Strands that can be pulled away

A strand that passes round a crossing, above it or below it, can be pulled away from it, whatever
the rest of the diagram is. So can strands that cross a loop of another strand.

## Main results

* `RefinedNotions.PassMove.IsOfWord.isVirtuallyEquivalent_of_circles`: strands round a crossing.
* `RefinedNotions.PassMove.IsOfWord.isVirtuallyEquivalent_of_strip`: strands across a loop.
-/

open Canon Function

namespace RefinedNotions.PassMove

section Rows

variable {α β : Type*}

/-- A row read forwards or backwards. -/
def along (o : Bool) (l : List α) : List α := if o then l else l.reverse

theorem filter_along (o : Bool) (l : List α) (p : α → Bool) :
    (along o l).filter p = along o (l.filter p) := by
  cases o <;> simp [along]

theorem map_along (o : Bool) (l : List α) (f : α → β) : (along o l).map f = along o (l.map f) := by
  cases o <;> simp [along]

theorem along_infix {o : Bool} {l m : List α} (h : l <:+: m) : along o l <:+: along o m := by
  cases o
  · exact List.reverse_infix.2 h
  · exact h

end Rows

/-- The rows of a strand that passes round a crossing. -/
def aroundRows (t b r p q : Bool) : List (List (Fin 5 × Bool)) :=
  [along r [(0, t), (1, t), (2, t), (3, t)], along p [(0, !t), (4, b), (2, !t)],
   along q [(1, !t), (4, !b), (3, !t)]]

/-- The signs of the crossings round a crossing. -/
def aroundSign (t z b r p q : Bool) : Fin 5 → Bool :=
  ![(r != !p) == z, (r != !q) == z, (r != p) == z, (r != q) == z, (p == q) == (z == (t == b))]

/-- The moves that pull a strand over or under a crossing. -/
def aroundMoves (t b : Bool) : List (Move (Fin 5)) :=
  [if t then (if b then .slide 2 1 4 else .slide 1 2 4) else if b then .slide 4 2 1 else
    .slide 4 1 2, .cancel 0 2, .cancel 1 3]

theorem aroundMoves_run (t z b r p q : Bool) :
    Move.run (aroundSign t z b r p q) (aroundMoves t b) (aroundRows t b r p q) = true := by
  revert t z b r p q
  decide

theorem mem_dropped_aroundMoves (t b : Bool) (i : Fin 5) :
    i ∈ (aroundMoves t b).flatMap Move.dropped ↔ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert t b i
  decide

variable {ι σ : Type*} [DecidableEq ι] {G H : GaussDiagram} {l : List (ι × Bool)}
  {s : ι → Bool} {e : Fin G.numArrows → ι} {e' : Fin H.numArrows → ι}

/-- Strands that pass round a crossing, all of them over it or all of them under it, are pulled
away. -/
theorem IsOfWord.isVirtuallyEquivalent_of_circles {ys : List σ} {u : σ → Fin 4 → ι} {r : σ → Bool}
    {c : ι} {t z b p q : Bool} {k : ι → Bool} (hG : IsOfWord G l s e)
    (hH : IsOfWord H (l.filter fun v => k v.1) s e')
    (hk : ∀ v ∈ l, k v.1 = false ↔ ∃ y ∈ ys, ∃ i, v.1 = u y i) (hys : ys.Nodup)
    (hu : ∀ y i y' i', u y i = u y' i' → y = y' ∧ i = i') (hc : ∀ y ∈ ys, ∀ i, u y i ≠ c)
    (hR : ∀ y ∈ ys, along (r y) [(u y 0, t), (u y 1, t), (u y 2, t), (u y 3, t)] <:+: l)
    (hP : along p ((ys.map fun y => (u y 0, !t)).reverse ++ (c, b) :: ys.map fun y => (u y 2, !t))
      <:+: l)
    (hQ : along q ((ys.map fun y => (u y 1, !t)).reverse ++ (c, !b) :: ys.map fun y => (u y 3, !t))
      <:+: l)
    (hs : ∀ y ∈ ys,
      ![s (u y 0), s (u y 1), s (u y 2), s (u y 3), s c] = aroundSign t z b (r y) p q) :
    G.IsVirtuallyEquivalent H := by
  induction ys generalizing G l with
  | nil =>
    refine .rel _ _ (.inl (hG.isIso (e' := e') ?_))
    rwa [List.filter_eq_self.2 fun v hv => by simpa using (hk v hv).not.2 (by simp)] at hH
  | cons y ys ih =>
    obtain ⟨K, e'', hK⟩ := hG.exists_filter fun k => k ∉ List.ofFn (u y)
    have hcy := hc y List.mem_cons_self
    have hf : Injective (![u y 0, u y 1, u y 2, u y 3, c] : Fin 5 → ι) := by
      intro i j h
      have h₀ : ∀ i j : Fin 4, u y i = u y j → i = j := fun i j h => (hu _ _ _ _ h).2
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd h (hcy _)
        | exact absurd h.symm (hcy _)
        | exact absurd (h₀ _ _ h) (by decide)
    have hy : ∀ y' ∈ ys, ∀ i, u y' i ∉ List.ofFn (u y) := fun y' hy' i h => by
      obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 h
      exact (List.nodup_cons.1 hys).1 ((hu _ _ _ _ hj).1 ▸ hy')
    have hcy : c ∉ List.ofFn (u y) := fun h => by
      obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 h
      exact hcy _ hj
    have hrow : ∀ (i j : Fin 4) (a b : Bool),
        (((y :: ys).map fun y => (u y i, a)).reverse ++ (c, b) :: (y :: ys).map fun y =>
          (u y j, a)).filter (fun v => v.1 ∉ List.ofFn (u y)) =
        (ys.map fun y => (u y i, a)).reverse ++ (c, b) :: ys.map fun y => (u y j, a) := by
      intro i j a b
      have hmap : ∀ i, (ys.map fun y => (u y i, a)).filter (fun v => v.1 ∉ List.ofFn (u y)) =
          ys.map fun y => (u y i, a) := fun i => List.filter_eq_self.2 fun v hv => by
        obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hv
        exact decide_eq_true (hy y' hy' i)
      have hmem : ∀ (i : Fin 4) (a : Bool), decide ((u y i, a).1 ∉ List.ofFn (u y)) ≠ true :=
        fun i a h => of_decide_eq_true h ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
      rw [List.filter_append, List.filter_reverse, List.map_cons, List.map_cons,
        List.filter_cons_of_pos (a := (c, b)) (by exact decide_eq_true hcy),
        List.filter_cons_of_neg (a := (u y i, a)) (hmem i a),
        List.filter_cons_of_neg (a := (u y j, a)) (hmem j a), hmap, hmap]
    refine .trans _ K _ (hG.isVirtuallyEquivalent_of_run (e' := e'') hf
      (ms := aroundMoves t b) (R := aroundRows t b (r y) p q) ?_ ?_ ?_)
      (ih hK ?_ ?_ hys.of_cons (fun y' hy' => hc y' (List.mem_cons_of_mem y hy')) ?_ ?_ ?_ ?_)
    · rw [← aroundMoves_run t z b (r y) p q, ← hs y List.mem_cons_self]
      congr 1
      funext i
      fin_cases i <;> rfl
    · intro row hrow
      simp only [aroundRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl | rfl
      · rw [map_along]
        exact hR y List.mem_cons_self
      · rw [map_along]
        refine .trans (along_infix ⟨(ys.map fun y => (u y 0, !t)).reverse,
          ys.map fun y => (u y 2, !t), ?_⟩) hP
        simp only [List.map_cons, List.reverse_cons, List.append_assoc]
        rfl
      · rw [map_along]
        refine .trans (along_infix ⟨(ys.map fun y => (u y 1, !t)).reverse,
          ys.map fun y => (u y 3, !t), ?_⟩) hQ
        simp only [List.map_cons, List.reverse_cons, List.append_assoc]
        rfl
    · convert hK using 3 with v
      rw [decide_eq_decide, not_iff_not, List.mem_map, List.mem_ofFn']
      constructor
      · rintro ⟨i, hi, h⟩
        rw [← h]
        rcases (mem_dropped_aroundMoves t b i).1 hi with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
      · rintro ⟨i, hi⟩
        rw [← hi]
        have h₀ : ∀ i : Fin 4, i.castSucc = 0 ∨ i.castSucc = 1 ∨ i.castSucc = 2 ∨
            i.castSucc = 3 := by decide
        exact ⟨i.castSucc, (mem_dropped_aroundMoves t b _).2 (h₀ i), by fin_cases i <;> rfl⟩
    · rwa [List.filter_filter, List.filter_congr fun v hv => ?_]
      rw [Bool.and_eq_left_iff_imp, decide_eq_true_eq]
      refine fun h h' => Bool.false_ne_true (((hk v hv).2 ?_).symm.trans h)
      obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 h'
      exact ⟨y, List.mem_cons_self, i, hi.symm⟩
    · intro v hv
      obtain ⟨hv, hv'⟩ := List.mem_filter.1 hv
      rw [hk v hv]
      refine ⟨fun ⟨y', hy', i, hi⟩ => ?_, fun ⟨y', hy', h⟩ => ⟨y', List.mem_cons_of_mem y hy', h⟩⟩
      rcases List.mem_cons.1 hy' with rfl | hy'
      · exact absurd ((List.mem_ofFn' _ _).2 ⟨i, hi.symm⟩) (of_decide_eq_true hv')
      · exact ⟨y', hy', i, hi⟩
    · intro y' hy'
      have := (hR y' (List.mem_cons_of_mem y hy')).filter fun v => v.1 ∉ List.ofFn (u y)
      rw [filter_along, List.filter_eq_self.2] at this
      · exact this
      · have := hy y' hy'
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨decide_eq_true (this 0), decide_eq_true (this 1), decide_eq_true (this 2),
          decide_eq_true (this 3)⟩
    · have := hP.filter fun v => v.1 ∉ List.ofFn (u y)
      rwa [filter_along, hrow] at this
    · have := hQ.filter fun v => v.1 ∉ List.ofFn (u y)
      rwa [filter_along, hrow] at this
    · exact fun y' hy' => hs y' (List.mem_cons_of_mem y hy')

/-- Strands that cross a strip of two neighbouring strands, all of them over it or all of them under
it, are pulled away from the end of the strip, where the two strands are joined. -/
theorem IsOfWord.isVirtuallyEquivalent_of_strip {ys : List σ} {u u' : σ → ι} {r : σ → Bool}
    {t p : Bool} {k : ι → Bool} (hG : IsOfWord G l s e)
    (hH : IsOfWord H (l.filter fun v => k v.1) s e')
    (hk : ∀ v ∈ l, k v.1 = false ↔ ∃ y ∈ ys, v.1 = u y ∨ v.1 = u' y) (hys : ys.Nodup)
    (hu : Injective u) (hu' : Injective u') (hne : ∀ y y', u y ≠ u' y')
    (hR : ∀ y ∈ ys, along (r y) [(u y, !t), (u' y, !t)] <:+: l)
    (hP : along p ((ys.map fun y => (u y, t)) ++ (ys.map fun y => (u' y, t)).reverse) <:+: l)
    (hs : ∀ y ∈ ys, s (u y) ≠ s (u' y)) : G.IsVirtuallyEquivalent H := by
  induction ys using List.reverseRecOn generalizing G l with
  | nil =>
    refine .rel _ _ (.inl (hG.isIso (e' := e') ?_))
    rwa [List.filter_eq_self.2 fun v hv => by simpa using (hk v hv).not.2 (by simp)] at hH
  | append_singleton ys y ih =>
    obtain ⟨K, e'', hK⟩ := hG.exists_filter fun k => k ∉ [u y, u' y]
    have hy : ∀ y' ∈ ys, u y' ∉ [u y, u' y] ∧ u' y' ∉ [u y, u' y] := fun y' hy' => by
      have : y' ≠ y := fun h => (List.nodup_append.1 hys).2.2 y' hy' y (by simp) h
      simp [hu.eq_iff, hu'.eq_iff, this, hne, (hne _ _).symm]
    have hread : ∀ {o : Bool} {v w : ι × Bool}, along o [v, w] <:+: l → [v, w] <:+: l ∨
        [w, v] <:+: l := fun {o v w} h => by
      cases o
      exacts [.inr h, .inl h]
    refine .trans _ K _ (.rel _ _ (.inr (.inr (.inl (hG.isSecondMove (i := u y) (j := u' y)
      (p := fun k => k ∉ [u y, u' y]) hK ?_ (hs y (by simp)) ?_)))))
      (ih hK ?_ ?_ (List.nodup_append.1 hys).1 ?_ ?_ ?_)
    · simp [or_iff_not_imp_left]
    · have h₁ := hread (hR y (by simp))
      have h₂ := hread (.trans (along_infix (o := p) (l := [(u y, t), (u' y, t)])
        ⟨ys.map fun y => (u y, t), (ys.map fun y => (u' y, t)).reverse, by simp⟩) hP)
      intro b
      rcases eq_or_ne b t with rfl | hb
      · exact h₂
      · rwa [Bool.eq_not_of_ne hb]
    · rwa [List.filter_filter, List.filter_congr fun v hv => ?_]
      rw [Bool.and_eq_left_iff_imp, decide_eq_true_eq]
      refine fun h h' => Bool.false_ne_true (((hk v hv).2 ?_).symm.trans h)
      exact ⟨y, by simp, by simpa using h'⟩
    · intro v hv
      obtain ⟨hv, hv'⟩ := List.mem_filter.1 hv
      rw [hk v hv]
      refine ⟨fun ⟨y', hy', h⟩ => ?_, fun ⟨y', hy', h⟩ => ⟨y', List.mem_append_left _ hy', h⟩⟩
      rcases List.mem_append.1 hy' with hy' | hy'
      · exact ⟨y', hy', h⟩
      · rw [List.mem_singleton.1 hy'] at h
        exact absurd (by simpa using h) (of_decide_eq_true hv')
    · intro y' hy'
      have := (hR y' (List.mem_append_left _ hy')).filter fun v => v.1 ∉ [u y, u' y]
      rwa [filter_along, List.filter_eq_self.2] at this
      simpa using hy y' hy'
    · have := hP.filter fun v => v.1 ∉ [u y, u' y]
      have h₁ : (ys.map fun y => (u y, t)).filter (fun v => v.1 ∉ [u y, u' y]) =
          ys.map fun y => (u y, t) := List.filter_eq_self.2 fun v hv => by
        obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hv
        exact decide_eq_true (hy y' hy').1
      have h₂ : (ys.map fun y => (u' y, t)).filter (fun v => v.1 ∉ [u y, u' y]) =
          ys.map fun y => (u' y, t) := List.filter_eq_self.2 fun v hv => by
        obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hv
        exact decide_eq_true (hy y' hy').2
      rw [filter_along, List.filter_append, List.filter_reverse, List.map_append, List.map_append,
        List.filter_append, List.filter_append, h₁, h₂] at this
      simpa using this
    · exact fun y' hy' => hs y' (List.mem_append_left _ hy')

end RefinedNotions.PassMove
