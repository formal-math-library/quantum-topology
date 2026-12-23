/-
The points on the walls of a decorated sphere after an edge is cut.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Words
import Canon.Lemmas.Supplements.RTDefect.PieceChange

/-!
# The words of the walls after an edge is cut

If an edge of a decorated sphere is cut at a new vertex, which is no mark, the marks on the walls
stay in their order: a path in a wall along the edge makes a detour through the new vertex.

## Main definitions and results

* `DefectTQFT.RTDefect.IsDetour R R' x y w`: the steps between `x` and `y` lead through `w`.
* `DefectTQFT.RTDefect.isAhead_starEdge`: the next mark on a wall.
* `DefectTQFT.RTDefect.HasWords.starEdge`: the words of the walls.
-/

open DefectTQFT.StratifiedComplex FurtherNotions.RTDefect Supplements

universe u

namespace DefectTQFT.RTDefect

section Paths

/-- A path of steps in `R` without repetitions, with elements of `M` exactly at its two ends. -/
def IsPathBetween (R : ℕ → ℕ → Prop) (M : Set ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ l.IsChain R ∧ ∀ v ∈ l, v ∈ M ↔ l.head? = some v ∨ l.getLast? = some v

/-- The steps `R'` are the steps `R`, where one goes between `x` and `y` through the new place
`w`. -/
structure IsDetour (R R' : ℕ → ℕ → Prop) (x y w : ℕ) : Prop where
  not_left : ∀ u, ¬ R u w
  iff_of_ne : ∀ u v, u ≠ w → v ≠ w → (R' u v ↔ R u v ∧ s(u, v) ≠ s(x, y))
  iff_left : ∀ u, R' u w ↔ ∃ v, s(u, v) = s(x, y) ∧ R u v
  iff_right : ∀ v, R' w v ↔ ∃ u, s(u, v) = s(x, y) ∧ R u v

variable {R R' : ℕ → ℕ → Prop} {M : Set ℕ} {w x y : ℕ} {l : List ℕ}

/-- An inner element of a list has two neighbours. -/
theorem exists_eq_append_of_mem (hw : w ∈ l) (hh : l.head? ≠ some w) (hl : l.getLast? ≠ some w) :
    ∃ A u v B, l = A ++ u :: w :: v :: B := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hw
  rcases A.eq_nil_or_concat' with rfl | ⟨A, u, rfl⟩
  · simp at hh
  rcases B with _ | ⟨v, B⟩
  · simp at hl
  exact ⟨A, u, v, B, by simp⟩

/-- The path `l'` has the ends of `l`, and its first step is that of `l`, or leads to `w` if the one
of `l` goes between `x` and `y`. -/
def IsPathChange (x y w : ℕ) (l l' : List ℕ) : Prop :=
  l'.head? = l.head? ∧ l'.getLast? = l.getLast? ∧
    ∀ c u, u ≠ w → ([c, u] <+: l ↔ [c, if s(c, u) = s(x, y) then w else u] <+: l')

/-- A path with a step between `x` and `y`. -/
theorem IsDetour.isPathBetween_iff (h : IsDetour R R' x y w) (hM : w ∉ M) {A B : List ℕ} {u v : ℕ}
    (huv : s(u, v) = s(x, y)) (hR : R u v) (hw : w ∉ A ++ u :: v :: B) :
    (IsPathBetween R' M (A ++ u :: w :: v :: B) ↔ IsPathBetween R M (A ++ u :: v :: B)) ∧
      ((A ++ u :: v :: B).Nodup →
        IsPathChange x y w (A ++ u :: v :: B) (A ++ u :: w :: v :: B)) := by
  have hh : (A ++ u :: w :: v :: B).head? = (A ++ u :: v :: B).head? := by cases A <;> rfl
  have hl : (A ++ u :: w :: v :: B).getLast? = (A ++ u :: v :: B).getLast? := by
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
    simp [List.getLast?_cons_cons]
  constructor
  · have hn : (A ++ u :: w :: v :: B).Nodup ↔ (A ++ u :: v :: B).Nodup := by
      have e : A ++ u :: w :: v :: B = A ++ [u] ++ w :: v :: B := by simp
      rw [e, List.nodup_middle, List.nodup_cons]
      simpa using fun _ => by simpa using hw
    rw [IsPathBetween, IsPathBetween, hn, hh, hl]
    refine and_congr_right fun hn => and_congr ?_ ?_
    · rw [List.isChain_append_cons_cons, List.isChain_append_cons_cons, List.isChain_cons_cons,
        and_iff_right hR, and_iff_right ((h.iff_left u).2 ⟨v, huv, hR⟩),
        and_iff_right ((h.iff_right v).2 ⟨u, huv, hR⟩)]
      refine and_congr (List.IsChain.iff_of_mem_imp fun s t hs ht => ?_)
        (List.IsChain.iff_of_mem_imp fun s t hs ht => ?_) <;>
      · rw [h.iff_of_ne s t (by grind) (by grind), ← huv, and_iff_left_iff_imp, ne_eq, Sym2.eq_iff]
        intro _
        grind
    · constructor
      · exact fun h z hz => h z (by grind)
      · intro h z hz
        by_cases hzw : z = w
        · refine hzw ▸ iff_of_false hM ?_
          rintro (h | h)
          exacts [hw (List.mem_of_head? h), hw (List.mem_of_getLast? h)]
        · exact h z (by grind)
  · intro hn
    refine ⟨hh, hl, fun c t htw => ?_⟩
    have hd : s(c, t) = s(x, y) ↔ c = u ∧ t = v ∨ c = v ∧ t = u := by rw [← huv, Sym2.eq_iff]
    rcases A with _ | ⟨c', _ | ⟨t', A⟩⟩ <;>
    · simp only [List.nil_append, List.cons_append, List.cons_prefix_cons, List.nil_prefix,
        and_true]
      split_ifs with h1 <;> grind

/-- Every path becomes one with the detour. -/
theorem IsDetour.exists_path (h : IsDetour R R' x y w) (hM : w ∉ M) (hl : IsPathBetween R M l) :
    ∃ l', IsPathBetween R' M l' ∧ IsPathChange x y w l l' := by
  have hw : w ∉ l := fun hw => by
    obtain ⟨A, u, v, B, rfl⟩ := exists_eq_append_of_mem hw
      (fun h => hM ((hl.2.2 w hw).2 (.inl h))) fun h => hM ((hl.2.2 w hw).2 (.inr h))
    exact h.not_left u (List.isChain_append_cons_cons.1 hl.2.1).2.1
  by_cases hxy : ∃ A u v B, s(u, v) = s(x, y) ∧ l = A ++ u :: v :: B
  · obtain ⟨A, u, v, B, huv, rfl⟩ := hxy
    have h' := h.isPathBetween_iff hM huv (List.isChain_append_cons_cons.1 hl.2.1).2.1 hw
    exact ⟨_, h'.1.2 hl, h'.2 hl.1⟩
  · refine ⟨l, ⟨hl.1, List.isChain_iff_forall_rel_of_append_cons_cons.2 ?_, hl.2.2⟩, rfl, rfl,
      fun c u hcu => ?_⟩
    · rintro u v A B rfl
      exact (h.iff_of_ne u v (by grind) (by grind)).2
        ⟨(List.isChain_append_cons_cons.1 hl.2.1).2.1, fun huv => hxy ⟨A, u, v, B, huv, rfl⟩⟩
    · split_ifs with h1
      · exact iff_of_false (fun ⟨B, hB⟩ => hxy ⟨[], c, u, B, h1, hB.symm⟩)
          fun hcw => hw (hcw.subset (by simp))
      · rfl

/-- Every path with the detour comes from one without it. -/
theorem IsDetour.exists_path_of (h : IsDetour R R' x y w) (hM : w ∉ M)
    (hl : IsPathBetween R' M l) : ∃ l', IsPathBetween R M l' ∧ IsPathChange x y w l' l := by
  by_cases hw : w ∈ l
  · obtain ⟨A, u, v, B, rfl⟩ := exists_eq_append_of_mem hw
      (fun h => hM ((hl.2.2 w hw).2 (.inl h))) fun h => hM ((hl.2.2 w hw).2 (.inr h))
    have hc := hl.2.1
    rw [List.isChain_append_cons_cons, List.isChain_cons_cons, h.iff_left, h.iff_right] at hc
    obtain ⟨-, ⟨t, hut, hR⟩, ⟨t', ht', hR'⟩, -⟩ := hc
    have hn := hl.1
    obtain rfl : t = v := by
      have h1 := hut.trans ht'.symm
      rw [Sym2.eq_iff] at h1
      have h2 : u ≠ v := by grind
      grind
    have hw' : w ∉ A ++ u :: t :: B := by
      have e : A ++ u :: w :: t :: B = A ++ [u] ++ w :: t :: B := by simp
      rw [e, List.nodup_middle, List.nodup_cons] at hn
      simpa using hn.1
    have h' := h.isPathBetween_iff hM hut hR hw'
    exact ⟨_, h'.1.1 hl, h'.2 (h'.1.1 hl).1⟩
  · refine ⟨l, ⟨hl.1, hl.2.1.imp_of_mem_imp fun u v hu hv h' => ((h.iff_of_ne u v
      (ne_of_mem_of_not_mem hu hw) (ne_of_mem_of_not_mem hv hw)).1 h').1, hl.2.2⟩, rfl, rfl,
        fun c u hcu => ?_⟩
    split_ifs with h1
    · refine iff_of_false ?_ fun hcw => hw (hcw.subset (by simp))
      rintro ⟨B, rfl⟩
      exact ((h.iff_of_ne c u (by grind) hcu).1 (List.isChain_cons_cons.1 hl.2.1).1).2 h1
    · rfl

/-- Paths with a given first step and the ends `T`. -/
theorem IsDetour.forall_exists_path_iff (h : IsDetour R R' x y w) (hM : w ∉ M) {c : ℕ} (hc : c ≠ w)
    (T : ℕ → Prop) :
    (∀ u, R' c u → ∃ l q, IsPathBetween R' M (l ++ [q]) ∧ [c, u] <+: l ++ [q] ∧ T q) ↔
      ∀ u, R c u → ∃ l q, IsPathBetween R M (l ++ [q]) ∧ [c, u] <+: l ++ [q] ∧ T q := by
  constructor
  · intro H u hu
    have huw : u ≠ w := fun e => h.not_left c (e ▸ hu)
    obtain ⟨l, q, hl, hcu, hq⟩ := H (if s(c, u) = s(x, y) then w else u) (by
      split_ifs with h1
      · exact (h.iff_left c).2 ⟨u, h1, hu⟩
      · exact (h.iff_of_ne c u hc huw).2 ⟨hu, h1⟩)
    obtain ⟨l', hl', -, hlast, hpre⟩ := h.exists_path_of hM hl
    obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 (hlast.symm.trans List.getLast?_concat)
    exact ⟨t, q, hl', (hpre c u huw).2 hcu, hq⟩
  · intro H u hu
    obtain ⟨v, hv, hvw, rfl⟩ : ∃ v, R c v ∧ v ≠ w ∧ (if s(c, v) = s(x, y) then w else v) = u := by
      by_cases huw : u = w
      · obtain ⟨v, hcv, hv⟩ := (h.iff_left c).1 (huw ▸ hu)
        exact ⟨v, hv, fun e => h.not_left c (e ▸ hv), by rw [if_pos hcv, huw]⟩
      · have h1 := (h.iff_of_ne c u hc huw).1 hu
        exact ⟨u, h1.1, huw, if_neg h1.2⟩
    obtain ⟨l, q, hl, hcu, hq⟩ := H v hv
    obtain ⟨l', hl', -, hlast, hpre⟩ := h.exists_path hM hl
    obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 (hlast.trans List.getLast?_concat)
    exact ⟨t, q, hl', (hpre c v hvw).1 hcu, hq⟩

end Paths

variable {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1} {M : Set ℕ} {a b w : ℕ}

/-- One comes from `p` to `q` on a path of edges that point forward, with no mark in between. -/
theorem isAhead_iff {p q : ℕ} : IsAhead S M p q ↔ p ≠ q ∧ ∃ l : List ℕ, l.head? = some p ∧
    l.getLast? = some q ∧ IsPathBetween (fun u v => IsWallEdge S u v ∧ IsInward S v u) M l := by
  have hand {l : List ℕ} : l.IsChain (fun u v => IsWallEdge S u v ∧ IsInward S v u) ↔
      l.IsChain (IsWallEdge S) ∧ l.IsChain fun u v => IsInward S v u := by
    simp only [List.isChain_iff_forall_rel_of_append_cons_cons]
    grind
  constructor
  · rintro ⟨l, ⟨hn, hc, h⟩, hi⟩
    exact ⟨fun hpq => by simp [hpq] at hn, _, rfl, List.getLast?_concat, hn, hand.2 ⟨hc, hi⟩, h⟩
  · rintro ⟨hpq, l, hp, hq, hn, hc, h⟩
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hp
    rcases t.eq_nil_or_concat' with rfl | ⟨t, z, rfl⟩
    · exact absurd (by simpa using hq) hpq
    rw [← List.cons_append, List.getLast?_concat, Option.some_inj] at hq
    subst hq
    exact ⟨t, ⟨hn, (hand.1 hc).1, h⟩, (hand.1 hc).2⟩

section Star

variable (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices)
include hab he hw

/-- The walls after an edge is cut. -/
theorem isDetour_isWallEdge : IsDetour (IsWallEdge S) (IsWallEdge (S.starEdge a b w)) a b w where
  not_left u h := hw (mem_vertices_of_mem h.mem_faces (by simp))
  iff_of_ne u v hu hv := (isWallEdge_starEdge_of_ne hu hv).trans (and_congr_right fun h => by
    have := h.1
    rw [ne_eq, Sym2.eq_iff]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton]
    grind)
  iff_left u := by
    refine (Iff.intro IsWallEdge.symm IsWallEdge.symm).trans
      ((isWallEdge_starEdge_iff hab he hw).trans ?_)
    constructor
    · rintro ⟨rfl | rfl, hc⟩
      exacts [⟨b, rfl, hab, hc⟩, ⟨a, Sym2.eq_swap, IsWallEdge.symm ⟨hab, hc⟩⟩]
    · rintro ⟨v, huv, h⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 huv
      exacts [⟨.inl rfl, h.2⟩, ⟨.inr rfl, h.symm.2⟩]
  iff_right v := by
    refine (isWallEdge_starEdge_iff hab he hw).trans ?_
    constructor
    · rintro ⟨rfl | rfl, hc⟩
      exacts [⟨b, Sym2.eq_swap, IsWallEdge.symm ⟨hab, hc⟩⟩, ⟨a, rfl, hab, hc⟩]
    · rintro ⟨u, huv, h⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 huv
      exacts [⟨.inr rfl, h.2⟩, ⟨.inl rfl, h.symm.2⟩]

/-- The directions of the two halves of an edge. -/
theorem isInward_starEdge_half {u v : ℕ} (huv : s(u, v) = s(a, b))
    (h : IsWallEdge (S.starEdge a b w) w u) :
    (IsInward (S.starEdge a b w) w u ↔ IsInward S v u) ∧
      (IsInward (S.starEdge a b w) u w ↔ IsInward S u v) := by
  have ha : a ≠ w := fun h => hw (h ▸ mem_vertices_of_mem he (by simp))
  have hb : b ≠ w := fun h => hw (h ▸ mem_vertices_of_mem he (by simp))
  obtain ⟨c, hc⟩ := h.2
  simp only [isInward_iff_endSign]
  rw [endSign_starEdge h.1 hc, endSign_starEdge h.1.symm (Finset.pair_comm w u ▸ hc)]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 huv <;> simp [starRenaming, ha, hb, hab]

/-- The walls with their directions after an edge is cut. -/
theorem isDetour_isInward : IsDetour (fun u v => IsWallEdge S u v ∧ IsInward S v u)
    (fun u v => IsWallEdge (S.starEdge a b w) u v ∧ IsInward (S.starEdge a b w) v u) a b w := by
  have h := isDetour_isWallEdge hab he hw
  refine ⟨fun u hu => h.not_left u hu.1, fun u v hu hv => ?_, fun u => ?_, fun v => ?_⟩
  · refine Iff.trans (and_congr_right fun h => ?_)
      ((and_congr_left' (h.iff_of_ne u v hu hv)).trans and_right_comm)
    rw [IsInward, orient_starEdge h.symm.mem_faces (by simp [hu.symm, hv.symm]), IsInward]
  · constructor
    · rintro ⟨hu, hi⟩
      obtain ⟨v, huv, hv⟩ := (h.iff_left u).1 hu
      exact ⟨v, huv, hv, (isInward_starEdge_half hab he hw huv hu.symm).1.1 hi⟩
    · rintro ⟨v, huv, hv, hi⟩
      have hu := (h.iff_left u).2 ⟨v, huv, hv⟩
      exact ⟨hu, (isInward_starEdge_half hab he hw huv hu.symm).1.2 hi⟩
  · constructor
    · rintro ⟨hv, hi⟩
      obtain ⟨u, huv, hu⟩ := (h.iff_right v).1 hv
      exact ⟨u, huv, hu, (isInward_starEdge_half hab he hw (Sym2.eq_swap.trans huv) hv).2.1 hi⟩
    · rintro ⟨u, huv, hu, hi⟩
      have hv := (h.iff_right v).2 ⟨u, huv, hu⟩
      exact ⟨hv, (isInward_starEdge_half hab he hw (Sym2.eq_swap.trans huv) hv).2.2 hi⟩

/-- The next mark on a wall remains if an edge is cut at a vertex without a mark. -/
theorem isAhead_starEdge (hM : M ⊆ S.vertices) (p q : ℕ) :
    IsAhead (S.starEdge a b w) M p q ↔ IsAhead S M p q := by
  have h := isDetour_isInward hab he hw
  rw [isAhead_iff, isAhead_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨l, hp, hq, hl⟩
    obtain ⟨l', hl', h1, h2, -⟩ := h.exists_path_of (fun h => hw (hM h)) hl
    exact ⟨l', h1 ▸ hp, h2 ▸ hq, hl'⟩
  · rintro ⟨l, hp, hq, hl⟩
    obtain ⟨l', hl', h1, h2, -⟩ := h.exists_path (fun h => hw (hM h)) hl
    exact ⟨l', h1.trans hp, h2.trans hq, hl'⟩

end Star

/-- One comes from marks to marks. -/
theorem IsAhead.mem {p q : ℕ} (h : IsAhead S M p q) : p ∈ M ∧ q ∈ M := by
  obtain ⟨l, ⟨-, -, h⟩, -⟩ := h
  exact ⟨(h p (by simp)).2 (.inl rfl), (h q (by simp)).2 (.inr List.getLast?_concat)⟩

/-- The words depend only on the labels of the marks, on their order on the walls and on the walls
at points of lines. -/
theorem HasWords.congr {α : Type*} {f : ℕ → α} {N : Set (List ℕ)} (h : HasWords S M f N)
    (hl : ∀ v ∈ M, S'.label {v} = S.label {v})
    (ha : ∀ p q, IsAhead S' M p q ↔ IsAhead S M p q)
    (hw : ∀ a x u, S'.label {a} = some ⟨1, x⟩ → IsWallEdge S' a u →
      ∃ l q, IsArc S' M (l ++ [q]) ∧ [a, u] <+: l ++ [q] ∧ ∃ w, S'.label {q} = some ⟨2, w⟩) :
    HasWords S' M f N := by
  have hc : IsClosedWord S' M = IsClosedWord S M := by
    unfold IsClosedWord
    simp only [ha]
  have hN (l) (hlN : l ∈ N) (w) (hw : ∀ q ∈ l, S'.label {q} = some ⟨2, w⟩) (q) (hq : q ∈ l) :
      S.label {q} = some ⟨2, w⟩ :=
    (hl q ((h.mem_iff q).1 ⟨l, hlN, hq⟩).1).symm.trans (hw q hq)
  refine ⟨h.nodup, fun q => (h.mem_iff q).trans (and_congr_right fun hq => by rw [hl q hq]),
    h.eq_of_mem, fun l hlN => (h.isChain l hlN).imp fun p q => (ha p q).2, fun l hlN hnc => ?_,
    fun a x u hx hu => ?_, fun l hlN l' hlN' w hw hw' hcl =>
      h.map_eq l hlN l' hlN' w (hN l hlN w hw) (hN l' hlN' w hw') (by rwa [hc] at hcl)⟩
  · obtain ⟨h1, h2⟩ := h.exists_line l hlN (by rwa [hc] at hnc)
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · obtain ⟨a, x, hx, h⟩ := h1 p hp
      exact ⟨a, x, (hl a h.mem.1).trans hx, (ha a p).2 h⟩
    · obtain ⟨a, x, hx, h⟩ := h2 q hq
      exact ⟨a, x, (hl a h.mem.2).trans hx, (ha q a).2 h⟩
  · obtain ⟨l, q, hl, hau, w, hq⟩ := hw a x u hx hu
    exact ⟨l, q, w, hl, hau, hq⟩

/-- **The words of the walls do not change if an edge is cut** at a vertex without a mark. -/
theorem HasWords.starEdge {α : Type*} {f : ℕ → α} {N : Set (List ℕ)} (hM : M ⊆ S.vertices)
    (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices) :
    HasWords (S.starEdge a b w) M f N ↔ HasWords S M f N := by
  have hl {v : ℕ} (hv : v ≠ w) : (S.starEdge a b w).label {v} = S.label {v} := by
    rw [label_starEdge, starLabel, if_neg, starParent_of_notMem]
    · exact fun h => hv (Finset.mem_singleton.1 h).symm
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_singleton]
      exact fun h => hab (h.1.trans h.2.symm)
  have hMw {v : ℕ} (hv : v ∈ M) : v ≠ w := fun h => hw (h ▸ hM hv)
  have ha := isAhead_starEdge hab he hw hM
  have hd {c : ℕ} (hc : c ≠ w) := (isDetour_isWallEdge hab he hw).forall_exists_path_iff
    (fun h => hw (hM h)) hc
  have hq {S' : StratifiedComplex L 1} {l q} (h : IsArc S' M (l ++ [q])) : q ≠ w :=
    hMw ((h.2.2 q (by simp)).2 (.inr List.getLast?_concat))
  refine ⟨fun h => h.congr (fun v hv => (hl (hMw hv)).symm) (fun p q => (ha p q).symm)
    fun c x u hx hu => ?_, fun h => h.congr (fun v hv => hl (hMw hv)) ha fun c x u hx hu => ?_⟩
  · have hc : c ≠ w := fun h => hw (h ▸ mem_faces.2 (by rw [hx]; rfl))
    refine (hd hc fun q => ∃ z, S.label {q} = some ⟨2, z⟩).1 (fun u hu => ?_) u hu
    obtain ⟨l, q, z, h1, h2, h3⟩ := h.exists_isArc c x u ((hl hc).trans hx) hu
    exact ⟨l, q, h1, h2, z, (hl (hq h1)).symm.trans h3⟩
  · have hc : c ≠ w := fun h => by
      have h1 : S.label {a, b} = some ⟨1, x⟩ := by
        rw [← hx, h, label_starEdge, starLabel, if_neg, starParent, if_pos (by simp)]
        · simp
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_singleton]
          exact fun h => hab (h.1.trans h.2.symm)
      have := S.card_le h1
      rw [Finset.card_pair hab] at this
      exact absurd this (by norm_num)
    refine (hd hc fun q => ∃ z, (S.starEdge a b w).label {q} = some ⟨2, z⟩).2 (fun u hu => ?_) u hu
    obtain ⟨l, q, z, h1, h2, h3⟩ := h.exists_isArc c x u ((hl hc).symm.trans hx) hu
    exact ⟨l, q, h1, h2, z, (hl (hq h1)).trans h3⟩

end DefectTQFT.RTDefect
