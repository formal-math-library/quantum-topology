/-
Juxtaposed chord patterns, and the free chord that joins the walks of some chosen chords.
-/
import Canon.Lemmas.DefectTQFT.AGS.PatternSlide

/-!
# Juxtaposed patterns and joining chords

Two patterns with one face written one behind the other have one face, with the product of the
words, and compressing along chords of the first does not see the second. If chosen chords of a
pattern with one face do not have one face, some free chord has one end in a gap on their walk
from the first corner and the other end in a gap off it.

## Main results

* `FreeGroup.ChordPattern.IsFace.append`: juxtaposition.
* `FreeGroup.ChordPattern.IsFace.free_of_gathered`: a gathered pattern is a juxtaposition.
* `FreeGroup.ChordPattern.compress_of_gathered`: compression of a gathered pattern.
* `FreeGroup.ChordPattern.exists_joining`: the joining chord.
-/

namespace FreeGroup.ChordPattern

variable {α : Type*} [DecidableEq α] {σ w A B a b : List (α × Bool)}

/-- The corner without a following end is the last. -/
theorem eq_getLast_of_nextEnd_eq_none (hn : σ.Nodup) {k : Option (α × Bool)}
    (hk : ∀ l ∈ k, l ∈ σ) (h : nextEnd σ k = none) : k = σ.getLast? := by
  have := nextEnd_reverse hn hk h
  rw [← this, nextEnd, List.head?_reverse]

theorem nextEnd_append_left {k : Option (α × Bool)} {v : α × Bool} (h : nextEnd A k = some v) :
    nextEnd (A ++ B) k = some v := by
  cases k with
  | none =>
    rw [nextEnd] at h ⊢
    rw [List.head?_append, h]
    rfl
  | some l =>
    obtain ⟨C, D, rfl, hC⟩ := List.eq_append_cons_of_mem (mem_of_nextEnd_left h)
    rw [List.append_assoc, List.cons_append, nextEnd_append hC]
    rw [nextEnd_append hC] at h
    rw [List.head?_append, h]
    rfl

theorem nextEnd_append_right {l : α × Bool} (h : l ∉ A) :
    nextEnd (A ++ B) (some l) = nextEnd B (some l) := by
  rw [nextEnd, nextEnd, List.idxOf_append_of_notMem h,
    List.getElem?_append_right (by omega)]
  congr 1
  omega

theorem IsPath.end_mem (hf : ∀ l ∈ σ, flipLetter l ∈ σ) {u : List (α × Bool)}
    {k : Option (α × Bool)} (h : IsPath σ none u k) : ∀ l ∈ k, l ∈ σ := by
  rcases List.eq_nil_or_concat' u with rfl | ⟨u', v, rfl⟩
  · cases (show none = k from h)
    simp
  · rintro l rfl
    exact (Option.some.inj h.end_eq).symm ▸ hf v (h.subset (by simp))

/-- **Two patterns one behind the other.** -/
theorem IsFace.append (hA : IsFace A a) (hB : IsFace B b) (hd : ∀ l ∈ A, l ∉ B) :
    IsFace (A ++ B) (a ++ b) := by
  have hn : (A ++ B).Nodup :=
    List.nodup_append.2 ⟨hA.nodup, hB.nodup, fun x hx y hy e => hd x hx (e ▸ hy)⟩
  refine ⟨hn, fun l hl => ?_, hA.perm.append hB.perm, ?_⟩
  · exact (List.mem_append.1 hl).elim (fun h => List.mem_append_left _ (hA.flip_mem l h))
      fun h => List.mem_append_right _ (hB.flip_mem l h)
  obtain ⟨k, hp, hk⟩ := hA.path
  obtain ⟨k', hq, hk'⟩ := hB.path
  have hkA := eq_getLast_of_nextEnd_eq_none hA.nodup (hp.end_mem hA.flip_mem) hk
  have left : ∀ {u : List (α × Bool)} {j j' : Option (α × Bool)},
      IsPath A j u j' → IsPath (A ++ B) j u j' := by
    intro u
    induction u with
    | nil => exact fun h => h
    | cons v u ih => exact fun h => ⟨nextEnd_append_left h.1, ih h.2⟩
  have hfirst : nextEnd (A ++ B) k = B.head? := hkA ▸ nextEnd_getLast hn
  cases b with
  | nil =>
    cases (show none = k' from hq)
    exact ⟨k, by simpa using left hp, hfirst.trans hk'⟩
  | cons v b =>
    have hright : ∀ x ∈ B, x ∉ A := fun x hx hxA => hd x hxA hx
    have right : ∀ {u : List (α × Bool)} {l : α × Bool} {j' : Option (α × Bool)}, l ∈ B →
        IsPath B (some l) u j' → IsPath (A ++ B) (some l) u j' ∧ ∀ x ∈ j', x ∈ B := by
      intro u
      induction u with
      | nil =>
        intro l j' hl h
        cases (show some l = j' from h)
        exact ⟨rfl, fun x hx => Option.some.inj hx ▸ hl⟩
      | cons x u ih =>
        intro l j' hl h
        obtain ⟨h₁, h₂⟩ := ih (hB.flip_mem x (mem_of_nextEnd h.1)) h.2
        exact ⟨⟨(nextEnd_append_right (hright l hl)).trans h.1, h₁⟩, h₂⟩
    obtain ⟨h₁, h₂⟩ := right (hB.flip_mem v (mem_of_nextEnd hq.1)) hq.2
    refine ⟨k', (left hp).append ⟨hfirst.trans hq.1, h₁⟩, ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, k' = some l := by
      rcases List.eq_nil_or_concat' b with rfl | ⟨b', x, rfl⟩
      · exact ⟨_, (show some (flipLetter v) = k' from hq.2).symm⟩
      · exact ⟨_, hq.2.end_eq⟩
    exact (nextEnd_append_right (hright l (h₂ l rfl))).trans hk'

section Gathered

variable {G : Type*} [Group G] {S P : List α} {τ : List (α × Bool)}
  (h : IsFace τ w) (hS : IsFace (sub τ S) (word (sub τ S)))
  (he : τ = sub τ S ++ free τ S)
include h he

/-- The smaller corner of a free end of a gathered pattern has nothing left to read. -/
theorem rest_subCorner_of_gathered (hP : IsFace (sub τ P) (word (sub τ P)))
    (hPS : ∀ x ∈ P, x ∈ S) {e : α × Bool} (hm : e ∈ free τ S) :
    rest τ P (subCorner τ P (some e)) = [] := by
  obtain ⟨C, D, hCD, hC⟩ := List.eq_append_cons_of_mem hm
  have e' : τ = (sub τ S ++ C) ++ e :: D := by
    rw [List.append_assoc, ← hCD, ← he]
  refine rest_eq_nil hP (subCorner_valid τ (some e)) ?_
  rw [nextEnd_subCorner h.nodup,
    (before_after_of_split e' (nodup_split (e' ▸ h.nodup)).1).2]
  have hD : sub D P = [] := by
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    have := (mem_free.1 (hCD.symm ▸ List.mem_append_right C (List.mem_cons_of_mem e hx) :
      x ∈ free τ S)).2
    simpa using fun hxP => this (hPS x.1 hxP)
  rw [hD]
  rfl

include hS

/-- **The free ends of a gathered pattern form a pattern with one face.** -/
theorem IsFace.free_of_gathered : IsFace (free τ S) (free w S) := by
  have hL := h.compress hS
  obtain ⟨A, hA⟩ := exists_compress_eq_append h.nodup hS he
  have hn : (sub τ S ++ free τ S).Nodup := he ▸ h.nodup
  have hb : before τ (sub τ S).getLast? = sub τ S ∧
      after τ (sub τ S).getLast? = free τ S := by
    rcases List.eq_nil_or_concat' (sub τ S) with hs | ⟨C, c, hs⟩
    · rw [hs, List.nil_append] at he
      rw [hs]
      exact ⟨rfl, he⟩
    · have he' : τ = C ++ c :: free τ S := by
        conv_lhs => rw [he, hs]
        simp
      rw [hs, show (C ++ [c]).getLast? = some c by simp]
      exact before_after_of_split he' (nodup_split (he' ▸ h.nodup)).1
  have hgap : gap τ S (sub τ S).getLast? = free τ S := by
    rw [gap, hb.2, List.takeWhile_eq_self_iff]
    exact fun x hx => by simpa using (mem_free.1 hx).2
  have hrest : rest τ S (subCorner τ S (sub τ S).getLast?) = [] := by
    refine rest_eq_nil hS (subCorner_valid τ _) ?_
    rw [nextEnd_subCorner h.nodup, hb.2]
    have : sub (free τ S) S = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by simpa using (mem_free.1 hx).2
    rw [this]
    rfl
  rw [remainder, hgap, hrest, List.flatMap_nil, List.append_nil] at hA
  have hA0 : A = [] := List.length_eq_zero_iff.1 <| by
    have := (compress_perm h.nodup hS).length_eq
    rw [hA, List.length_append] at this
    omega
  rwa [hA, hA0, List.nil_append] at hL

/-- **Compression of a gathered pattern along chosen chords.** -/
theorem compress_of_gathered (hP : IsFace (sub τ P) (word (sub τ P))) (hPS : ∀ x ∈ P, x ∈ S)
    (f : α → G) :
    compress τ P = compress (sub τ S) P ++ free τ S ∧
      (∀ x, x ∈ S → compressMarking τ P f x = compressMarking (sub τ S) P f x) ∧
      ∀ x, (x, true) ∈ free τ S → compressMarking τ P f x = f x := by
  have hsub : sub (sub τ S) P = sub τ P := by
    rw [sub, sub, sub, List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases hx : x.1 ∈ P <;> simp [hx, hPS]
  have hF := h.free_of_gathered hS he
  have hT := hS.compress (P := P) (hsub.symm ▸ hP)
  have hdisj : ∀ l ∈ compress (sub τ S) P, l ∉ free τ S := fun l hl hl' =>
    (mem_free.1 hl').2 (mem_sub.1 (mem_free.1 ((compress_perm hS.nodup (hsub.symm ▸ hP)).mem_iff.1
      hl)).1).2
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine (h.compress hP).pattern_unique ?_
    have hw : w = word (sub τ S) ++ free w S := by
      have := hS.append hF fun l hl hl' => (mem_free.1 hl').2 (mem_sub.1 hl).2
      rw [← he] at this
      exact h.word_unique this
    have : free w P = free (word (sub τ S)) P ++ free w S := by
      conv_lhs => rw [hw]
      rw [free, List.filter_append, ← free, ← free]
      congr 1
      refine List.filter_eq_self.2 fun x hx => ?_
      simpa using fun hxP => (mem_free.1 hx).2 (hPS x.1 hxP)
    rw [this]
    exact hT.append hF hdisj
  · have hp : ∀ l : α × Bool, l.1 ∈ P → decide (l.1 ∈ S) = true := fun l hl => by simp [hPS _ hl]
    have hc : ∀ b, subCorner (sub τ S) P (some (x, b)) = subCorner τ P (some (x, b)) := fun b =>
      subCorner_filter τ hp (by simp [hx])
    simp only [compressMarking, hc, potential_congr hsub fun _ _ => rfl]
  · obtain ⟨hxτ, hxS⟩ := mem_free.1 hx
    have hxP : x ∉ P := fun hxP => hxS (hPS x hxP)
    have hx' : (x, false) ∈ free τ S :=
      mem_free.2 ⟨h.flip_mem (x, true) hxτ, hxS⟩
    simp [compressMarking, hxP, potential, rest_subCorner_of_gathered h he hP hPS hx,
      rest_subCorner_of_gathered h he hP hPS hx']

end Gathered

theorem IsPath.isPrefix {u v : List (α × Bool)} {k m k' : Option (α × Bool)}
    (hu : IsPath σ k u m) (hv : IsPath σ k v k') (hk' : nextEnd σ k' = none) : u <+: v := by
  induction u generalizing k v with
  | nil => exact List.nil_prefix
  | cons x u ih =>
    rcases v with _ | ⟨y, v⟩
    · cases (show k = k' from hv)
      exact absurd (hk' ▸ hu.1) (by simp)
    · obtain rfl : x = y := Option.some.inj (hu.1.symm.trans hv.1)
      exact List.cons_prefix_cons.2 ⟨rfl, ih hu.2 hv.2⟩

/-- The corners on the walk from the first corner. -/
def outerCorners (σ : List (α × Bool)) : List (Option (α × Bool)) :=
  none :: (word σ).map fun v => some (flipLetter v)

theorem nextEnd_mem_word (hn : σ.Nodup) {k : Option (α × Bool)} {v : α × Bool}
    (hk : k ∈ outerCorners σ) (h : nextEnd σ k = some v) :
    v ∈ word σ := by
  obtain ⟨k', hp, hk'⟩ := exists_isPath_word hn
  have key : ∃ u, IsPath σ none u k := by
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨[], rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
      obtain ⟨U, V, e⟩ := List.append_of_mem hx
      rw [e] at hp
      obtain ⟨m, hU, hm, -⟩ := isPath_append_iff.1 hp
      exact ⟨U ++ [x], hU.append ⟨hm, rfl⟩⟩
  obtain ⟨u, hu⟩ := key
  exact ((hu.append (show IsPath σ k [v] (some (flipLetter v)) from ⟨h, rfl⟩)).isPrefix hp
    hk').subset (by simp)

/-- **Chosen chords that do not have one face are joined by a free chord.** -/
theorem exists_joining (h : IsFace σ w) {P : List α}
    (hP : ∃ v ∈ sub σ P, v ∉ word (sub σ P)) :
    ∃ e, (e, true) ∈ σ ∧ e ∉ P ∧
      ¬(subCorner σ P (some (e, true)) ∈ outerCorners (sub σ P) ↔
        subCorner σ P (some (e, false)) ∈ outerCorners (sub σ P)) := by
  by_contra hne
  have hiff : ∀ l ∈ σ, l.1 ∉ P → (subCorner σ P (some l) ∈ outerCorners (sub σ P) ↔
      subCorner σ P (some (flipLetter l)) ∈ outerCorners (sub σ P)) := by
    rintro ⟨x, b⟩ hl hx
    have hxt : (x, true) ∈ σ := by
      cases b
      · exact h.flip_mem _ hl
      · exact hl
    have : subCorner σ P (some (x, true)) ∈ outerCorners (sub σ P) ↔
        subCorner σ P (some (x, false)) ∈ outerCorners (sub σ P) := by
      by_contra hc
      exact hne ⟨x, hxt, hx, hc⟩
    cases b
    · exact this.symm
    · exact this
  obtain ⟨k, hp, -⟩ := h.path
  have key : ∀ (u : List (α × Bool)) (j j' : Option (α × Bool)), IsPath σ j u j' →
      subCorner σ P j ∈ outerCorners (sub σ P) →
      ∀ v ∈ u, v.1 ∈ P → v ∈ word (sub σ P) := by
    intro u
    induction u with
    | nil => simp
    | cons x u ih =>
      intro j j' ⟨hx, hu⟩ hj v hv hvP
      have hxσ := mem_of_nextEnd hx
      by_cases hxP : x.1 ∈ P
      · have hxw := nextEnd_mem_word (h.nodup.filter _) hj
          (nextEnd_subCorner_of_mem h.nodup hx hxP)
        refine (List.mem_cons.1 hv).elim (fun e => e ▸ hxw) fun hv => ih _ _ hu ?_ v hv hvP
        rw [subCorner_of_mem h.nodup (h.flip_mem x hxσ) (show (flipLetter x).1 ∈ P from hxP)]
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hxw, rfl⟩)
      · refine (List.mem_cons.1 hv).elim (fun e => absurd (e ▸ hvP) hxP)
          fun hv => ih _ _ hu ?_ v hv hvP
        rw [← hiff x hxσ hxP, subCorner_step h.nodup hx, if_neg hxP]
        exact hj
  obtain ⟨v, hv, hvw⟩ := hP
  obtain ⟨hvσ, hvP⟩ := mem_sub.1 hv
  exact hvw (key w none k hp List.mem_cons_self v (h.perm.mem_iff.2 hvσ) hvP)

end FreeGroup.ChordPattern
