/-
Moving the cilium of a chord pattern past the first chord.
-/
import Canon.Lemmas.DefectTQFT.AGS.PatternAppend

/-!
# Moving the cilium

When the cilium moves from before the first end `v` to after the inverse end, the word is rotated
by one letter and all elements are conjugated by the value of `v`, so that the value of the word
stays. Compressing along chords that contain `v` gives the same pattern and the same elements.

## Main results

* `FreeGroup.ChordPattern.IsFace.rotate`: the pattern after the move.
* `FreeGroup.ChordPattern.compress_rotate`: its compression.
-/

namespace FreeGroup.ChordPattern

variable {α : Type*} [DecidableEq α]

/-- The conjugated elements. -/
def conjMarking {G : Type*} [Group G] (f : α → G) (c : G) (x : α) : G :=
  c * f x * c⁻¹

omit [DecidableEq α] in
theorem wordValue_conjMarking {G : Type*} [Group G] (f : α → G) (c : G) (w : List (α × Bool)) :
    wordValue (conjMarking f c) w = c * wordValue f w * c⁻¹ := by
  induction w with
  | nil => simp
  | cons l w ih =>
    have : letterValue (conjMarking f c) l = c * letterValue f l * c⁻¹ := by
      rcases l with ⟨x, _ | _⟩ <;> simp [letterValue, conjMarking, mul_assoc]
    rw [wordValue_cons, wordValue_cons, ih, this]
    group

variable {v : α × Bool} {A B w : List (α × Bool)}

variable (h : IsFace (v :: A ++ flipLetter v :: B) (v :: w))
include h

theorem rotate_tail_ne_nil : B ≠ [] := by
  rintro rfl
  obtain ⟨k, ⟨-, hp⟩, hk⟩ := h.path
  cases w with
  | nil => simpa using h.perm.length_eq
  | cons x w =>
    have := hp.1
    rw [nextEnd_append (nodup_split h.nodup).1] at this
    simp at this

omit h in
theorem rotate_perm :
    (B ++ v :: A ++ [flipLetter v]).Perm (v :: A ++ flipLetter v :: B) := by
  rw [List.perm_iff_count]
  intro x
  simp [List.count_append, List.count_cons]
  omega

/-- The next end after the move. -/
theorem nextEnd_rotate {l : α × Bool} (hl : l ∈ v :: A ++ flipLetter v :: B)
    (hlv : l ≠ flipLetter v) :
    (∀ x, nextEnd (v :: A ++ flipLetter v :: B) (some l) = some x →
      nextEnd (B ++ v :: A ++ [flipLetter v]) (some l) = some x) ∧
    (nextEnd (v :: A ++ flipLetter v :: B) (some l) = none →
      nextEnd (B ++ v :: A ++ [flipLetter v]) (some l) = some v) := by
  have hn := h.nodup
  have hn' := (rotate_perm (A := A) (B := B) (v := v)).nodup_iff.2 hn
  constructor
  · intro x hx
    rw [nextEnd_eq_some_iff hn] at hx
    rw [nextEnd_eq_some_iff hn']
    obtain ⟨C, D, e⟩ := hx
    rcases List.append_eq_append_iff.1 e with ⟨E, hC, hE⟩ | ⟨E, hA, hE⟩
    · -- the two ends stand behind the inverse of `v`
      rcases E with _ | ⟨y, E⟩
      · simp only [List.nil_append, List.cons.injEq] at hE
        exact absurd hE.1.symm hlv
      · simp only [List.cons_append, List.cons.injEq] at hE
        exact ⟨E, D ++ v :: A ++ [flipLetter v], by rw [hE.2]; simp⟩
    · rcases E with _ | ⟨y, _ | ⟨z, E⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at hE
        exact absurd hE.1 hlv
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hE
        obtain ⟨rfl, rfl, -⟩ := hE
        exact ⟨B ++ C, [], by rw [List.append_assoc, hA]; simp⟩
      · simp only [List.cons_append, List.cons.injEq] at hE
        obtain ⟨rfl, rfl, -⟩ := hE
        exact ⟨B ++ C, E ++ [flipLetter v], by rw [List.append_assoc, hA]; simp⟩
  · intro hx
    have hB := rotate_tail_ne_nil h
    obtain ⟨B', b, rfl⟩ := (List.eq_nil_or_concat' B).resolve_left hB
    have e := eq_getLast_of_nextEnd_eq_none hn (fun y hy => Option.some.inj hy ▸ hl) hx
    simp [List.getLast?_cons, List.getLast?_append] at e
    subst e
    exact (nextEnd_eq_some_iff hn').2 ⟨B', A ++ [flipLetter v], by simp⟩

/-- **The pattern after the move of the cilium.** -/
theorem IsFace.rotate :
    IsFace (B ++ v :: A ++ [flipLetter v]) (w ++ [v]) := by
  have hn := h.nodup
  have hσ := rotate_perm (A := A) (B := B) (v := v)
  refine ⟨hσ.nodup_iff.2 hn, fun l hl => hσ.mem_iff.2 (h.flip_mem l (hσ.mem_iff.1 hl)),
    (List.perm_append_singleton v w).trans (h.perm.trans hσ.symm), some (flipLetter v), ?_, ?_⟩
  · obtain ⟨k, ⟨-, hp⟩, hk⟩ := h.path
    have hwn := h.perm.nodup_iff.2 hn
    rw [List.nodup_cons] at hwn
    have key : ∀ (u : List (α × Bool)) (l : α × Bool), l ∈ v :: A ++ flipLetter v :: B →
        l ≠ flipLetter v → v ∉ u → IsPath (v :: A ++ flipLetter v :: B) (some l) u k →
        IsPath (B ++ v :: A ++ [flipLetter v]) (some l) (u ++ [v]) (some (flipLetter v)) := by
      intro u
      induction u with
      | nil =>
        intro l hl hlv _ hu
        cases (show some l = k from hu)
        exact ⟨(nextEnd_rotate h hl hlv).2 hk, rfl⟩
      | cons x u ih =>
        intro l hl hlv hv hu
        rw [List.mem_cons, not_or] at hv
        exact ⟨(nextEnd_rotate h hl hlv).1 x hu.1,
          ih _ (h.flip_mem x (mem_of_nextEnd hu.1))
            (fun e => hv.1 (flipLetter_injective e).symm) hv.2 hu.2⟩
    obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil (rotate_tail_ne_nil h)
    cases w with
    | nil => simpa using h.perm.length_eq
    | cons x w =>
      have hx := hp.1
      rw [nextEnd_append (nodup_split hn).1, List.head?_cons, Option.some.injEq] at hx
      subst hx
      simp only [List.mem_cons, not_or] at hwn
      refine ⟨rfl, ?_⟩
      exact key w _ (h.flip_mem b (by simp)) (fun e => hwn.1.1 (flipLetter_injective e).symm)
        hwn.1.2 hp.2
  · exact nextEnd_append (B := []) (nodup_split (A := B ++ v :: A) (B := []) (hσ.nodup_iff.2 hn)).1

/-- A path to the last corner moves with the cilium. -/
theorem rotate_isPath {r : List (α × Bool)} {p : α × Bool} {k' : Option (α × Bool)}
    (hp : p ∈ v :: A ++ flipLetter v :: B)
    (hv : v ∉ r) (hr : IsPath (v :: A ++ flipLetter v :: B) (some p) r k')
    (hk' : nextEnd (v :: A ++ flipLetter v :: B) k' = none) :
    IsPath (B ++ v :: A ++ [flipLetter v]) (if p = flipLetter v then none else some p) (r ++ [v])
      (some (flipLetter v)) := by
  induction r generalizing p with
  | nil =>
    cases (show some p = k' from hr)
    split
    · rename_i hpv
      subst hpv
      rw [nextEnd_append (nodup_split h.nodup).1, List.head?_eq_none_iff] at hk'
      exact absurd hk' (rotate_tail_ne_nil h)
    · rename_i hpv
      exact ⟨(nextEnd_rotate h hp hpv).2 hk', rfl⟩
  | cons x r ih =>
    rw [List.mem_cons, not_or] at hv
    have := ih (h.flip_mem x (mem_of_nextEnd hr.1)) hv.2 hr.2
    rw [if_neg fun e => hv.1 (flipLetter_injective e).symm] at this
    split
    · rename_i hpv
      subst hpv
      refine ⟨?_, this⟩
      have := hr.1
      rw [nextEnd_append (nodup_split h.nodup).1, List.head?_eq_some_iff] at this
      obtain ⟨B', rfl⟩ := this
      rfl
    · rename_i hpv
      exact ⟨(nextEnd_rotate h hp hpv).1 x hr.1, this⟩

omit h in
theorem sub_rotate (P : List α) (hv : v.1 ∈ P) :
    sub (v :: A ++ flipLetter v :: B) P = v :: sub A P ++ flipLetter v :: sub B P ∧
      sub (B ++ v :: A ++ [flipLetter v]) P = sub B P ++ v :: sub A P ++ [flipLetter v] := by
  simp [sub, hv, show (flipLetter v).1 ∈ P from hv]

/-- **The compression after the move of the cilium.** -/
theorem compress_rotate {G : Type*} [Group G] {P : List α} (hv : v.1 ∈ P) {u : List (α × Bool)}
    (hP : IsFace (sub (v :: A ++ flipLetter v :: B) P) (v :: u)) (f : α → G) :
    compress (B ++ v :: A ++ [flipLetter v]) P = compress (v :: A ++ flipLetter v :: B) P ∧
      ∀ x, (x, true) ∈ free (v :: A ++ flipLetter v :: B) P →
        compressMarking (B ++ v :: A ++ [flipLetter v]) P (conjMarking f (letterValue f v)) x =
          compressMarking (v :: A ++ flipLetter v :: B) P f x := by
  obtain ⟨e₁, e₂⟩ := sub_rotate (A := A) (B := B) P hv
  have hn := h.nodup
  have hn' := (rotate_perm (A := A) (B := B) (v := v)).nodup_iff.2 hn
  have h₁ : IsFace (v :: sub A P ++ flipLetter v :: sub B P) (v :: u) := e₁ ▸ hP
  have h₂ := h₁.rotate
  have hPσ : IsFace (sub (v :: A ++ flipLetter v :: B) P)
      (word (sub (v :: A ++ flipLetter v :: B) P)) := by rw [hP.word_eq]; exact hP
  have hPσ' : IsFace (sub (B ++ v :: A ++ [flipLetter v]) P)
      (word (sub (B ++ v :: A ++ [flipLetter v]) P)) := by rw [e₂, h₂.word_eq]; exact h₂
  refine ⟨(h.rotate.compress hPσ').pattern_unique ?_, fun x hx => ?_⟩
  · have : free (w ++ [v]) P = free (v :: w) P := by simp [free, hv]
    exact this ▸ h.compress hPσ
  -- the corners before and after the move
  obtain ⟨hxσ, hxP⟩ := mem_free.1 hx
  have hrest : ∀ e : α × Bool, e ∈ v :: A ++ flipLetter v :: B → e.1 ∉ P →
      potential (B ++ v :: A ++ [flipLetter v]) P (conjMarking f (letterValue f v))
          (subCorner (B ++ v :: A ++ [flipLetter v]) P (some e)) =
        potential (v :: A ++ flipLetter v :: B) P f
          (subCorner (v :: A ++ flipLetter v :: B) P (some e)) * (letterValue f v)⁻¹ := by
    intro e he heP
    obtain ⟨k', hp, hk'⟩ := exists_isPath_rest hPσ
      (subCorner_valid (v :: A ++ flipLetter v :: B) (some e))
    set k := subCorner (v :: A ++ flipLetter v :: B) P (some e) with hk
    have hkn : k ≠ none := by
      rw [hk, subCorner, Ne, List.getLast?_eq_none_iff]
      refine List.ne_nil_of_mem (a := v) (mem_sub.2 ⟨?_, hv⟩)
      simp [before]
    obtain ⟨p, hp'⟩ : ∃ p, k = some p := Option.ne_none_iff_exists'.1 hkn
    -- the smaller corner moves with the cilium
    have hcorner : subCorner (B ++ v :: A ++ [flipLetter v]) P (some e) =
        if p = flipLetter v then none else some p := by
      have hk' := hk
      rw [hp'] at hk'
      have hev : e ≠ v ∧ e ≠ flipLetter v := ⟨fun h => heP (h ▸ hv), fun h => heP (h ▸ hv)⟩
      simp only [List.mem_append, List.mem_cons, hev.1, hev.2, false_or] at he
      rcases he with he | he
      · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem he
        have hn₁ := hn
        simp only [List.cons_append, List.append_assoc] at hn₁
        rw [← List.cons_append] at hn₁
        rw [subCorner, (before_after_of_split (C := B ++ v :: A₁) (D := A₂ ++ [flipLetter v])
            (by simp) (nodup_split (A := B ++ v :: A₁) (B := A₂ ++ [flipLetter v])
              (by simpa using hn')).1).1]
        rw [subCorner, (before_after_of_split (C := v :: A₁) (D := A₂ ++ flipLetter v :: B)
            (by simp) (nodup_split hn₁).1).1] at hk'
        have hsub : sub ((v :: A₁) ++ [e]) P = sub (v :: A₁) P := by
          rw [sub_append]
          simp [sub, heP]
        have hne : sub (v :: A₁) P ≠ [] := List.ne_nil_of_mem (mem_sub.2 ⟨List.mem_cons_self, hv⟩)
        rw [hsub] at hk'
        rw [List.append_assoc, sub_append, hsub, List.getLast?_append_of_ne_nil _ hne, ← hk']
        rw [if_neg]
        rintro rfl
        have := (mem_sub.1 (List.mem_of_getLast? hk'.symm)).1
        refine (nodup_split (A := v :: (A₁ ++ e :: A₂)) (B := B) (by simpa using hn)).1 ?_
        simp only [List.mem_cons, List.mem_append] at this ⊢
        tauto
      · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem he
        rw [subCorner, (before_after_of_split (C := B₁) (D := B₂ ++ v :: A ++ [flipLetter v])
            (by simp) (nodup_split (A := B₁) (B := B₂ ++ v :: A ++ [flipLetter v])
              (by simpa using hn')).1).1]
        rw [subCorner, (before_after_of_split (C := v :: A ++ flipLetter v :: B₁) (D := B₂)
            (by simp) (nodup_split (A := v :: A ++ flipLetter v :: B₁) (B := B₂)
              (by simpa using hn)).1).1] at hk'
        have hsub : ∀ u : List (α × Bool), sub (u ++ [e]) P = sub u P := fun u => by simp [sub, heP]
        rw [hsub, (sub_rotate (A := A) (B := B₁) P hv).1] at hk'
        rw [hsub]
        rcases List.eq_nil_or_concat' (sub B₁ P) with hs | ⟨C, c, hs⟩
        · rw [hs] at hk' ⊢
          simp [List.getLast?_cons, List.getLast?_append] at hk'
          simp [hk']
        · rw [hs] at hk' ⊢
          simp [List.getLast?_cons, List.getLast?_append] at hk'
          subst hk'
          rw [if_neg]
          · simp
          · rintro rfl
            have : flipLetter v ∈ B₁ := (mem_sub.1 (hs ▸ by simp : flipLetter v ∈ sub B₁ P)).1
            refine (nodup_split (A := v :: A) (B := B₁ ++ e :: B₂) hn).2 ?_
            simp [this]
    -- the rest of the word moves along
    have hrestv : v ∉ rest (v :: A ++ flipLetter v :: B) P k := by
      rw [hp', rest, hP.word_eq]
      intro hv'
      refine (List.nodup_cons.1 (hP.perm.nodup_iff.2 hP.nodup)).1 ?_
      rw [List.dropWhile_cons] at hv'
      split at hv'
      · exact (List.dropWhile_subset _) (List.mem_of_mem_tail hv')
      · exact hv'
    have hr' : rest (B ++ v :: A ++ [flipLetter v]) P (if p = flipLetter v then none else some p) =
        rest (v :: A ++ flipLetter v :: B) P k ++ [v] := by
      have hsp : p ∈ v :: sub A P ++ flipLetter v :: sub B P :=
        e₁ ▸ subCorner_valid _ (some e) p (hk ▸ hp')
      obtain ⟨m, hm, hm'⟩ :=
        exists_isPath_rest hPσ' (k := if p = flipLetter v then none else some p)
        (fun q hq => by
          split at hq
          · simp at hq
          · obtain rfl : p = q := Option.some.inj hq
            rw [e₂]
            simp only [List.mem_append, List.mem_cons] at hsp ⊢
            tauto)
      refine (hm.unique hm' (k' := some (flipLetter v)) ?_ ?_).1
      · rw [hp', e₁] at hp
        rw [hp', e₂]
        rw [e₁] at hk'
        rw [hp'] at hrestv
        exact rotate_isPath h₁ hsp hrestv hp hk'
      · rw [e₂]
        exact nextEnd_append (B := [])
          (nodup_split (A := sub B P ++ v :: sub A P) (B := []) h₂.nodup).1
    rw [potential, potential, hcorner, hr', wordValue_append, wordValue_conjMarking,
      wordValue_conjMarking]
    simp [mul_assoc]
  have hfx : (x, false) ∈ v :: A ++ flipLetter v :: B := h.flip_mem (x, true) hxσ
  simp only [compressMarking, hxP, if_false, hrest _ hxσ hxP, hrest _ hfx hxP, conjMarking]
  group

end FreeGroup.ChordPattern
