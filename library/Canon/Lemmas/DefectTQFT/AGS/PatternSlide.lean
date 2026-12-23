/-
Slides of a chord pattern and its compression.
-/
import Canon.Lemmas.DefectTQFT.AGS.PatternCompression

/-!
# Slides and compression

A slide of a free end over a chosen chord does not change the compression, one over a free
neighbour is a slide of the compression. Sliding free ends over chosen chords as long as possible
gathers all of them behind the chosen chords.

## Main results

* `FreeGroup.ChordPattern.IsFace.exists_slide_eq`: every pattern arises by each backward slide.
* `FreeGroup.ChordPattern.compress_slide_of_mem`: a slide over a chosen chord.
* `FreeGroup.ChordPattern.compress_slide_of_not_mem`: a slide over a free neighbour.
* `FreeGroup.ChordPattern.exists_gathered`: the free ends gathered behind the chosen chords.
-/

namespace FreeGroup.ChordPattern

variable {α : Type*} [DecidableEq α] {G : Type*} [Group G] {σ w : List (α × Bool)}
  {l s t : α × Bool} {P : List α} {f f' : α → G}

omit [DecidableEq α] in
theorem eq_of_letterValue_eq (h : letterValue f l = letterValue f' l) : f l.1 = f' l.1 := by
  rcases l with ⟨x, _ | _⟩ <;> simpa [letterValue] using h

omit [DecidableEq α] in
theorem wordValue_mirror (f : α → G) (w : List (α × Bool)) :
    wordValue f (w.map flipLetter).reverse = (wordValue f w)⁻¹ := by
  induction w with
  | nil => simp
  | cons v w ih => simp [ih]

theorem filter_slide {p : α × Bool → Bool} (hn : σ.Nodup) (hl : p l = false) :
    (slide σ l s).filter p = σ.filter p := by
  have h : ∀ u : List (α × Bool),
      (u.flatMap fun x => if x = flipLetter s then [x, l] else [x]).filter p = u.filter p := by
    intro u
    induction u with
    | nil => rfl
    | cons x u ih =>
      rw [List.flatMap_cons, List.filter_append, ih]
      split <;> by_cases hx : p x = true <;> simp_all
  rw [slide, h, hn.erase_eq_filter, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases hx : x = l <;> simp [hx, hl]

theorem mem_of_nextEnd_left {x : α × Bool} (h : nextEnd σ (some x) = some s) : x ∈ σ := by
  by_contra hx
  simp [nextEnd_of_not_mem hx] at h

theorem sub_slide (hn : σ.Nodup) (hl : l.1 ∉ P) : sub (slide σ l s) P = sub σ P :=
  filter_slide hn (by simpa using hl)

theorem erase_slide (hn : σ.Nodup) (hn' : (slide σ l s).Nodup) :
    (slide σ l s).erase l = σ.erase l := by
  rw [hn'.erase_eq_filter, hn.erase_eq_filter]
  exact filter_slide hn (by simp)

theorem slideMarking_of_ne (f : α → G) {x : α} (h : x ≠ l.1) : slideMarking f l s x = f x :=
  setValue_of_ne _ h

/-- **Every pattern with one face arises by each backward slide.** -/
theorem IsFace.exists_slide_eq (h : IsFace σ w) (f : α → G)
    (htl : nextEnd σ (some t) = some l) (ht : t.1 ≠ l.1) :
    ∃ σ' w' f', IsFace σ' w' ∧ wordValue f' w' = wordValue f w ∧
      nextEnd σ' (some l) = some (flipLetter t) ∧ ChordPattern.slide σ' l (flipLetter t) = σ ∧
      slideMarking f' l (flipLetter t) = f := by
  have hn := h.nodup
  have hr := h.mirror
  have htσ : t ∈ σ := mem_of_nextEnd_left htl
  have hlt : nextEnd σ.reverse (some l) = some t :=
    nextEnd_reverse hn (by simpa using htσ) htl
  obtain ⟨h', hv⟩ := hr.slide f hlt ht
  obtain ⟨-, h₂, -⟩ := nextEnd_slide hr hlt ht
  refine ⟨_, _, slideMarking f l t, h'.mirror, ?_, nextEnd_reverse h'.nodup
    (fun p e => Option.some.inj e ▸ mem_of_nextEnd_left h₂) h₂, ?_, ?_⟩
  · rw [wordValue_mirror, hv, wordValue_mirror, inv_inv]
  · obtain ⟨A, B, e⟩ := (nextEnd_eq_some_iff hn).1 htl
    have hn'' := h'.mirror.nodup
    have he : (ChordPattern.slide σ.reverse l t).reverse.erase l = σ.erase l := by
      rw [hn''.erase_eq_filter, hn.erase_eq_filter, List.filter_reverse,
        filter_slide hr.nodup (by simp), List.filter_reverse, List.reverse_reverse]
    have hlA : l ∉ A := fun hA =>
      (nodup_split (A := A ++ [t]) (B := B) (l := l) (by simpa [e] using hn)).1 (by simp [hA])
    rw [slide_eq (A := A) (B := B) hn'' (by
      rw [he, flipLetter_flipLetter, e, List.erase_append_right _ hlA,
        List.erase_cons_tail (by simpa using (ne_of_apply_ne Prod.fst ht : t ≠ l)),
        List.erase_cons_head]), flipLetter_flipLetter, e]
  · funext x
    by_cases hx : x = l.1
    · subst hx
      refine eq_of_letterValue_eq ?_
      rw [slideMarking, letterValue_setValue_self, slideMarking,
        letterValue_setValue_of_ne _ (show (flipLetter t).1 ≠ l.1 from ht),
        letterValue_setValue_self, letterValue_flipLetter]
      group
    · rw [slideMarking_of_ne _ hx, slideMarking_of_ne _ hx]

theorem rest_subset (k : Option (α × Bool)) : rest σ P k ⊆ sub σ P := by
  obtain ⟨k', hp, -⟩ := isPath_readFrom (σ := sub σ P) ((sub σ P).length + 1) none
  cases k with
  | none => exact hp.subset
  | some p =>
    exact fun x hx => hp.subset ((List.dropWhile_subset _) (List.mem_of_mem_tail hx))

theorem potential_congr {τ : List (α × Bool)} (hs : sub τ P = sub σ P)
    (hf : ∀ x ∈ P, f x = f' x) (k : Option (α × Bool)) :
    potential τ P f k = potential σ P f' k := by
  have hr : rest τ P k = rest σ P k := by cases k <;> simp [rest, hs]
  rw [potential, potential, hr]
  exact congrArg _ (wordValue_congr fun x hx => hf _ (mem_sub.1 (rest_subset k hx)).2)

variable (h : IsFace σ w) (hls : nextEnd σ (some l) = some s) (hs : s.1 ≠ l.1) (hl : l.1 ∉ P)
include h hl

theorem subCorner_slide {e : α × Bool} (he : e ≠ l) :
    subCorner (slide σ l s) P (some e) = subCorner σ P (some e) := by
  let p : α × Bool → Bool := fun m => decide (m.1 ∈ P ∨ m = e)
  have hp : ∀ m : α × Bool, m.1 ∈ P → p m = true := fun m hm => decide_eq_true (.inl hm)
  have hpe : p e = true := decide_eq_true (.inr rfl)
  rw [← subCorner_filter (slide σ l s) hp hpe, ← subCorner_filter σ hp hpe,
    filter_slide h.nodup (decide_eq_false (not_or.2 ⟨hl, he.symm⟩))]

include hls hs in
theorem subCorner_slide_self :
    subCorner (slide σ l s) P (some l) = subCorner (slide σ l s) P (some (flipLetter s)) := by
  rw [subCorner_step ((slide_perm h hls hs).nodup_iff.2 h.nodup) (nextEnd_slide h hls hs).2.1,
    if_neg hl]

/-- The elements agree away from the moving chord. -/
theorem compressMarking_slide_of_ne (f : α → G) {x : α} (hx : x ≠ l.1) :
    compressMarking (slide σ l s) P (slideMarking f l s) x = compressMarking σ P f x := by
  have hH := potential_congr (σ := σ) (τ := slide σ l s) (f := slideMarking f l s) (f' := f)
    (sub_slide h.nodup hl) (fun y hy => slideMarking_of_ne f fun e => hl (e ▸ hy))
  have hne : ∀ b, ((x, b) : α × Bool) ≠ l := fun b e => hx (e ▸ rfl)
  simp only [compressMarking, slideMarking_of_ne f hx, hH, subCorner_slide h hl (hne true),
    subCorner_slide h hl (hne false)]

include hls hs in
/-- **A slide over a chosen chord does not change the compression.** -/
theorem compress_slide_of_mem (hP : IsFace (sub σ P) (word (sub σ P))) (hsP : s.1 ∈ P) (f : α → G) :
    compress (slide σ l s) P = compress σ P ∧
      compressMarking (slide σ l s) P (slideMarking f l s) = compressMarking σ P f := by
  have hn := h.nodup
  obtain ⟨h', -⟩ := h.slide f hls hs
  have hsub := sub_slide (s := s) hn hl
  have hw : free (slideWord w l s) P = free w P := by
    have key : ∀ u : List (α × Bool),
        free (u.flatMap fun x => if x = l then [s, x] else [x]) P = free u P := by
      intro u
      induction u with
      | nil => rfl
      | cons x u ih =>
        rw [List.flatMap_cons, free, List.filter_append, ← free, ← free, ih]
        by_cases hx : x = l <;> by_cases hxP : x.1 ∈ P <;> simp_all [free]
    rw [slideWord, key, free, free, (h.perm.nodup_iff.2 hn).erase_eq_filter, List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases hx : x = s <;> simp [hx, hsP]
  refine ⟨(hw ▸ h'.compress (hsub ▸ hP)).pattern_unique (h.compress hP), funext fun x => ?_⟩
  by_cases hx : x = l.1
  · subst hx
    refine eq_of_letterValue_eq ?_
    have hH := potential_congr (σ := σ) (τ := slide σ l s) (f := slideMarking f l s) (f' := f)
      hsub (fun y hy => slideMarking_of_ne f fun e => hl (e ▸ hy))
    have hfs : flipLetter s ∈ σ := h.flip_mem s (mem_of_nextEnd hls)
    rw [letterValue_compressMarking _ _ hl, letterValue_compressMarking _ _ hl, hH, hH,
      subCorner_slide_self h hls hs hl,
      subCorner_slide h hl (ne_of_apply_ne Prod.fst hs : flipLetter s ≠ l),
      subCorner_slide h hl (flipLetter_ne l), subCorner_of_mem hn hfs hsP,
      slideMarking, letterValue_setValue_self]
    simp only [potential, rest_eq_cons hP (subCorner_valid σ (some l))
      (nextEnd_subCorner_of_mem hn hls hsP), wordValue_cons]
    group
  · exact compressMarking_slide_of_ne h hl f hx

include hls hs in
/-- **A slide over a free neighbour is a slide of the compression.** -/
theorem compress_slide_of_not_mem (hP : IsFace (sub σ P) (word (sub σ P))) (hsP : s.1 ∉ P)
    (f : α → G) :
    nextEnd (compress σ P) (some l) = some s ∧
      compress (slide σ l s) P = slide (compress σ P) l s ∧
      compressMarking (slide σ l s) P (slideMarking f l s) =
        slideMarking (compressMarking σ P f) l s := by
  have hn := h.nodup
  have hlσ : l ∈ σ := mem_of_nextEnd_left hls
  have hL := h.compress hP
  have hnext : nextEnd (compress σ P) (some l) = some s := by
    obtain ⟨A, hA⟩ := exists_compress_eq_append_cons hn hP hlσ hl
    rw [hA, nextEnd_append (nodup_split (hA ▸ hL.nodup)).1, remainder_step_free hn hls hsP]
    rfl
  obtain ⟨h', -⟩ := h.slide f hls hs
  obtain ⟨hL', -⟩ := hL.slide f hnext hs
  have hsub := sub_slide (s := s) hn hl
  have hw : free (slideWord w l s) P = slideWord (free w P) l s := by
    have key : ∀ u : List (α × Bool),
        free (u.flatMap fun x => if x = l then [s, x] else [x]) P =
          (free u P).flatMap fun x => if x = l then [s, x] else [x] := by
      intro u
      induction u with
      | nil => rfl
      | cons x u ih =>
        rw [List.flatMap_cons, free, List.filter_append, ← free, ← free, ih]
        by_cases hx : x = l <;> by_cases hxP : x.1 ∈ P <;> simp_all [free]
    have hwn := h.perm.nodup_iff.2 hn
    rw [slideWord, slideWord, key, free, free, hwn.erase_eq_filter,
      (hwn.filter _).erase_eq_filter, List.filter_filter, List.filter_filter]
    simp [Bool.and_comm]
  refine ⟨hnext, (hw ▸ h'.compress (hsub ▸ hP)).pattern_unique hL', funext fun x => ?_⟩
  by_cases hx : x = l.1
  · subst hx
    refine eq_of_letterValue_eq ?_
    have hH := potential_congr (σ := σ) (τ := slide σ l s) (f := slideMarking f l s) (f' := f)
      hsub (fun y hy => slideMarking_of_ne f fun e => hl (e ▸ hy))
    rw [letterValue_compressMarking _ _ hl, hH, hH, subCorner_slide_self h hls hs hl,
      subCorner_slide h hl (ne_of_apply_ne Prod.fst hs : flipLetter s ≠ l),
      subCorner_slide h hl (flipLetter_ne l)]
    simp only [slideMarking, letterValue_setValue_self, letterValue_compressMarking _ _ hl,
      letterValue_compressMarking _ _ hsP, subCorner_step hn hls, if_neg hsP]
    group
  · rw [compressMarking_slide_of_ne h hl f hx, slideMarking_of_ne _ hx]

omit hl h in
/-- A list in which no free end precedes a chosen one. -/
theorem eq_sub_append_free (h : ∀ A a b B, σ = A ++ a :: b :: B → b.1 ∈ P → a.1 ∈ P) :
    σ = sub σ P ++ free σ P := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
    have := ih fun A x y B e => h (a :: A) x y B (by simp [e])
    by_cases ha : a.1 ∈ P
    · simpa [sub, free, ha] using this
    · have hsub : sub σ P = [] := by
        rcases σ with _ | ⟨b, σ⟩
        · rfl
        · have hb : b.1 ∉ P := fun hb => ha (h [] a b σ rfl hb)
          cases hs : sub (b :: σ) P with
          | nil => rfl
          | cons x u =>
            rw [hs, List.cons_append, List.cons.injEq] at this
            exact absurd (mem_sub.1 (hs ▸ List.mem_cons_self : x ∈ sub (b :: σ) P)).2
              (this.1 ▸ hb)
      rw [hsub, List.nil_append] at this
      simp only [sub, free, decide_not] at hsub this ⊢
      simp [ha, hsub, ← this]

omit hl h in
/-- **Free ends can be gathered behind the chosen chords by slides over them.** -/
theorem exists_gathered (I : List (α × Bool) → List (α × Bool) → (α → G) → Prop)
    (hI : ∀ σ w f l s, IsFace σ w → nextEnd σ (some l) = some s → l.1 ∉ P → s.1 ∈ P → I σ w f →
      I (slide σ l s) (slideWord w l s) (slideMarking f l s))
    (h : IsFace σ w) (hP : IsFace (sub σ P) (word (sub σ P))) (h₀ : I σ w f) :
    ∃ τ w' f', IsFace τ w' ∧ I τ w' f' ∧ sub τ P = sub σ P ∧ τ = sub σ P ++ free τ P := by
  induction hm : ((free σ P).map fun e => (rest σ P (subCorner σ P (some e))).length).sum
    using Nat.strong_induction_on generalizing σ w f with
  | _ n ih =>
    subst hm
    by_cases hex : ∃ l s, nextEnd σ (some l) = some s ∧ l.1 ∉ P ∧ s.1 ∈ P
    · obtain ⟨l, s, hls, hl, hsP⟩ := hex
      have hs : s.1 ≠ l.1 := fun e => hl (e ▸ hsP)
      obtain ⟨h', -⟩ := h.slide f hls hs
      have hn := h.nodup
      have hsub := sub_slide (s := s) hn hl
      have hrest : ∀ k, rest (slide σ l s) P k = rest σ P k := fun k => by
        cases k <;> simp [rest, hsub]
      have hlσ : l ∈ σ := mem_of_nextEnd_left hls
      have hlF : l ∈ free σ P := mem_free.2 ⟨hlσ, hl⟩
      have hperm : (free (slide σ l s) P).Perm (l :: (free σ P).erase l) :=
        ((slide_perm h hls hs).filter _).trans (List.perm_cons_erase hlF)
      obtain ⟨τ, w', f', hτ, hI', hτs, hτe⟩ := ih _ (by
          rw [(hperm.map _).sum_eq, ((List.perm_cons_erase hlF).map _).sum_eq, List.map_cons,
            List.map_cons, List.sum_cons, List.sum_cons]
          have hrec : ∀ e ∈ (free σ P).erase l,
              (rest (slide σ l s) P (subCorner (slide σ l s) P (some e))).length =
                (rest σ P (subCorner σ P (some e))).length := fun e he => by
            rw [hrest, subCorner_slide h hl ?_]
            rintro rfl
            exact (hn.filter _).not_mem_erase he
          rw [List.map_congr_left hrec, hrest, subCorner_slide_self h hls hs hl,
            subCorner_slide h hl (ne_of_apply_ne Prod.fst hs : flipLetter s ≠ l),
            subCorner_of_mem hn (h.flip_mem s (mem_of_nextEnd hls)) hsP,
            rest_eq_cons hP (subCorner_valid σ (some l)) (nextEnd_subCorner_of_mem hn hls hsP)]
          simp) h' (by rw [hsub]; exact hP) (hI σ w f l s h hls hl hsP h₀) rfl
      exact ⟨τ, w', f', hτ, hI', hτs.trans hsub, hsub ▸ hτe⟩
    · refine ⟨σ, w, f, h, h₀, rfl, eq_sub_append_free fun A a b B e hb => ?_⟩
      by_contra ha
      exact hex ⟨a, b, (nextEnd_eq_some_iff h.nodup).2 ⟨A, B, e⟩, ha, hb⟩

end FreeGroup.ChordPattern
