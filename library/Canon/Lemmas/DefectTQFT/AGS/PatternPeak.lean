/-
Whitehead moves on one-face chord patterns that do not lengthen the word.
-/
import Canon.Lemmas.DefectTQFT.AGS.PatternInvariance
import Canon.Lemmas.DefectTQFT.AGS.CyclicConjugacy
import Canon.Lemmas.GroupTheory.FreeGroup.Lowering

/-!
# Whitehead moves on chord patterns

The word of a pattern with one face on all letters is cyclically reduced and its turns are the
neighbours in the pattern. A Whitehead move does not lengthen it only when, after moving the
cilium, the ends whose inverses are in the set of the move stand before all others. Sliding these
over the chord of the move gives a pattern with one face for the new automorphism, with similar
handle tuples.

## Main definitions

* `FreeGroup.ChordPattern.SimilarTo`: all tuples are similar to a given one.
* `FreeGroup.ChordPattern.Adapted`: an outer class with an adapted pattern.

## Main results

* `FreeGroup.ChordPattern.exists_rotation`: the cilium can be moved to every corner.
* `FreeGroup.ChordPattern.adapted_pathOuter`: peak reduction keeps adapted classes.
-/

namespace FreeGroup.ChordPattern

variable {α : Type*} [DecidableEq α] {G : Type*} [Group G] {σ w : List (α × Bool)} {f : α → G}
  {T₀ : List (G × G)}

/-- All tuples of the pattern are similar to the given one. -/
def SimilarTo (σ : List (α × Bool)) (f : α → G) (T₀ : List (G × G)) : Prop :=
  ∀ t, IsTuple σ f t → Similar t T₀

theorem SimilarTo.slide (hI : SimilarTo σ f T₀) (h : IsFace σ w) {l s : α × Bool}
    (hls : nextEnd σ (some l) = some s) (hs : s.1 ≠ l.1) :
    SimilarTo (ChordPattern.slide σ l s) (slideMarking f l s) T₀ := fun t ht => by
  obtain ⟨t₀, ht₀⟩ := h.exists_isTuple f
  exact ((h.similar_slide hls hs ht₀ ht).symm _ _).trans _ _ _ (hI t₀ ht₀)

theorem SimilarTo.of_slide {l s : α × Bool}
    (hI : SimilarTo (ChordPattern.slide σ l s) (slideMarking f l s) T₀) (h : IsFace σ w)
    (hls : nextEnd σ (some l) = some s) (hs : s.1 ≠ l.1) : SimilarTo σ f T₀ := fun t ht => by
  obtain ⟨t₀, ht₀⟩ := (h.slide f hls hs).1.exists_isTuple (slideMarking f l s)
  exact (h.similar_slide hls hs ht ht₀).trans _ _ _ (hI t₀ ht₀)

/-- **The cilium can be moved to every corner.** -/
theorem exists_rotation {P Q : List (α × Bool)} (h : IsFace σ (P ++ Q)) (hI : SimilarTo σ f T₀) :
    ∃ τ, IsFace τ (Q ++ P) ∧ τ.Perm σ ∧ SimilarTo τ (conjMarking f (wordValue f P)) T₀ := by
  induction P generalizing σ Q f with
  | nil =>
    refine ⟨σ, by simpa using h, .refl _, ?_⟩
    rwa [show conjMarking f (wordValue f []) = f from funext fun x => by simp [conjMarking]]
  | cons v P ih =>
    obtain ⟨k, hp, -⟩ := h.path
    obtain ⟨S, rfl⟩ := nextEnd_none_eq_some_iff.1 hp.1
    obtain ⟨A, B, rfl⟩ := List.append_of_mem
      ((List.mem_cons.1 (h.flip_mem v List.mem_cons_self)).resolve_left (flipLetter_ne v))
    rw [← List.cons_append] at h hI
    have h' : IsFace (B ++ v :: A ++ [flipLetter v]) (P ++ (Q ++ [v])) :=
      List.append_assoc P Q [v] ▸ h.rotate
    have hI' : SimilarTo (B ++ v :: A ++ [flipLetter v]) (conjMarking f (letterValue f v)) T₀ :=
      fun t ht => by
        obtain ⟨t₀, ht₀⟩ := h.exists_isTuple f
        exact ((h.similar_rotate ht₀ ht).symm _ _).trans _ _ _ (hI t₀ ht₀)
    obtain ⟨τ, hτ, hperm, hIτ⟩ := ih h' hI'
    refine ⟨τ, by simpa using hτ, hperm.trans rotate_perm, ?_⟩
    rwa [show conjMarking f (wordValue f (v :: P)) = conjMarking (conjMarking f (letterValue f v))
        (wordValue (conjMarking f (letterValue f v)) P) from funext fun x => by
      rw [wordValue_conjMarking]
      simp only [conjMarking, wordValue_cons]
      group]

omit [DecidableEq α] in
theorem wordValue_of (w : List (α × Bool)) : wordValue FreeGroup.of w = mk w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [wordValue_cons, ih, mk_cons]
    rcases l with ⟨x, _ | _⟩ <;> rfl

/-- The elements of the inverse automorphism on the generators. -/
def autMarking (ψ : MulAut (FreeGroup α)) (x : α) : FreeGroup α :=
  ψ.symm (FreeGroup.of x)

omit [DecidableEq α] in
theorem letterValue_autMarking (ψ : MulAut (FreeGroup α)) (l : α × Bool) :
    letterValue (autMarking ψ) l = ψ.symm (letterVal l) := by
  rcases l with ⟨x, _ | _⟩
  · show (ψ.symm (FreeGroup.of x))⁻¹ = ψ.symm ((FreeGroup.of x)⁻¹)
    rw [_root_.map_inv]
  · rfl

omit [DecidableEq α] in
theorem wordValue_autMarking (ψ : MulAut (FreeGroup α)) (w : List (α × Bool)) :
    wordValue (autMarking ψ) w = ψ.symm (mk w) := by
  induction w with
  | nil => simp [← one_eq_mk]
  | cons l w ih => rw [wordValue_cons, ih, letterValue_autMarking, mk_cons, _root_.map_mul]

omit [DecidableEq α] in
theorem autMarking_mul_conj (ψ : MulAut (FreeGroup α)) (c : FreeGroup α) :
    autMarking (ψ * MulAut.conj c⁻¹) = conjMarking (autMarking ψ) c := by
  funext x
  show (ψ * MulAut.conj c⁻¹).symm (FreeGroup.of x) = c * ψ.symm (FreeGroup.of x) * c⁻¹
  apply (ψ * MulAut.conj c⁻¹).injective
  rw [MulEquiv.apply_symm_apply, MulAut.mul_apply, MulAut.conj_apply]
  simp [mul_assoc]

omit [DecidableEq α] in
theorem toOuter_mul_conj (ψ : MulAut (FreeGroup α)) (c : FreeGroup α) :
    toOuter (ψ * MulAut.conj c) = toOuter ψ := by
  rw [_root_.map_mul, show toOuter (MulAut.conj c) = 1 from
    (QuotientGroup.eq_one_iff _).2 ⟨c, rfl⟩, mul_one]

/-- The word of a pattern with one face is cyclically reduced. -/
theorem IsFace.isCyclicallyReduced (h : IsFace σ w) : IsCyclicallyReduced w := by
  obtain ⟨k, hp, hk⟩ := h.path
  have hstep : ∀ A a b B, w = A ++ a :: b :: B → b ≠ flipLetter a := by
    rintro A a b B rfl rfl
    obtain ⟨m, -, -, hB, -⟩ := isPath_append_iff.1 hp
    obtain ⟨C, D, e⟩ := (nextEnd_eq_some_iff h.nodup).1 hB
    exact (nodup_split (e ▸ h.nodup)).2 List.mem_cons_self
  have hred : ∀ a b : α × Bool, b ≠ flipLetter a → a.1 = b.1 → a.2 = b.2 := fun a b hne e => by
    rcases fst_eq_fst_iff.1 e with rfl | rfl
    · rfl
    · exact absurd (flipLetter_flipLetter b).symm hne
  refine ⟨?_, fun a ha b hb => hred a b fun e => ?_⟩
  · clear hp
    induction w generalizing σ with
    | nil => exact List.isChain_nil
    | cons a u _ =>
      have : ∀ (u : List (α × Bool)) (A : List (α × Bool)) (a : α × Bool),
          (∀ A' x y B, A ++ a :: u = A' ++ x :: y :: B → y ≠ flipLetter x) →
          IsReduced (a :: u) := by
        intro u
        induction u with
        | nil => exact fun _ _ _ => List.isChain_singleton _
        | cons b u ih =>
          intro A a hA
          exact isReduced_cons_cons.2 ⟨hred a b (hA A a b u rfl),
            ih (A ++ [a]) b fun A' x y B e => hA A' x y B (by rw [← e]; simp)⟩
      exact this u [] a fun A' x y B e => hstep A' x y B (by simpa using e)
  · subst e
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 ha
    rw [hp.end_eq] at hk
    obtain ⟨v, hv⟩ := List.head?_eq_some_iff.1 hb
    rw [hv] at hp
    obtain ⟨S, rfl⟩ := nextEnd_none_eq_some_iff.1 hp.1
    rw [nextEnd, List.idxOf_cons_self, zero_add] at hk
    have : S = [] := by simpa [List.getElem?_eq_none_iff] using hk
    subst this
    exact flipLetter_ne _ (List.mem_singleton.1 (h.flip_mem _ List.mem_cons_self))

omit [DecidableEq α] in
theorem mem_turns {A B : List (α × Bool)} {x y : α × Bool} (e : w = A ++ x :: y :: B) :
    (x, y) ∈ turns w := by
  cases A with
  | nil => rw [e, List.nil_append, turns_cons, pathTurns_cons_cons]; exact List.mem_cons_self
  | cons a A =>
    rw [e, List.cons_append, turns_cons]
    have : ∀ (A : List (α × Bool)) (a z : α × Bool),
        (x, y) ∈ pathTurns (a :: (A ++ x :: y :: B)) z := by
      intro A
      induction A with
      | nil =>
        intro a z
        rw [List.nil_append, pathTurns_cons_cons, pathTurns_cons_cons]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      | cons b A ih =>
        intro a z
        rw [List.cons_append, pathTurns_cons_cons]
        exact List.mem_cons_of_mem _ (ih b z)
    exact this A a a

omit [DecidableEq α] in
theorem mem_turns_wrap {x y : α × Bool} (hx : w.getLast? = some x) (hy : w.head? = some y) :
    (x, y) ∈ turns w := by
  obtain ⟨L, rfl⟩ := List.head?_eq_some_iff.1 hy
  rw [turns_cons]
  have : ∀ (L : List (α × Bool)) (a z : α × Bool), (a :: L).getLast? = some x →
      (x, z) ∈ pathTurns (a :: L) z := by
    intro L
    induction L with
    | nil => intro a z hx; simp at hx; simp [pathTurns, hx]
    | cons b L ih =>
      intro a z hx
      rw [pathTurns_cons_cons]
      exact List.mem_cons_of_mem _ (ih b z (by simpa using hx))
  exact this L y y hx

theorem IsFace.turn_mem (h : IsFace σ w) {u y : α × Bool} (huy : nextEnd σ (some u) = some y) :
    (flipLetter u, y) ∈ turns w := by
  obtain ⟨A, B, e⟩ :=
    List.append_of_mem (h.perm.mem_iff.2 (h.flip_mem u (mem_of_nextEnd_left huy)))
  rw [h.nextEnd_eq_head e, List.head?_eq_some_iff] at huy
  obtain ⟨B', rfl⟩ := huy
  exact mem_turns e

/-- The first and the last letter of the word. -/
theorem IsFace.head_getLast (h : IsFace σ w) (hne : σ ≠ []) :
    w.head? = σ.head? ∧ w.getLast?.map flipLetter = σ.getLast? := by
  obtain ⟨k, hp, hk⟩ := h.path
  have hlast := eq_getLast_of_nextEnd_eq_none h.nodup (hp.end_mem h.flip_mem) hk
  cases w with
  | nil => exact absurd (List.Perm.nil_eq h.perm).symm hne
  | cons v w' =>
    refine ⟨hp.1.symm, ?_⟩
    obtain ⟨u, a, e⟩ := (List.eq_nil_or_concat' (v :: w')).resolve_left (by simp)
    rw [e] at hp ⊢
    rw [← hlast, hp.end_eq, List.getLast?_concat]
    rfl

variable [Fintype α]

omit [DecidableEq α] in
theorem length_eq_card (hn : σ.Nodup) (hall : ∀ l, l ∈ σ) :
    σ.length = Fintype.card (α × Bool) := by
  classical
  rw [← List.toFinset_card_of_nodup hn, ← Finset.card_univ]
  congr 1
  ext l
  simp [hall l]

/-- A move that does not lengthen the word has at most two crossings. -/
theorem crossings_le_two (h : IsFace σ w) (hall : ∀ l, l ∈ σ) (m : WhiteheadMove α)
    (hle : cyclicLength (m.aut (mk w)) ≤ Fintype.card (α × Bool)) : crossings m.set w ≤ 2 := by
  have hcyc := h.isCyclicallyReduced
  have h₁ := m.cyclicLength_aut (mk w)
  have h₀ : cyclicLength (mk w) = Fintype.card (α × Bool) := by
    rw [cyclicLength, cyclicWord_mk hcyc, h.perm.length_eq, length_eq_card h.nodup hall]
  rw [cyclicWord_mk hcyc, crossings_singleton _ hcyc, h₀] at h₁
  have h₂ : (w.countP fun l => decide (l.1 = m.letter.1)) = 2 := by
    rw [List.countP_eq_length_filter, (h.perm.filter _).length_eq]
    have hh : (σ.filter fun l => decide (l.1 = m.letter.1)).Perm [m.letter, flipLetter m.letter] :=
      (List.perm_ext_iff_of_nodup (h.nodup.filter _) (by simp [ne_flipLetter])).2 fun l => by
        simp [hall l, fst_eq_fst_iff]
    rw [hh.length_eq]
    rfl
  omega

omit [Fintype α] in
/-- A word with at most two crossings, and ends with inverse in the set first and others last. -/
theorem exists_prefix_of_crossings (h : IsFace σ w) (A : Finset (α × Bool))
    (hcr : crossings A w ≤ 2) (hhead : ∀ x ∈ σ.head?, flipLetter x ∈ A)
    (hlast : ∀ x ∈ σ.getLast?, flipLetter x ∉ A) :
    ∃ X Y, σ = X ++ Y ∧ (∀ x ∈ X, flipLetter x ∈ A) ∧ ∀ y ∈ Y, flipLetter y ∉ A := by
  set p : α × Bool → Bool := fun x => decide (flipLetter x ∈ A)
  refine ⟨σ.takeWhile p, σ.dropWhile p, (List.takeWhile_append_dropWhile).symm,
    fun x hx => by simpa [p] using List.mem_takeWhile_imp hx, fun y hy hyA => ?_⟩
  -- otherwise there are three crossing turns
  obtain ⟨y₀, Y', hY⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hy)
  have hy₀ : flipLetter y₀ ∉ A := by
    have := List.head?_dropWhile_not p σ
    rw [hY] at this
    simpa [p] using this
  have hσne : σ ≠ [] := by
    rintro rfl
    simp at hY
  obtain ⟨X', xl, hX⟩ := (List.eq_nil_or_concat' (σ.takeWhile p)).resolve_left <| by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (by simpa using hσne : σ.head? ≠ none)
    obtain ⟨S, rfl⟩ := List.head?_eq_some_iff.1 hx
    simp [p, hhead x hx]
  have hxl : flipLetter xl ∈ A := by
    simpa [p] using List.mem_takeWhile_imp (hX ▸ by simp : xl ∈ σ.takeWhile p)
  have hσ : σ = X' ++ xl :: y₀ :: Y' := by
    rw [← List.takeWhile_append_dropWhile (p := p) (l := σ), hX, hY]
    simp
  rw [hY, List.mem_cons] at hy
  have hyY : y ∈ Y' := hy.resolve_left fun e => hy₀ (e ▸ hyA)
  -- a later step from outside the set into it
  have hpair : ∀ (L : List (α × Bool)) (a : α × Bool), flipLetter a ∉ A → y ∈ L →
      ∃ U u v V, a :: L = U ++ u :: v :: V ∧ flipLetter u ∉ A ∧ flipLetter v ∈ A := by
    intro L
    induction L with
    | nil => intro a _ hy; simp at hy
    | cons b L ih =>
      intro a ha hy
      by_cases hb : flipLetter b ∈ A
      · exact ⟨[], a, b, L, rfl, ha, hb⟩
      · obtain ⟨U, u, v, V, e, hu, hv⟩ :=
          ih b hb ((List.mem_cons.1 hy).resolve_left fun e => hb (e ▸ hyA))
        exact ⟨a :: U, u, v, V, by simp [e], hu, hv⟩
  obtain ⟨U, u, v, V, hUV, hu, hv⟩ := hpair Y' y₀ hy₀ hyY
  have hn := h.nodup
  have t₁ : (flipLetter xl, y₀) ∈ turns w :=
    h.turn_mem ((nextEnd_eq_some_iff hn).2 ⟨X', Y', hσ⟩)
  have t₂ : (flipLetter u, v) ∈ turns w :=
    h.turn_mem ((nextEnd_eq_some_iff hn).2 ⟨X' ++ xl :: U, V, by rw [hσ, hUV]; simp⟩)
  obtain ⟨e₁, e₂⟩ := h.head_getLast hσne
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1
    (by simpa using hσne : σ.getLast? ≠ none)
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (by simpa using hσne : σ.head? ≠ none)
  rw [hz, Option.map_eq_some_iff] at e₂
  obtain ⟨x, hx, hxz⟩ := e₂
  have t₃ : (x, q) ∈ turns w := mem_turns_wrap hx (e₁.trans hq)
  have hqA := hhead q hq
  have hzA : x ∉ A := by
    have := hlast z hz
    rwa [← hxz, flipLetter_flipLetter] at this
  have c₁ : FreeGroup.Crosses A (flipLetter xl, y₀) := by simp [FreeGroup.Crosses, hxl, hy₀]
  have c₂ : FreeGroup.Crosses A (flipLetter u, v) := by simp [FreeGroup.Crosses, hu, hv]
  have c₃ : FreeGroup.Crosses A (x, q) := by simp [FreeGroup.Crosses, hzA, hqA]
  have hzu : u ≠ z := fun e => by
    subst e
    have : σ = (X' ++ xl :: U) ++ u :: v :: V := by rw [hσ, hUV]; simp
    obtain ⟨S, hS⟩ := List.getLast?_eq_some_iff.1 hz
    rw [this] at hn hS
    exact (nodup_split hn).2 (by
      have hm : u ∈ (v :: V) := by
        have := congrArg List.getLast? hS
        simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton] at this
        rcases hl : (v :: V).getLast? with _ | z'
        · simp at hl
        · rw [hl] at this
          simp at this
          exact this ▸ List.mem_of_getLast? hl
      exact hm)
  have hsub : [(flipLetter xl, y₀), (flipLetter u, v), (x, q)] ⊆
      (turns w).filter fun t => decide (FreeGroup.Crosses A t) := by
    simp [List.subset_def, t₁, t₂, t₃, c₁, c₂, c₃]
  have hnd : [(flipLetter xl, y₀), (flipLetter u, v), (x, q)].Nodup := by
    have h1 : flipLetter xl ≠ flipLetter u := fun e => hu (e ▸ hxl)
    have h2 : flipLetter xl ≠ x := fun e => hzA (e ▸ hxl)
    have h3 : flipLetter u ≠ x := fun e => hzu (by rw [← hxz, ← e, flipLetter_flipLetter])
    simp [h1, h2, h3]
  have := (hnd.subperm hsub).length_le
  rw [crossings, List.countP_eq_length_filter] at hcr
  simp at this
  omega

omit [Fintype α] in
/-- A rotation after which an end with inverse in the set is first and another last. -/
theorem exists_rotation_split (h : IsFace σ w) (A : Finset (α × Bool)) {x y : α × Bool}
    (hx : x ∈ σ) (hxA : flipLetter x ∈ A) (hy : y ∈ σ) (hyA : flipLetter y ∉ A)
    (hI : SimilarTo σ f T₀) :
    ∃ τ u c, IsFace τ u ∧ τ.Perm σ ∧ SimilarTo τ (conjMarking f c) T₀ ∧
      wordValue (conjMarking f c) u = wordValue f w ∧
      (∀ z ∈ τ.head?, flipLetter z ∈ A) ∧ ∀ z ∈ τ.getLast?, flipLetter z ∉ A := by
  have hne : σ ≠ [] := List.ne_nil_of_mem hx
  by_cases hex : ∃ U a b V, σ = U ++ a :: b :: V ∧ flipLetter a ∉ A ∧ flipLetter b ∈ A
  · obtain ⟨U, a, b, V, e, ha, hb⟩ := hex
    obtain ⟨P, Q, hw⟩ := List.append_of_mem (h.perm.mem_iff.2 (h.flip_mem a (by simp [e])))
    have hnext := (nextEnd_eq_some_iff h.nodup).2 ⟨U, V, e⟩
    rw [h.nextEnd_eq_head hw, List.head?_eq_some_iff] at hnext
    obtain ⟨Q', rfl⟩ := hnext
    obtain ⟨τ, hτ, hperm, hIτ⟩ := exists_rotation (P := P ++ [flipLetter a]) (Q := b :: Q')
      (by rw [List.append_assoc]; exact hw ▸ h) hI
    have hτne : τ ≠ [] := fun e' => hne (by subst e'; exact hperm.nil_eq.symm)
    obtain ⟨e₁, e₂⟩ := hτ.head_getLast hτne
    refine ⟨τ, _, _, hτ, hperm, hIτ, ?_, ?_, ?_⟩
    · rw [hw, wordValue_conjMarking]
      simp [mul_assoc]
    · intro z hz
      rw [← e₁] at hz
      simp only [List.cons_append, List.head?_cons, Option.mem_some_iff] at hz
      exact hz ▸ hb
    · intro z hz
      rw [← e₂, ← List.append_assoc, List.getLast?_concat] at hz
      simp only [Option.map_some, Option.mem_some_iff, flipLetter_flipLetter] at hz
      exact hz ▸ ha
  · refine ⟨σ, w, 1, h, .refl _, ?_, ?_, ?_, ?_⟩
    · rwa [show conjMarking f 1 = f from funext fun z => by simp [conjMarking]]
    · rw [show conjMarking f 1 = f from funext fun z => by simp [conjMarking]]
    · intro z hz
      by_contra hzA
      obtain ⟨S, rfl⟩ := List.head?_eq_some_iff.1 hz
      have : ∀ (S : List (α × Bool)) (U : List (α × Bool)) (z : α × Bool),
          flipLetter z ∉ A → x ∈ z :: S →
          (∀ U' a b V, U ++ z :: S = U' ++ a :: b :: V → flipLetter a ∉ A → flipLetter b ∉ A) →
          False := by
        intro S
        induction S with
        | nil => intro U z hz hxz _; exact hz (List.mem_singleton.1 hxz ▸ hxA)
        | cons b S ih =>
          intro U z hz hxz hno
          refine ih (U ++ [z]) b (hno U z b S rfl hz)
            ((List.mem_cons.1 hxz).resolve_left fun e => hz (e ▸ hxA))
            fun U' a c V e => hno U' a c V (by rw [← e]; simp)
      exact this S [] z hzA hx fun U' a b V e ha hb => hex ⟨U', a, b, V, e, ha, hb⟩
    · intro z hz hzA
      obtain ⟨S, rfl⟩ := List.getLast?_eq_some_iff.1 hz
      obtain ⟨U, V, e⟩ := List.append_of_mem hy
      have : ∀ (V : List (α × Bool)) (U : List (α × Bool)) (a : α × Bool),
          flipLetter a ∉ A → z ∈ a :: V →
          (∀ U' a' b V', U ++ a :: V = U' ++ a' :: b :: V' → flipLetter a' ∉ A →
            flipLetter b ∉ A) → False := by
        intro V
        induction V with
        | nil => intro U a ha haz _; exact ha (List.mem_singleton.1 haz ▸ hzA)
        | cons b V ih =>
          intro U a ha haz hno
          refine ih (U ++ [a]) b (hno U a b V rfl ha)
            ((List.mem_cons.1 haz).resolve_left fun e => ha (e ▸ hzA))
            fun U' a' c V' e => hno U' a' c V' (by rw [← e]; simp)
      refine this V U y hyA ?_ fun U' a b V' e' ha hb => hex ⟨U', a, b, V', by rw [e, e'], ha, hb⟩
      have := congrArg List.getLast? e
      rw [List.getLast?_concat, List.getLast?_append_of_ne_nil _ (by simp)] at this
      exact List.mem_of_getLast? this.symm

/-- The element of the chord of the move on the ends that move. -/
def moveFactor (f : α → G) (a : α × Bool) (M : List (α × Bool)) (x : α × Bool) : G :=
  if x ∈ M then letterValue f a else 1

/-- The elements after the ends in `M` have slid along the chord of `a`. -/
def moveMarking (f : α → G) (a : α × Bool) (M : List (α × Bool)) (x : α) : G :=
  moveFactor f a M (x, true) * f x * (moveFactor f a M (x, false))⁻¹

omit [Fintype α] in
/-- One end slides, then the others. -/
theorem moveMarking_cons {f₁ : α → G} {a l : α × Bool} {M M' : List (α × Bool)}
    (hM : ∀ x, x ∈ M' ↔ x = l ∨ x ∈ M) (hlM : l ∉ M) (hal : l.1 ≠ a.1)
    (h₁ : letterValue f₁ l = letterValue f a * letterValue f l)
    (h₂ : ∀ y, y ≠ l.1 → f₁ y = f y) :
    moveMarking f₁ a M = moveMarking f a M' := by
  funext x
  have ha : letterValue f₁ a = letterValue f a := letterValue_congr (h₂ _ hal.symm)
  simp only [moveMarking, moveFactor, ha, hM]
  by_cases hx : x = l.1
  · subst hx
    rcases l with ⟨c, b⟩
    cases b
    · have hc : f₁ c = f c * (letterValue f a)⁻¹ := by
        rw [← inv_inj]
        simpa [letterValue] using h₁
      rw [hc]
      by_cases h3 : ((c, true) : α × Bool) ∈ M <;>
        simp [h3, hlM, mul_assoc]
    · have hc : f₁ c = letterValue f a * f c := by simpa [letterValue] using h₁
      rw [hc]
      by_cases h3 : ((c, false) : α × Bool) ∈ M <;>
        simp [h3, hlM, mul_assoc]
  · have hne : ∀ b, ((x, b) : α × Bool) ≠ l := fun b e => hx (e ▸ rfl)
    rw [h₂ x hx]
    simp [hne]

omit [Fintype α] in
/-- **Ends slide over the chord of `a` from both sides of its inverse.** -/
theorem exists_moved (X₁ X₂ Y₁ Y₂ : List (α × Bool)) {a : α × Bool} (f : α → G)
    (h : IsFace (X₁ ++ flipLetter a :: (X₂ ++ (Y₁ ++ a :: Y₂))) w)
    (hI : SimilarTo (X₁ ++ flipLetter a :: (X₂ ++ (Y₁ ++ a :: Y₂))) f T₀) :
    ∃ τ u, IsFace τ u ∧ τ.Perm (X₁ ++ flipLetter a :: (X₂ ++ (Y₁ ++ a :: Y₂))) ∧
      SimilarTo τ (moveMarking f a (X₁ ++ X₂)) T₀ ∧
      wordValue (moveMarking f a (X₁ ++ X₂)) u = wordValue f w := by
  induction hN : X₁.length + X₂.length generalizing X₁ X₂ Y₁ Y₂ f w with
  | zero =>
    obtain ⟨rfl, rfl⟩ : X₁ = [] ∧ X₂ = [] :=
      ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
    have : moveMarking f a ([] ++ []) = f := funext fun x => by simp [moveMarking, moveFactor]
    exact ⟨_, w, h, .refl _, by rwa [this], by rw [this]⟩
  | succ N ih =>
    have hn := h.nodup
    rcases List.eq_nil_or_concat' X₁ with rfl | ⟨X, l, rfl⟩
    · obtain ⟨l, X, rfl⟩ := List.exists_cons_of_ne_nil (l := X₂) fun e => by simp [e] at hN
      -- the first end behind moves to before `a`
      have hal : (flipLetter a).1 ≠ l.1 := by
        intro e
        simp only [List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons,
          List.mem_append, not_or] at hn
        rw [fst_eq_fst_iff, flipLetter_injective.eq_iff] at e
        rcases e with rfl | rfl <;> simp at hn
      have hsl : nextEnd ([] ++ flipLetter a :: (l :: X ++ (Y₁ ++ a :: Y₂))) (some (flipLetter a)) =
          some l := (nextEnd_eq_some_iff hn).2 ⟨[], X ++ (Y₁ ++ a :: Y₂), by simp⟩
      obtain ⟨σ', w', f', h', hv, hla, hslide, hmark⟩ := h.exists_slide_eq f hsl hal
      rw [flipLetter_flipLetter] at hla hslide hmark
      have hne : a.1 ≠ l.1 := hal
      have he : σ'.erase l = flipLetter a :: (X ++ (Y₁ ++ a :: Y₂)) := by
        rw [← erase_slide h'.nodup (hslide ▸ hn), hslide, List.nil_append,
          List.erase_cons_tail (by simpa using (ne_of_apply_ne Prod.fst hal : flipLetter a ≠ l)),
          List.cons_append, List.erase_cons_head]
      have hσ' : σ' = [] ++ flipLetter a :: (X ++ ((Y₁ ++ [l]) ++ a :: Y₂)) := by
        obtain ⟨C, D, e⟩ := (nextEnd_eq_some_iff h'.nodup).1 hla
        have hn' := e ▸ h'.nodup
        have hlC := (nodup_split hn').1
        rw [e, List.erase_append_right _ hlC, List.erase_cons_head] at he
        have haC : a ∉ C := fun hC =>
          (List.nodup_append.1 hn').2.2 a hC a (List.mem_cons_of_mem l List.mem_cons_self) rfl
        have hna : a ∉ flipLetter a :: (X ++ Y₁) := by
          have := nodup_split (A := flipLetter a :: (l :: X ++ Y₁)) (B := Y₂) (l := a)
            (by simpa using hn)
          simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at this ⊢
          tauto
        have hC : C = flipLetter a :: (X ++ Y₁) := by
          have i := congrArg (List.idxOf a) he
          rw [List.idxOf_append_of_notMem haC, List.idxOf_cons_self,
            show flipLetter a :: (X ++ (Y₁ ++ a :: Y₂)) = (flipLetter a :: (X ++ Y₁)) ++ a :: Y₂ by
              simp, List.idxOf_append_of_notMem hna, List.idxOf_cons_self] at i
          rw [show flipLetter a :: (X ++ (Y₁ ++ a :: Y₂)) =
              (flipLetter a :: (X ++ Y₁)) ++ a :: Y₂ by
            simp] at he
          exact List.append_inj_left he (by simpa using i)
        subst hC
        rw [show flipLetter a :: (X ++ (Y₁ ++ a :: Y₂)) = (flipLetter a :: (X ++ Y₁)) ++ a :: Y₂ by
          simp, List.append_cancel_left_eq, List.cons.injEq] at he
        rw [e, he.2]
        simp
      have hI' : SimilarTo σ' f' T₀ :=
        SimilarTo.of_slide (by rw [hslide, hmark]; exact hI) h' hla hne
      subst hσ'
      obtain ⟨τ, u, hτ, hperm, hIτ, hval⟩ := ih [] X (Y₁ ++ [l]) Y₂ f' h' hI'
        (by simp at hN ⊢; omega)
      have hlX : l ∉ [] ++ X := by
        have := nodup_split (A := [flipLetter a]) (B := X ++ (Y₁ ++ a :: Y₂)) (l := l)
          (by simpa using hn)
        simp only [List.nil_append]
        exact fun hx => this.2 (List.mem_append_left _ hx)
      have hmm : moveMarking f' a ([] ++ X) = moveMarking f a ([] ++ l :: X) := by
        refine moveMarking_cons (fun x => by simp) hlX hne.symm ?_ fun y hy => ?_
        · have := congrArg (fun F : α → G => letterValue F l) hmark
          simp only [slideMarking, letterValue_setValue_self] at this
          rw [← this, show letterValue f a = letterValue f' a from
            letterValue_congr (by rw [← hmark, slideMarking_of_ne _ hne])]
          group
        · rw [← hmark, slideMarking_of_ne _ hy]
      refine ⟨τ, u, hτ, hperm.trans ?_, hmm ▸ hIτ, by rw [← hmm, hval, hv]⟩
      rw [List.perm_iff_count]
      intro z
      simp [List.count_append, List.count_cons]
      omega
    · -- the last end in front moves to after `a`
      have hal : (flipLetter a).1 ≠ l.1 := by
        intro e
        have := nodup_split (A := X) (B := flipLetter a :: (X₂ ++ (Y₁ ++ a :: Y₂))) (l := l)
          (by simpa using hn)
        simp only [List.mem_cons, List.mem_append, not_or] at this
        rw [fst_eq_fst_iff, flipLetter_injective.eq_iff] at e
        rcases e with rfl | rfl <;> simp at this
      have hls : nextEnd (X ++ [l] ++ flipLetter a :: (X₂ ++ (Y₁ ++ a :: Y₂))) (some l) =
          some (flipLetter a) := (nextEnd_eq_some_iff hn).2 ⟨X, X₂ ++ (Y₁ ++ a :: Y₂), by simp⟩
      obtain ⟨h', hv⟩ := h.slide f hls hal
      have hI' := hI.slide h hls hal
      have hlX : l ∉ X := fun hX =>
        (List.nodup_append.1 (List.nodup_append.1 hn).1).2.2 l hX l List.mem_cons_self rfl
      have hσ' : ChordPattern.slide (X ++ [l] ++ flipLetter a :: (X₂ ++ (Y₁ ++ a :: Y₂))) l
          (flipLetter a) = X ++ flipLetter a :: (X₂ ++ (Y₁ ++ a :: (l :: Y₂))) := by
        rw [slide_eq hn (A := X ++ flipLetter a :: (X₂ ++ Y₁)) (B := Y₂) (by
          rw [List.append_assoc, List.singleton_append, List.erase_append_right _ hlX,
            List.erase_cons_head, flipLetter_flipLetter]
          simp)]
        simp
      rw [hσ'] at h' hI'
      obtain ⟨τ, u, hτ, hperm, hIτ, hval⟩ := ih X X₂ Y₁ (l :: Y₂) _ h' hI'
        (by simp at hN ⊢; omega)
      have hmm : moveMarking (slideMarking f l (flipLetter a)) a (X ++ X₂) =
          moveMarking f a (X ++ [l] ++ X₂) := by
        refine moveMarking_cons
          (fun x => by simp only [List.mem_append, List.mem_singleton]; tauto) ?_
          (fun e => hal e.symm) ?_ fun y hy => slideMarking_of_ne _ hy
        · have := nodup_split (A := X) (B := flipLetter a :: (X₂ ++ (Y₁ ++ a :: Y₂))) (l := l)
            (by simpa using hn)
          simp only [List.mem_cons, List.mem_append, not_or] at this ⊢
          tauto
        · rw [slideMarking, letterValue_setValue_self, letterValue_flipLetter, inv_inv]
      refine ⟨τ, u, hτ, hperm.trans ?_, hmm ▸ hIτ, by rw [← hmm, hval, hv]⟩
      rw [List.perm_iff_count]
      intro z
      simp [List.count_append, List.count_cons]
      omega

section Adapted

variable (R : FreeGroup α) (T₀ : List (FreeGroup α × FreeGroup α))

/-- An outer class with a representative whose inverse marks a pattern on all letters. -/
def Adapted (φ : OuterAut α) : Prop :=
  ∃ (ψ : MulAut (FreeGroup α)) (σ w : List (α × Bool)), toOuter ψ = φ ∧ IsFace σ w ∧
    (∀ l, l ∈ σ) ∧ wordValue (autMarking ψ) w = R ∧ SimilarTo σ (autMarking ψ) T₀

variable {R T₀}

theorem adapted_move (m : WhiteheadMove α) {φ : OuterAut α} (h : Adapted R T₀ φ)
    (hle : weight [R] ((WhiteheadGen.move m).outer * φ) ≤ Fintype.card (α × Bool)) :
    Adapted R T₀ ((WhiteheadGen.move m).outer * φ) := by
  obtain ⟨ψ, σ, w, rfl, hσ, hall, hval, hI⟩ := h
  obtain ⟨τ, u, c, hτ, hperm, hIτ, hvalτ, hhead, hlast⟩ := exists_rotation_split hσ m.set
    (hall (flipLetter m.letter)) (by simp [m.letter_mem]) (hall m.letter) m.flip_notMem hI
  rw [← autMarking_mul_conj] at hIτ hvalτ
  set ψ' := ψ * MulAut.conj c⁻¹ with hψ'
  have hout : toOuter ψ' = toOuter ψ := toOuter_mul_conj ψ c⁻¹
  rw [← hout] at hle ⊢
  have hallτ : ∀ l, l ∈ τ := fun l => hperm.mem_iff.2 (hall l)
  have hR : ψ' R = mk u := by
    rw [← hval, ← hvalτ, wordValue_autMarking, MulEquiv.apply_symm_apply]
  have hcr : crossings m.set u ≤ 2 := by
    refine crossings_le_two hτ hallτ m (le_trans (le_of_eq ?_) hle)
    rw [WhiteheadGen.outer, WhiteheadGen.aut, ← _root_.map_mul, weight_toOuter]
    simp [autWeight, MulAut.mul_apply, hR]
  obtain ⟨X, Y, rfl, hX, hY⟩ := exists_prefix_of_crossings hτ m.set hcr hhead hlast
  have haX : flipLetter m.letter ∈ X :=
    ((List.mem_append.1 (hallτ (flipLetter m.letter))).resolve_right fun hh =>
      hY _ hh (by simp [m.letter_mem]))
  have haY : m.letter ∈ Y :=
    ((List.mem_append.1 (hallτ m.letter)).resolve_left fun hh => m.flip_notMem (hX _ hh))
  obtain ⟨X₁, X₂, rfl⟩ := List.append_of_mem haX
  obtain ⟨Y₁, Y₂, rfl⟩ := List.append_of_mem haY
  have hshape : X₁ ++ flipLetter m.letter :: X₂ ++ (Y₁ ++ m.letter :: Y₂) =
      X₁ ++ flipLetter m.letter :: (X₂ ++ (Y₁ ++ m.letter :: Y₂)) := by simp
  rw [hshape] at hτ hIτ hallτ
  obtain ⟨τ', u', hτ', hperm', hIτ', hval'⟩ := exists_moved X₁ X₂ Y₁ Y₂ _ hτ hIτ
  have hmark : moveMarking (autMarking ψ') m.letter (X₁ ++ X₂) = autMarking (m.aut * ψ') := by
    have hmem : ∀ l, l.1 ≠ m.letter.1 → (l ∈ X₁ ++ X₂ ↔ flipLetter l ∈ m.set) := by
      intro l hl
      refine ⟨fun hh => hX l ?_, fun hh => ?_⟩
      · simp only [List.mem_append, List.mem_cons] at hh ⊢
        tauto
      · have := hallτ l
        simp only [List.mem_append, List.mem_cons] at this ⊢
        rcases this with h | h | h | h | h | h
        · exact .inl h
        · exact absurd (congrArg Prod.fst h) hl
        · exact .inr h
        · exact absurd hh (hY l (by simp [h]))
        · exact absurd (congrArg Prod.fst h) hl
        · exact absurd hh (hY l (by simp [h]))
    have hsymm : ∀ l, m.aut.symm (letterVal l) = m.symm.value l := fun l => by
      rw [← m.symm.aut_letterVal, m.aut_symm]
      rfl
    funext x
    refine eq_of_letterValue_eq (l := (x, true)) ?_
    show moveFactor _ _ _ (x, true) * autMarking ψ' x * (moveFactor _ _ _ (x, false))⁻¹ =
      ψ'.symm (m.aut.symm (letterVal (x, true)))
    rw [hsymm]
    by_cases hx : x = m.letter.1
    · have hout : ∀ b, (x, b) ∉ X₁ ++ X₂ := by
        intro b hb
        have hn := hτ.nodup
        have h₁ := nodup_split hn
        have h₂ := nodup_split (A := X₁ ++ flipLetter m.letter :: (X₂ ++ Y₁)) (B := Y₂)
          (by simpa using hn)
        simp only [List.mem_append, List.mem_cons, not_or] at h₁ h₂ hb
        rcases fst_eq_fst_iff.1 (show ((x, b) : α × Bool).1 = m.letter.1 from hx) with e | e <;>
          rw [e] at hb <;> tauto
      rw [m.symm.value_of_fst_eq (show ((x, true) : α × Bool).1 = _ from hx)]
      simp [moveFactor, hout, autMarking]
      rfl
    · have h₁ : ((x, true) : α × Bool).1 ≠ m.letter.1 := hx
      have h₂ : ((x, false) : α × Bool).1 ≠ m.letter.1 := hx
      rw [m.symm.value_of_fst_ne (show ((x, true) : α × Bool).1 ≠ _ from hx)]
      simp only [moveFactor, hmem _ h₁, hmem _ h₂, WhiteheadMove.mult,
        m.mem_symm_set (show (flipLetter (x, true)).1 ≠ m.letter.1 from hx), m.mem_symm_set h₁,
        _root_.map_mul, _root_.map_inv]
      have hl : ψ'.symm (letterVal m.symm.letter) = (letterValue (autMarking ψ') m.letter)⁻¹ := by
        show ψ'.symm (letterVal (flipLetter m.letter)) = _
        rw [letterVal_flipLetter, _root_.map_inv, letterValue_autMarking]
      simp only [flipLetter, Bool.not_true, Bool.not_false]
      rw [show autMarking ψ' x = ψ'.symm (letterVal (x, true)) from rfl]
      split_ifs <;> simp [hl, mul_assoc]
  refine ⟨m.aut * ψ', τ', u', ?_, hτ', fun l => hperm'.mem_iff.2 (hallτ l), ?_, ?_⟩
  · rw [_root_.map_mul]
    rfl
  · rw [← hmark, hval', hvalτ, hval]
  · rw [← hmark]
    exact hIτ'

omit [Fintype α] in
theorem adapted_perm (π : letterPerms α) {φ : OuterAut α} (h : Adapted R T₀ φ) :
    Adapted R T₀ ((WhiteheadGen.perm π).outer * φ) := by
  obtain ⟨ψ, σ, w, rfl, hσ, hall, hval, hI⟩ := h
  set a : α → α × Bool := fun i => (π : Equiv.Perm (α × Bool)) (i, true)
  have hrel : ∀ l, relabel a l = (π : Equiv.Perm (α × Bool)) l := by
    rintro ⟨i, _ | _⟩
    · exact (letterPerms_apply_flipLetter π (i, true)).symm
    · rfl
  have ha : Function.Injective fun i => (a i).1 := by
    intro i j e
    rcases fst_eq_fst_iff.1 e with e' | e'
    · exact congrArg Prod.fst ((π : Equiv.Perm (α × Bool)).injective e')
    · have h' : a i = (π : Equiv.Perm (α × Bool)) (flipLetter (j, true)) := by
        rw [letterPerms_apply_flipLetter]
        exact e'
      exact congrArg Prod.fst ((π : Equiv.Perm (α × Bool)).injective h')
  set f' := autMarking (permAut π * ψ)
  have hback : (fun i => letterValue f' (a i)) = autMarking ψ := by
    funext i
    rw [letterValue_autMarking]
    apply (permAut π * ψ).injective
    rw [MulEquiv.apply_symm_apply, MulAut.mul_apply, autMarking, MulEquiv.apply_symm_apply]
    exact (permAut_letterVal π (i, true)).symm
  refine ⟨permAut π * ψ, σ.map (relabel a), w.map (relabel a), ?_, hσ.map ha, fun l => ?_, ?_, ?_⟩
  · rw [_root_.map_mul]
    rfl
  · refine List.mem_map.2 ⟨(π : Equiv.Perm (α × Bool)).symm l, hall _, ?_⟩
    rw [hrel]
    exact (π : Equiv.Perm (α × Bool)).apply_symm_apply l
  · rw [wordValue_relabel, hback, hval]
  · intro t ht
    obtain ⟨t₀, ht₀⟩ := hσ.exists_isTuple (autMarking ψ)
    refine ((hσ.map ha).similar ht ?_).trans _ _ _ (hI t₀ ht₀)
    exact ht₀.relabel hσ.nodup ha f' hback

/-- **Peak reduction keeps adapted classes.** -/
theorem adapted_pathOuter (L : List (WhiteheadGen α)) {φ : OuterAut α}
    (hL : Within [R] (Fintype.card (α × Bool)) φ L) (h : Adapted R T₀ φ) :
    Adapted R T₀ (pathOuter L * φ) := by
  induction L generalizing φ with
  | nil => simpa [pathOuter] using h
  | cons t L ih =>
    rw [pathOuter, mul_assoc]
    refine ih hL.2 ?_
    cases t with
    | move m => exact adapted_move m h hL.2.head
    | perm π => exact adapted_perm π h

end Adapted

end FreeGroup.ChordPattern
