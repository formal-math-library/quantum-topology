/-
Tuples of handles read off a chord pattern, and the elementary moves between them.
-/
import Canon.Lemmas.DefectTQFT.AGS.PatternRotation
import Mathlib.Logic.Relation

/-!
# Handle tuples of a chord pattern

Two chords cross when their four ends alternate. A crossing pair is a handle; compressing along
it and going on gives a tuple of pairs of elements, one pair for every handle. The moves are
those of the twists about the two loops of a handle and about the loop that joins two
neighbouring handles.

## Main definitions

* `FreeGroup.ChordPattern.Crosses`: a crossing pair, given by its first two ends.
* `FreeGroup.ChordPattern.IsTuple`, `IsTupleFrom`: the tuples of a pattern.
* `FreeGroup.ChordPattern.Move`, `Similar`: the moves and the equivalence they generate.

## Main results

* `FreeGroup.ChordPattern.IsFace.exists_crosses`: every chord crosses another one.
* `FreeGroup.ChordPattern.IsFace.exists_isTuple`: every pattern with one face has a tuple.
-/

namespace FreeGroup.ChordPattern

section Moves

variable {G : Type*} [Group G]

/-- The three moves of tuples of handles. -/
inductive Move : List (G × G) → List (G × G) → Prop
  /-- The twist about the first loop of a handle. -/
  | twistA (s t : List (G × G)) (a b : G) : Move (s ++ (a, b) :: t) (s ++ (a, a * b) :: t)
  /-- The twist about the second loop of a handle. -/
  | twistB (s t : List (G × G)) (a b : G) : Move (s ++ (a, b) :: t) (s ++ (a * b⁻¹, b) :: t)
  /-- The twist about the loop that joins two neighbouring handles. -/
  | chain (s t : List (G × G)) (a b c d : G) : Move (s ++ (a, b) :: (c, d) :: t)
      (s ++ (a * (b * c)⁻¹, b * c * b * (b * c)⁻¹) ::
        (b * c * c * (b * c)⁻¹, b * c * d) :: t)

/-- Tuples connected by moves and their inverses. -/
abbrev Similar : List (G × G) → List (G × G) → Prop :=
  Relation.EqvGen Move

theorem Similar.append {t t' : List (G × G)} (h : Similar t t') (s u : List (G × G)) :
    Similar (s ++ t ++ u) (s ++ t' ++ u) := by
  induction h with
  | rel _ _ h =>
    refine .rel _ _ ?_
    cases h with
    | twistA v r a b => simpa using Move.twistA (s ++ v) (r ++ u) a b
    | twistB v r a b => simpa using Move.twistB (s ++ v) (r ++ u) a b
    | chain v r a b c d => simpa using Move.chain (s ++ v) (r ++ u) a b c d
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

theorem Similar.cons {t t' : List (G × G)} (h : Similar t t') (x : G × G) :
    Similar (x :: t) (x :: t') := by
  simpa using h.append [x] []

theorem Similar.map {H : Type*} [Group H] (φ : G →* H) {t t' : List (G × G)} (h : Similar t t') :
    Similar (t.map fun x => (φ x.1, φ x.2)) (t'.map fun x => (φ x.1, φ x.2)) := by
  induction h with
  | rel _ _ h =>
    refine .rel _ _ ?_
    cases h with
    | twistA v r a b =>
      simpa using Move.twistA (v.map fun x => (φ x.1, φ x.2)) (r.map fun x => (φ x.1, φ x.2))
        (φ a) (φ b)
    | twistB v r a b =>
      simpa using Move.twistB (v.map fun x => (φ x.1, φ x.2)) (r.map fun x => (φ x.1, φ x.2))
        (φ a) (φ b)
    | chain v r a b c d =>
      simpa using Move.chain (v.map fun x => (φ x.1, φ x.2)) (r.map fun x => (φ x.1, φ x.2))
        (φ a) (φ b) (φ c) (φ d)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

end Moves

variable {α : Type*} [DecidableEq α] {G : Type*} [Group G] {σ w : List (α × Bool)}
  {p q : α × Bool} {f g : α → G}

/-- The chords of `p` and `q` cross, `p` is their first end and `q` their second. -/
def Crosses (σ : List (α × Bool)) (p q : α × Bool) : Prop :=
  sub σ [p.1, q.1] = [p, q, flipLetter p, flipLetter q]

theorem sub_congr {P P' : List α} (h : ∀ x, x ∈ P ↔ x ∈ P') : sub σ P = sub σ P' :=
  List.filter_congr fun l _ => decide_eq_decide.2 (h l.1)

/-- Two crossing chords have one face. -/
theorem isFace_crossing (hn : [p, q, flipLetter p, flipLetter q].Nodup) :
    IsFace [p, q, flipLetter p, flipLetter q] [p, flipLetter q, flipLetter p, q] := by
  refine ⟨hn, fun l hl => ?_, ?_, some (flipLetter q), ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    rcases hl with rfl | rfl | rfl | rfl <;> simp
  · rw [List.perm_iff_count]
    intro a
    simp [List.count_cons]
    omega
  all_goals
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆, -⟩ := hn
    simp [IsPath, nextEnd, h₁, h₂, h₃, h₄, h₅, h₆]

theorem Crosses.isFace (hn : σ.Nodup) (h : Crosses σ p q) :
    IsFace (sub σ [p.1, q.1]) [p, flipLetter q, flipLetter p, q] := by
  rw [h]
  exact isFace_crossing (h ▸ hn.filter _)

theorem Crosses.word_eq (hn : σ.Nodup) (h : Crosses σ p q) :
    word (sub σ [p.1, q.1]) = [p, flipLetter q, flipLetter p, q] :=
  (h.isFace hn).word_eq

theorem Crosses.isFace_word (hn : σ.Nodup) (h : Crosses σ p q) :
    IsFace (sub σ [p.1, q.1]) (word (sub σ [p.1, q.1])) :=
  (h.word_eq hn).symm ▸ h.isFace hn

theorem Crosses.mem (h : Crosses σ p q) : p ∈ σ ∧ q ∈ σ :=
  ⟨(mem_sub.1 (h ▸ by simp : p ∈ sub σ [p.1, q.1])).1,
    (mem_sub.1 (h ▸ by simp : q ∈ sub σ [p.1, q.1])).1⟩

theorem Crosses.length_compress (hn : σ.Nodup) (h : Crosses σ p q) :
    (compress σ [p.1, q.1]).length + 4 = σ.length := by
  rw [(compress_perm hn (h.isFace_word hn)).length_eq]
  have := (List.filter_append_perm (fun l : α × Bool => decide (l.1 ∈ [p.1, q.1])) σ).length_eq
  rw [List.length_append, show List.filter _ σ = sub σ [p.1, q.1] from rfl, h] at this
  simp only [free, decide_not, List.length_cons, List.length_nil] at this ⊢
  omega

/-- The tuples of a pattern. -/
inductive IsTuple : List (α × Bool) → (α → G) → List (G × G) → Prop
  /-- The empty pattern. -/
  | nil (f : α → G) : IsTuple [] f []
  /-- A crossing pair and a tuple of the compression along it. -/
  | cons {σ : List (α × Bool)} {f : α → G} {t : List (G × G)} (p q : α × Bool)
      (hc : Crosses σ p q)
      (ht : IsTuple (compress σ [p.1, q.1]) (compressMarking σ [p.1, q.1] f) t) :
      IsTuple σ f ((letterValue f p, letterValue f q) :: t)

/-- A tuple that begins with a given crossing pair. -/
def IsTupleFrom (σ : List (α × Bool)) (f : α → G) (p q : α × Bool) (t : List (G × G)) : Prop :=
  ∃ t₁, IsTuple (compress σ [p.1, q.1]) (compressMarking σ [p.1, q.1] f) t₁ ∧
    t = (letterValue f p, letterValue f q) :: t₁

theorem compressMarking_congr {P : List α} (hn : σ.Nodup)
    (hP : IsFace (sub σ P) (word (sub σ P))) (h : ∀ l ∈ σ, f l.1 = g l.1) :
    ∀ l ∈ compress σ P, compressMarking σ P f l.1 = compressMarking σ P g l.1 := by
  intro l hl
  obtain ⟨hlσ, hlP⟩ := mem_free.1 ((compress_perm hn hP).mem_iff.1 hl)
  have hH : ∀ k, potential σ P f k = potential σ P g k := fun k =>
    congrArg _ (wordValue_congr fun x hx => h x (mem_sub.1 (rest_subset k hx)).1)
  simp [compressMarking, hlP, hH, h l hlσ]

/-- A tuple depends only on the elements of the chords of the pattern. -/
theorem IsTuple.congr {t : List (G × G)} (ht : IsTuple σ f t) (hn : σ.Nodup)
    (h : ∀ l ∈ σ, f l.1 = g l.1) : IsTuple σ g t := by
  induction ht generalizing g with
  | nil => exact .nil g
  | @cons σ f t p q hc ht ih =>
    rw [letterValue_congr (h p hc.mem.1), letterValue_congr (h q hc.mem.2)]
    exact .cons p q hc (ih ((compress_perm hn (hc.isFace_word hn)).nodup_iff.2 (hn.filter _))
      (compressMarking_congr hn (hc.isFace_word hn) h))

omit [DecidableEq α] in
theorem filter_eq_singleton {u : List (α × Bool)} {a : α × Bool} {p : α × Bool → Bool}
    (hn : u.Nodup) (ha : a ∈ u) (hp : p a = true) (h : ∀ x ∈ u, p x = true → x = a) :
    u.filter p = [a] := by
  classical
  exact List.perm_singleton.1 <| (List.perm_ext_iff_of_nodup (hn.filter p)
    (List.nodup_singleton a)).2 fun x => by
      simp only [List.mem_filter, List.mem_singleton]
      exact ⟨fun hx => h x hx.1 hx.2, fun hx => hx ▸ ⟨ha, hp⟩⟩

/-- **Every chord of a pattern with one face crosses another.** -/
theorem IsFace.exists_crosses (h : IsFace σ w) {v : α × Bool} (hv : v ∈ σ) :
    ∃ p q, Crosses σ p q ∧ v.1 ∈ [p.1, q.1] := by
  have hn := h.nodup
  -- the end `x` of the chord that comes first
  obtain ⟨x, A, B, C, rfl, hxv⟩ : ∃ x A B C, σ = A ++ x :: B ++ flipLetter x :: C ∧ x.1 = v.1 := by
    obtain ⟨A, D, e⟩ := List.append_of_mem hv
    have := e ▸ h.flip_mem v hv
    simp only [List.mem_append, List.mem_cons, flipLetter_ne, false_or] at this
    rcases this with hA | hD
    · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hA
      exact ⟨flipLetter v, A₁, A₂, D, by simp [e], rfl⟩
    · obtain ⟨D₁, D₂, rfl⟩ := List.append_of_mem hD
      exact ⟨v, A, D₁, D₂, by simp [e], rfl⟩
  have hn₁ : (A ++ x :: (B ++ flipLetter x :: C)).Nodup := by simpa using hn
  obtain ⟨hxA, hxBC⟩ := nodup_split hn₁
  obtain ⟨hxAB, hxC⟩ := nodup_split hn
  simp only [List.mem_append, List.mem_cons, not_or] at hxBC hxAB
  have hchord : ∀ u : List (α × Bool), x ∉ u → flipLetter x ∉ u →
      u.filter (fun l => decide (l.1 = x.1)) = [] :=
    fun u h₁ h₂ => List.filter_eq_nil_iff.2 fun y hy => by
      simp only [decide_eq_true_eq]
      intro e
      rcases fst_eq_fst_iff.1 e with rfl | rfl
      exacts [h₁ hy, h₂ hy]
  have hsA := hchord A hxA hxAB.1
  have hsB := hchord B hxBC.1 hxAB.2.2
  have hsC := hchord C hxBC.2.2 hxC
  have hsub : sub (A ++ x :: B ++ flipLetter x :: C) [x.1] = [x, flipLetter x] := by
    simp [sub, hsA, hsB, hsC, flipLetter]
  have hword : word [x, flipLetter x] = [x] := by
    simp [word, readFrom, nextEnd, ne_flipLetter]
  obtain ⟨e, heσ, hex, hne⟩ := exists_joining h (P := [x.1])
    ⟨flipLetter x, by rw [hsub]; simp, by rw [hsub, hword]; simp⟩
  rw [hsub] at hne
  simp only [outerCorners, hword, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hne
  have hcorner : ∀ y ∈ A ++ x :: B ++ flipLetter x :: C, y.1 ≠ x.1 →
      (y ∈ B ↔ ¬(subCorner (A ++ x :: B ++ flipLetter x :: C) [x.1] (some y) = none ∨
        subCorner (A ++ x :: B ++ flipLetter x :: C) [x.1] (some y) = some (flipLetter x))) := by
    intro y hy hyx
    have hyy : sub [y] [x.1] = [] := by simp [sub, hyx]
    have hy' : y ≠ x ∧ y ≠ flipLetter x := ⟨fun e => hyx (e ▸ rfl), fun e => hyx (e ▸ rfl)⟩
    simp only [List.mem_append, List.mem_cons, hy'.1, hy'.2, false_or] at hy
    rcases hy with (hy | hy) | hy
    · have hyB : y ∉ B := fun hyB => (List.nodup_append.1 hn₁).2.2 y hy y
        (List.mem_cons_of_mem x (List.mem_append_left _ hyB)) rfl
      obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hy
      rw [subCorner, (before_after_of_split (C := A₁) (D := A₂ ++ x :: B ++ flipLetter x :: C)
        (by simp) (nodup_split (A := A₁) (by simpa using hn₁)).1).1, sub_append, hyy,
        List.append_nil]
      have hA₁ := hchord A₁ (fun h => hxA (by simp [h])) fun h => hxAB.1 (by simp [h])
      simp [sub, hA₁, hyB]
    · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hy
      rw [subCorner, (before_after_of_split (C := A ++ x :: B₁) (D := B₂ ++ flipLetter x :: C)
        (by simp) (nodup_split (A := A ++ x :: B₁) (B := B₂ ++ flipLetter x :: C)
          (by simpa using hn₁)).1).1, sub_append, hyy, List.append_nil]
      have hB₁ := hchord B₁ (fun h => hxBC.1 (by simp [h])) fun h => hxAB.2.2 (by simp [h])
      simp [sub, hsA, hB₁, ne_flipLetter]
    · have hyB : y ∉ B := fun hyB => (List.nodup_append.1 hn).2.2 y
        (List.mem_append_right _ (List.mem_cons_of_mem x hyB)) y (List.mem_cons_of_mem _ hy) rfl
      obtain ⟨C₁, C₂, rfl⟩ := List.append_of_mem hy
      rw [subCorner, (before_after_of_split (C := A ++ x :: B ++ flipLetter x :: C₁) (D := C₂)
        (by simp) (nodup_split (A := A ++ x :: B ++ flipLetter x :: C₁) (B := C₂)
          (by simpa using hn)).1).1, sub_append, hyy, List.append_nil]
      have hC₁ := hchord C₁ (fun h => hxBC.2.2 (by simp [h])) fun h => hxC (by simp [h])
      simp [sub, hsA, hsB, hC₁, hyB, show (flipLetter x).1 = x.1 from rfl]
  have hex' : e ≠ x.1 := by simpa using hex
  obtain ⟨a, hae, haB, haB'⟩ : ∃ a : α × Bool, a.1 = e ∧ a ∈ B ∧ flipLetter a ∉ B := by
    have h₁ := hcorner (e, true) heσ hex'
    have h₂ := hcorner (e, false) (h.flip_mem (e, true) heσ) hex'
    by_cases hB : (e, true) ∈ B
    · exact ⟨(e, true), rfl, hB, fun h' => hne (iff_of_false (h₁.1 hB) (h₂.1 h'))⟩
    · refine ⟨(e, false), rfl, ?_, hB⟩
      by_contra hB'
      exact hne (iff_of_true (not_not.1 fun h' => hB (h₁.2 h')) (not_not.1 fun h' => hB' (h₂.2 h')))
  subst hae
  have haσ : a ∈ A ++ x :: B ++ flipLetter x :: C := by simp [haB]
  have hax : flipLetter a ≠ x ∧ flipLetter a ≠ flipLetter x :=
    ⟨fun e => hex' (e ▸ rfl), fun e => hex' (flipLetter_injective e ▸ rfl)⟩
  have hpair : ∀ u : List (α × Bool), x ∉ u → flipLetter x ∉ u → ∀ y ∈ u,
      y.1 = x.1 ∨ y.1 = a.1 → y = a ∨ y = flipLetter a := by
    intro u h₁ h₂ y hy h'
    rcases h' with h' | h'
    · rcases fst_eq_fst_iff.1 h' with rfl | rfl
      exacts [absurd hy h₁, absurd hy h₂]
    · exact fst_eq_fst_iff.1 h'
  have hnB : B.Nodup := (List.nodup_append.1 (List.nodup_cons.1 (List.nodup_append.1 hn₁).2.1).2).1
  let P : α × Bool → Bool := fun y => decide (y.1 = x.1 ∨ y.1 = a.1)
  have hPx : P x = true := by simp [P]
  have hPfx : P (flipLetter x) = true := by simp [P, flipLetter]
  have hPa : P a = true := by simp [P]
  have hPfa : P (flipLetter a) = true := by simp [P, flipLetter]
  have hB : B.filter P = [a] := filter_eq_singleton hnB haB hPa fun y hy hy' =>
    (hpair B hxBC.1 hxAB.2.2 y hy (of_decide_eq_true hy')).resolve_right fun e => haB' (e ▸ hy)
  have hfa := h.flip_mem a haσ
  simp only [List.mem_append, List.mem_cons, hax.1, hax.2, haB', false_or, or_false] at hfa
  have haA : a ∉ A := fun haA =>
    (List.nodup_append.1 hn₁).2.2 a haA a (List.mem_cons_of_mem x (List.mem_append_left _ haB)) rfl
  have haC : a ∉ C := fun haC => (List.nodup_append.1 hn).2.2 a
    (List.mem_append_right _ (List.mem_cons_of_mem x haB)) a (List.mem_cons_of_mem _ haC) rfl
  have hnone : ∀ u : List (α × Bool), x ∉ u → flipLetter x ∉ u → a ∉ u → flipLetter a ∉ u →
      u.filter P = [] := fun u h₁ h₂ h₃ h₄ => List.filter_eq_nil_iff.2 fun y hy hy' => by
    rcases hpair u h₁ h₂ y hy (of_decide_eq_true hy') with rfl | rfl
    exacts [h₃ hy, h₄ hy]
  rcases hfa with hA | hC
  · have hA' : A.filter P = [flipLetter a] := filter_eq_singleton (List.nodup_append.1 hn₁).1 hA
      hPfa fun y hy hy' =>
        (hpair A hxA hxAB.1 y hy (of_decide_eq_true hy')).resolve_left fun e => haA (e ▸ hy)
    have hC' : C.filter P = [] := hnone C hxBC.2.2 hxC haC fun h' =>
      (List.nodup_append.1 hn).2.2 _ (List.mem_append_left _ hA) _ (List.mem_cons_of_mem _ h') rfl
    refine ⟨flipLetter a, x, ?_, by simp [hxv]⟩
    rw [Crosses, sub_congr (P' := [x.1, a.1]) (fun y => by simp [flipLetter, or_comm]), sub]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    show List.filter P _ = _
    simp [List.filter_append, hA', hB, hC', hPx, hPfx]
  · have hC' : C.filter P = [flipLetter a] :=
      filter_eq_singleton (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).2 hC hPfa fun y hy hy' =>
        (hpair C hxBC.2.2 hxC y hy (of_decide_eq_true hy')).resolve_left fun e => haC (e ▸ hy)
    have hA' : A.filter P = [] := hnone A hxA hxAB.1 haA fun h' =>
      (List.nodup_append.1 hn).2.2 _ (List.mem_append_left _ h') _ (List.mem_cons_of_mem _ hC) rfl
    refine ⟨x, a, ?_, by simp [hxv]⟩
    rw [Crosses, sub]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    show List.filter P _ = _
    simp [List.filter_append, hA', hB, hC', hPx, hPfx]

/-- **Every pattern with one face has a tuple.** -/
theorem IsFace.exists_isTuple (h : IsFace σ w) (f : α → G) : ∃ t, IsTuple σ f t := by
  induction hm : σ.length using Nat.strong_induction_on generalizing σ w f with
  | _ n ih =>
    subst hm
    cases σ with
    | nil => exact ⟨[], .nil f⟩
    | cons v σ =>
      obtain ⟨p, q, hc, -⟩ := h.exists_crosses (v := v) List.mem_cons_self
      obtain ⟨t, ht⟩ := ih _ (by have := hc.length_compress h.nodup; omega)
        (h.compress (hc.isFace_word h.nodup)) (compressMarking (v :: σ) [p.1, q.1] f) rfl
      exact ⟨_, .cons p q hc ht⟩

theorem IsFace.exists_isTupleFrom (h : IsFace σ w) (f : α → G) (hc : Crosses σ p q) :
    ∃ t, IsTupleFrom σ f p q t ∧ IsTuple σ f t := by
  obtain ⟨t, ht⟩ := (h.compress (hc.isFace_word h.nodup)).exists_isTuple
    (compressMarking σ [p.1, q.1] f)
  exact ⟨_, ⟨t, ht, rfl⟩, .cons p q hc ht⟩

end FreeGroup.ChordPattern
