import Canon.FusionRules.Cabling.Sanity
import Canon.FusionRules.ReducedTangleFunctor
import Canon.FusionRules.TrivialLabel.Sanity
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tests for reduced tangle functors

* The moves: the two sides of every move are words between the same rows, with the same sum of
  the products of the labels over the crossings; a move takes a word between two rows to a word
  between the same rows; a move stays a move inside a longer word and beside parallel strands,
  so that isotopic words stay isotopic when they are composed with a word or put beside
  strands; a curl of sign `+1` followed by one of sign `-1`, and a crossing followed by the
  crossing that undoes it, are isotopic to strands; two elementary tangles on disjoint strands
  may be exchanged in height; the braid relation of three strands, the two zigzags of a cup and
  a cap, and the two slides of a strand under and over a leg of a cap are isotopies of words.
* Weights: isotopic words have the same weight for a function of two labels that is multiplicative
  in each argument and nowhere zero.
* Words that are not isotopic: a strand with a curl and the strand; the Hopf link and two
  unknots.
-/

namespace FusionRules

namespace ReducedTangleFunctorSanity

open scoped DirectSum TensorProduct

open ReducedTangleFunctor TangleWordSanity

universe u v w

variable {k : Type w} [Field k]

/-! ### The Turaev moves -/

section Moves

variable {M : Type u} {dual : M → M}

/-- A curl is a word from the row `(a)` to itself. -/
theorem isWord_kink (over : Bool) (a : M) :
    TangleWord.IsWord dual (kink dual over a) [a] [a] := by
  cases over <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- For an involution, a curl on the left is a word from the row `(a)` to itself. -/
theorem isWord_kinkLeft (hd : ∀ a, dual (dual a) = a) (over : Bool) (a : M) :
    TangleWord.IsWord dual (kinkLeft dual over a) [a] [a] := by
  cases over <;> exact ⟨rfl, by simp [hd], by simp [hd], rfl⟩

/-- For an involution, the two sides of every move are words between the same rows. -/
theorem isWord_moves (hd : ∀ a, dual (dual a) = a) (a b c : M) :
    ∀ m ∈ moves dual a b c,
      ∃ r r', TangleWord.IsWord dual m.1 r r' ∧ TangleWord.IsWord dual m.2 r r' := by
  intro m hm
  simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[a], [a], (isWord_kink true a).append (isWord_kink false a), rfl⟩
  · exact ⟨[a, b], [a, b], ⟨rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨[a, b], [a, b], ⟨rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨[a, b, c], [c, b, a], ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨[a], [a], ⟨rfl, by simp [hd], rfl⟩, rfl⟩
  · exact ⟨[a], [a], ⟨rfl, by simp [hd], rfl⟩, rfl⟩
  · exact ⟨[a, b, dual a], [b], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨[a, b, dual a], [b], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨[b], [a, b, dual a], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨[b], [a, b, dual a], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨[a], [a], (isWord_kink false a).append (isWord_kink true a), rfl⟩
  · exact ⟨[a], [a], isWord_kinkLeft hd true a, isWord_kink true a⟩
  · exact ⟨[a], [a], isWord_kinkLeft hd false a, isWord_kink false a⟩

/-- With labels in `ℤ/3` and `â = -a`, the two sides of every move start at one of the rows
`(a)`, `(b)`, `(a, b)`, `(a, b, c)`, `(a, b, -a)` and end at the same row. -/
theorem target_moves :
    ∀ a b c : ZMod 3, ∀ m ∈ moves (fun x => -x) a b c,
      ∃ r ∈ [[a], [b], [a, b], [a, b, c], [a, b, -a]],
        (TangleWord.target (fun x => -x) m.1 r).isSome ∧
          TangleWord.target (fun x => -x) m.1 r = TangleWord.target (fun x => -x) m.2 r := by
  decide

/-- With labels in `ℤ/3` and `â = -a`, the two sides of every move have the same sum of the
products `a b` of the labels over the crossings `X₊`, minus those over the crossings `X₋`. -/
theorem linking_moves :
    ∀ a b c : ZMod 3, ∀ m ∈ moves (fun x => -x) a b c,
      (m.1.map fun t => t.2.1.linking (· * ·)).sum =
        (m.2.map fun t => t.2.1.linking (· * ·)).sum := by
  decide

/-- A list of simple tangles followed by another is a word exactly when the two lists are
words that meet at a row. -/
theorem isWord_append_iff {v v' : List (List M × TangleLetter M × List M)} {r r' : List M} :
    TangleWord.IsWord dual (v ++ v') r r' ↔
      ∃ mid, TangleWord.IsWord dual v r mid ∧ TangleWord.IsWord dual v' mid r' := by
  induction v generalizing r with
  | nil => exact ⟨fun h => ⟨r, rfl, h⟩, fun ⟨mid, h, h'⟩ => by cases h; exact h'⟩
  | cons t v ih =>
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨mid, h₁, h₂⟩ := ih.1 h'
      exact ⟨mid, ⟨h, h₁⟩, h₂⟩
    · rintro ⟨mid, ⟨h, h₁⟩, h₂⟩
      exact ⟨h, ih.2 ⟨mid, h₁, h₂⟩⟩

/-- A word and its row below determine its row above. -/
theorem isWord_target_unique {w : List (List M × TangleLetter M × List M)} {r r₁ r₂ : List M}
    (h₁ : TangleWord.IsWord dual w r r₁) (h₂ : TangleWord.IsWord dual w r r₂) : r₁ = r₂ := by
  induction w generalizing r with
  | nil => exact h₁.symm.trans h₂
  | cons t w ih => exact ih h₁.2 h₂.2

/-- A word that is not empty determines its row below. -/
theorem isWord_source_unique {w : List (List M × TangleLetter M × List M)} (hw : w ≠ [])
    {r₁ r₂ r₁' r₂' : List M} (h₁ : TangleWord.IsWord dual w r₁ r₁')
    (h₂ : TangleWord.IsWord dual w r₂ r₂') : r₁ = r₂ := by
  cases w with
  | nil => exact absurd rfl hw
  | cons t w => exact h₁.1.trans h₂.1.symm

/-- The first side of every move is not empty. -/
theorem moves_ne_nil (a b c : M) : ∀ m ∈ moves dual a b c, m.1 ≠ [] := by
  intro m hm
  simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kink, kinkLeft]

/-- For an involution, a move takes a word between two rows to a word between the same rows:
a move inside a word and beside parallel strands replaces a part of the word by a part between
the same rows, and two elementary tangles on disjoint strands that are exchanged in height lead
to the same row. -/
theorem step_isWord (hd : ∀ a, dual (dual a) = a)
    {w w' : List (List M × TangleLetter M × List M)} (h : Step dual w w') {r r' : List M}
    (hw : TangleWord.IsWord dual w r r') : TangleWord.IsWord dual w' r r' := by
  rcases h with ⟨a, b, c, m, hm, pre, post, p, s, rfl, rfl⟩ |
    ⟨pre, post, p, m, s, g, g', rfl, rfl⟩
  · obtain ⟨mid₂, h₁₂, h₃⟩ := isWord_append_iff.1 hw
    obtain ⟨mid₁, h₁, h₂⟩ := isWord_append_iff.1 h₁₂
    obtain ⟨d, e, hm₁, hm₂⟩ := isWord_moves hd a b c m hm
    have k₁ := hm₁.whisker p s (r := p ++ d ++ s) (r' := p ++ e ++ s) rfl rfl
    have hne : (m.1.map fun t => (p ++ t.1, t.2.1, t.2.2 ++ s)) ≠ [] := by
      simpa using moves_ne_nil a b c m hm
    obtain rfl := isWord_source_unique hne h₂ k₁
    obtain rfl := isWord_target_unique h₂ k₁
    exact (h₁.append (hm₂.whisker p s rfl rfl)).append h₃
  · obtain ⟨mid₂, h₁₂, h₃⟩ := isWord_append_iff.1 hw
    obtain ⟨mid₁, h₁, h₂⟩ := isWord_append_iff.1 h₁₂
    refine (h₁.append ?_).append h₃
    obtain ⟨e₁, e₂, e₃⟩ := h₂
    exact ⟨e₁.trans (by simp), by simp, Eq.trans (by simp) e₃⟩

/-- A move stays a move inside a longer list of simple tangles. -/
theorem step_append {w w' : List (List M × TangleLetter M × List M)} (h : Step dual w w')
    (pre post : List (List M × TangleLetter M × List M)) :
    Step dual (pre ++ w ++ post) (pre ++ w' ++ post) := by
  rcases h with ⟨a, b, c, m, hm, pre', post', p, s, rfl, rfl⟩ |
    ⟨pre', post', p, m, s, g, g', rfl, rfl⟩
  · exact Or.inl ⟨a, b, c, m, hm, pre ++ pre', post' ++ post, p, s, by simp, by simp⟩
  · exact Or.inr ⟨pre ++ pre', post' ++ post, p, m, s, g, g', by simp, by simp⟩

/-- A move stays a move beside parallel strands. -/
theorem step_whisker {w w' : List (List M × TangleLetter M × List M)} (h : Step dual w w')
    (P S : List M) :
    Step dual (w.map fun t => (P ++ t.1, t.2.1, t.2.2 ++ S))
      (w'.map fun t => (P ++ t.1, t.2.1, t.2.2 ++ S)) := by
  rcases h with ⟨a, b, c, m, hm, pre', post', p, s, rfl, rfl⟩ |
    ⟨pre', post', p, m, s, g, g', rfl, rfl⟩
  · exact Or.inl ⟨a, b, c, m, hm, pre'.map fun t => (P ++ t.1, t.2.1, t.2.2 ++ S),
      post'.map fun t => (P ++ t.1, t.2.1, t.2.2 ++ S), P ++ p, s ++ S,
      by simp [Function.comp_def], by simp [Function.comp_def]⟩
  · exact Or.inr ⟨pre'.map fun t => (P ++ t.1, t.2.1, t.2.2 ++ S),
      post'.map fun t => (P ++ t.1, t.2.1, t.2.2 ++ S), P ++ p, m, s ++ S, g, g',
      by simp, by simp⟩

/-- Isotopy is compatible with the composition of words: isotopic words below a word give
isotopic words. -/
theorem isotopic_comp_right {r r' r'' : List M} {w w' : TangleWord dual r r'}
    (h : Isotopic dual w w') (v : TangleWord dual r' r'') :
    Isotopic dual (w.comp v) (w'.comp v) := by
  unfold Isotopic at h ⊢
  induction h with
  | rel x y hxy =>
    exact Relation.EqvGen.rel _ _ (by simpa [TangleWord.comp] using step_append hxy [] v.1)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Isotopic words above a word give isotopic words. -/
theorem isotopic_comp_left {r r' r'' : List M} (v : TangleWord dual r r')
    {w w' : TangleWord dual r' r''} (h : Isotopic dual w w') :
    Isotopic dual (v.comp w) (v.comp w') := by
  unfold Isotopic at h ⊢
  induction h with
  | rel x y hxy =>
    exact Relation.EqvGen.rel _ _ (by simpa [TangleWord.comp] using step_append hxy v.1 [])
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Isotopy is compatible with parallel strands beside a word. -/
theorem isotopic_whisker (P S : List M) {d c r r' : List M} {w w' : TangleWord dual d c}
    (h : Isotopic dual w w') (hr : r = P ++ d ++ S) (hr' : r' = P ++ c ++ S) :
    Isotopic dual (w.whisker P S hr hr') (w'.whisker P S hr hr') := by
  unfold Isotopic at h ⊢
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (step_whisker hxy P S)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The word of a curl on a strand labelled `a`. -/
def kinkWord (dual : M → M) (over : Bool) (a : M) : TangleWord dual [a] [a] :=
  ⟨kink dual over a, isWord_kink over a⟩

/-- The framed first move: a strand with a curl of sign `+1` followed by a curl of sign `-1` is
isotopic to the strand. -/
theorem isotopic_kink_kink (a : M) :
    Isotopic dual ((kinkWord dual true a).comp (kinkWord dual false a)) (TangleWord.nil [a]) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨a, a, a, _, List.mem_cons_self, [], [], [], [],
    by simp [TangleWord.comp, kinkWord], rfl⟩)

/-- The second move: a crossing `X₊` followed by the crossing `X₋` that undoes it is isotopic
to two strands. -/
theorem isotopic_crossing_crossingInv (a b : M) :
    Isotopic dual
      (TangleWord.cons [] (TangleLetter.crossing a b) [] rfl rfl
        (TangleWord.cons [] (TangleLetter.crossingInv b a) [] rfl rfl (TangleWord.nil [a, b])))
      (TangleWord.nil [a, b]) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨a, b, a, _, List.mem_cons_of_mem _ List.mem_cons_self,
    [], [], [], [], rfl, rfl⟩)

/-- Far commutativity: a cup on the left and a crossing on the right of a strand may be
exchanged in height. -/
theorem isotopic_exchange (a b c d : M) :
    Isotopic dual
      (TangleWord.cons [] (TangleLetter.cup a) [b, c, d] rfl rfl
        (TangleWord.cons [a, dual a, b] (TangleLetter.crossing c d) [] rfl rfl
          (TangleWord.nil [a, dual a, b, d, c])))
      (TangleWord.cons [b] (TangleLetter.crossing c d) [] rfl rfl
        (TangleWord.cons [] (TangleLetter.cup a) [b, d, c] rfl rfl
          (TangleWord.nil [a, dual a, b, d, c]))) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨[], [], [], [b], [], TangleLetter.cup a,
    TangleLetter.crossing c d, rfl, rfl⟩)

/-- The third move: three strands labelled `a`, `b`, `c` that cross pairwise, the strand `a`
over the two others and the strand `b` over the strand `c`, give isotopic words whether the
strands `a` and `b` cross first or last (the braid relation). -/
theorem isotopic_braid (a b c : M) :
    Isotopic dual
      (TangleWord.cons [] (TangleLetter.crossing a b) [c] rfl rfl
        (TangleWord.cons [b] (TangleLetter.crossing a c) [] rfl rfl
          (TangleWord.cons [] (TangleLetter.crossing b c) [a] rfl rfl
            (TangleWord.nil [c, b, a]))))
      (TangleWord.cons [a] (TangleLetter.crossing b c) [] rfl rfl
        (TangleWord.cons [] (TangleLetter.crossing a c) [b] rfl rfl
          (TangleWord.cons [c] (TangleLetter.crossing a b) [] rfl rfl
            (TangleWord.nil [c, b, a])))) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨a, b, c, _,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    [], [], [], [], rfl, rfl⟩)

/-- The zigzag: for an involution, a cup on the right of a strand followed by a cap on the
left is isotopic to the strand. -/
theorem isotopic_zigzag (hd : ∀ a, dual (dual a) = a) (a : M) :
    Isotopic dual
      (TangleWord.cons [a] (TangleLetter.cup (dual a)) [] rfl rfl
        (TangleWord.cons [] (TangleLetter.cap a) [a] (by simp [hd]) rfl (TangleWord.nil [a])))
      (TangleWord.nil [a]) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨a, a, a, _,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))),
    [], [], [], [], rfl, rfl⟩)

/-- The other zigzag: a cup on the left of a strand followed by a cap on the right is isotopic
to the strand. -/
theorem isotopic_zigzag' (hd : ∀ a, dual (dual a) = a) (a : M) :
    Isotopic dual
      (TangleWord.cons [] (TangleLetter.cup a) [a] rfl rfl
        (TangleWord.cons [a] (TangleLetter.cap (dual a)) [] (by simp [hd]) rfl
          (TangleWord.nil [a])))
      (TangleWord.nil [a]) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨a, a, a, _,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))),
    [], [], [], [], rfl, rfl⟩)

/-- The slide: a strand labelled `b` that starts between the two legs of a cap may leave it
under the left leg or under the right leg; the two words are isotopic. -/
theorem isotopic_slide (a b : M) :
    Isotopic dual
      (TangleWord.cons [] (TangleLetter.crossing a b) [dual a] rfl rfl
        (TangleWord.cons [b] (TangleLetter.cap a) [] rfl rfl (TangleWord.nil [b])))
      (TangleWord.cons [a] (TangleLetter.crossingInv b (dual a)) [] rfl rfl
        (TangleWord.cons [] (TangleLetter.cap a) [b] rfl rfl (TangleWord.nil [b]))) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨a, b, a, _,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))),
    [], [], [], [], rfl, rfl⟩)

/-- The other slide: the same with the strand labelled `b` passing over the legs of the
cap. -/
theorem isotopic_slide' (a b : M) :
    Isotopic dual
      (TangleWord.cons [] (TangleLetter.crossingInv a b) [dual a] rfl rfl
        (TangleWord.cons [b] (TangleLetter.cap a) [] rfl rfl (TangleWord.nil [b])))
      (TangleWord.cons [a] (TangleLetter.crossing b (dual a)) [] rfl rfl
        (TangleWord.cons [] (TangleLetter.cap a) [b] rfl rfl (TangleWord.nil [b]))) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨a, b, a, _,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))),
    [], [], [], [], rfl, rfl⟩)

/-- The slide at a cup: a strand labelled `b` may reach its place between the two legs of a cup
from the right of the cup or from the left of it; the two words are isotopic. -/
theorem isotopic_cupSlide (a b : M) :
    Isotopic dual
      (TangleWord.cons [] (TangleLetter.cup a) [b] rfl rfl
        (TangleWord.cons [a] (TangleLetter.crossing (dual a) b) [] rfl rfl
          (TangleWord.nil [a, b, dual a])))
      (TangleWord.cons [b] (TangleLetter.cup a) [] rfl rfl
        (TangleWord.cons [] (TangleLetter.crossingInv b a) [dual a] rfl rfl
          (TangleWord.nil [a, b, dual a]))) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨a, b, a, _,
    List.getElem_mem (l := moves dual a b a) (n := 8) (by simp [moves]),
    [], [], [], [], rfl, rfl⟩)

/-- The two curls of opposite signs cancel in the other order as well. -/
theorem isotopic_kink_kink' (a : M) :
    Isotopic dual ((kinkWord dual false a).comp (kinkWord dual true a)) (TangleWord.nil [a]) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨a, a, a, _,
    List.getElem_mem (l := moves dual a a a) (n := 10) (by simp [moves]),
    [], [], [], [], by simp [TangleWord.comp, kinkWord, moves], rfl⟩)

/-- For an involution, a curl on the left of a strand is isotopic to the curl of the same sign
on its right. -/
theorem isotopic_kinkLeft (hd : ∀ a, dual (dual a) = a) (a : M) :
    Isotopic dual (⟨kinkLeft dual true a, isWord_kinkLeft hd true a⟩ : TangleWord dual [a] [a])
      (kinkWord dual true a) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨a, a, a, _,
    List.getElem_mem (l := moves dual a a a) (n := 11) (by simp [moves]),
    [], [], [], [], by simp [moves], by simp [kinkWord, moves]⟩)

end Moves

/-! ### The lines of a commutative group -/

section Group

variable {G : Type} [CommGroup G]

/-- A function of two labels in a commutative group that is multiplicative in each argument
and nowhere zero is `1` when an argument is `1`, and takes the inverse of a label to the
inverse. -/
theorem bimul_facts (β : G → G → k) (h₁ : ∀ a b c, β (a * b) c = β a c * β b c)
    (h₂ : ∀ a b c, β a (b * c) = β a b * β a c) (hne : ∀ a b, β a b ≠ 0) :
    (∀ a, β a 1 = 1 ∧ β 1 a = 1) ∧ (∀ a b, β a⁻¹ b = (β a b)⁻¹) ∧
      ∀ a b, β a b⁻¹ = (β a b)⁻¹ := by
  have e1 : ∀ a, β a 1 = 1 := fun a => by
    have h := h₂ a 1 1
    rw [mul_one] at h
    exact (mul_eq_left₀ (hne a 1)).1 h.symm
  have e2 : ∀ a, β 1 a = 1 := fun a => by
    have h := h₁ 1 1 a
    rw [mul_one] at h
    exact (mul_eq_left₀ (hne 1 a)).1 h.symm
  refine ⟨fun a => ⟨e1 a, e2 a⟩, fun a b => ?_, fun a b => ?_⟩
  · exact eq_inv_of_mul_eq_one_left (by rw [← h₁, inv_mul_cancel, e2])
  · exact eq_inv_of_mul_eq_one_left (by rw [← h₂, inv_mul_cancel, e1])

/-- For a function `β` of two labels in a commutative group that is multiplicative in each
argument and nowhere zero, the two sides of every move have the same weight. -/
theorem weight_moves (β : G → G → k) (h₁ : ∀ a b c, β (a * b) c = β a c * β b c)
    (h₂ : ∀ a b c, β a (b * c) = β a b * β a c) (hne : ∀ a b, β a b ≠ 0) (a b c : G) :
    ∀ m ∈ moves (fun a : G => a⁻¹) a b c,
      (m.1.map fun t => t.2.1.weight β).prod = (m.2.map fun t => t.2.1.weight β).prod := by
  obtain ⟨-, e3, e4⟩ := bimul_facts β h₁ h₂ hne
  intro m hm
  simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [kink, TangleLetter.weight, hne]
  · simp [TangleLetter.weight, hne]
  · simp [TangleLetter.weight, hne]
  · simp [TangleLetter.weight]
    ring
  · simp [TangleLetter.weight]
  · simp [TangleLetter.weight]
  · simp [TangleLetter.weight, e3]
  · simp [TangleLetter.weight, e4]
  · simp [TangleLetter.weight, e3]
  · simp [TangleLetter.weight, e4]
  · simp [kink, TangleLetter.weight, hne]
  · simp [kink, kinkLeft, TangleLetter.weight]
  · simp [kink, kinkLeft, TangleLetter.weight]

theorem weight_eq_of_step (β : G → G → k) (h₁ : ∀ a b c, β (a * b) c = β a c * β b c)
    (h₂ : ∀ a b c, β a (b * c) = β a b * β a c) (hne : ∀ a b, β a b ≠ 0)
    {w w' : List (List G × TangleLetter G × List G)} (h : Step (fun a : G => a⁻¹) w w') :
    (w.map fun t => t.2.1.weight β).prod = (w'.map fun t => t.2.1.weight β).prod := by
  rcases h with ⟨a, b, c, m, hm, pre, post, p, s, rfl, rfl⟩ |
    ⟨pre, post, p, m, s, g, g', rfl, rfl⟩
  · simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def]
    rw [weight_moves β h₁ h₂ hne a b c m hm]
  · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil]
    ring

/-- For a function `β` of two labels in a commutative group that is multiplicative in each
argument and nowhere zero, isotopic words have the same weight. -/
theorem weight_eq_of_isotopic (β : G → G → k) (h₁ : ∀ a b c, β (a * b) c = β a c * β b c)
    (h₂ : ∀ a b c, β a (b * c) = β a b * β a c) (hne : ∀ a b, β a b ≠ 0) {r r' : List G}
    {w w' : TangleWord (fun a : G => a⁻¹) r r'} (h : Isotopic (fun a : G => a⁻¹) w w') :
    w.weight β = w'.weight β := by
  unfold Isotopic at h
  induction h with
  | rel x y hxy => exact weight_eq_of_step β h₁ h₂ hne hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The weight of two words side by side is the product of their weights. -/
theorem weight_tensor {M : Type u} {dual : M → M} (β : M → M → k) {r₁ r₁' r₂ r₂' : List M}
    (w₁ : TangleWord dual r₁ r₁') (w₂ : TangleWord dual r₂ r₂') :
    (tensor w₁ w₂).weight β = w₁.weight β * w₂.weight β := by
  rw [tensor, TangleWord.weight_comp, TangleWord.weight_whisker, TangleWord.weight_whisker]

/-- Two words side by side have the simple tangles of the first word, beside the lower row of
the second on their right, followed by those of the second word, beside the upper row of the
first on their left. -/
theorem shape_tensor {M : Type u} {dual : M → M} {r₁ r₁' r₂ r₂' : List M}
    (w₁ : TangleWord dual r₁ r₁') (w₂ : TangleWord dual r₂ r₂') :
    shape (tensor w₁ w₂) =
      shape w₁ ++ (shape w₂).map fun t => (r₁'.length + t.1, t.2) := by
  simp [shape, tensor, TangleWord.comp, TangleWord.whisker, Function.comp_def]

theorem vecTangleMap_unit (β : G → G → k) {r r' : List G}
    (w : TangleWord (fun a : G => a⁻¹) r r') (x : G) :
    vecTangleMap β w x (Line.unit k (x = r.prod)) = w.weight β • Line.unit k (x = r'.prod) := by
  change w.weight β • Line.congr _ (Line.unit k (x = r.prod)) = _
  rw [Line.congr_unit]

end Group

/-! ### Words that are not isotopic -/

section NotIsotopic

/-- The function `(m, n) ↦ 2 ^ (m n)` of two labels in the group `ℤ`, written
multiplicatively: it is multiplicative in each argument and nowhere zero. -/
noncomputable def twoPow (a b : Multiplicative ℤ) : ℂ :=
  (2 : ℂ) ^ (Multiplicative.toAdd a * Multiplicative.toAdd b)

theorem twoPow_mul_left (a b c : Multiplicative ℤ) :
    twoPow (a * b) c = twoPow a c * twoPow b c := by
  rw [twoPow, twoPow, twoPow, toAdd_mul, add_mul, zpow_add₀ two_ne_zero]

theorem twoPow_mul_right (a b c : Multiplicative ℤ) :
    twoPow a (b * c) = twoPow a b * twoPow a c := by
  rw [twoPow, twoPow, twoPow, toAdd_mul, mul_add, zpow_add₀ two_ne_zero]

theorem twoPow_ne_zero (a b : Multiplicative ℤ) : twoPow a b ≠ 0 :=
  zpow_ne_zero _ two_ne_zero

/-- A strand with a curl is not isotopic to the strand: the moves do not change the framing. -/
theorem not_isotopic_kink :
    ¬ Isotopic (fun a : Multiplicative ℤ => a⁻¹)
      (kinkWord (fun a : Multiplicative ℤ => a⁻¹) true (Multiplicative.ofAdd 1))
      (TangleWord.nil [Multiplicative.ofAdd 1]) := by
  intro h
  have e := weight_eq_of_isotopic twoPow twoPow_mul_left twoPow_mul_right twoPow_ne_zero h
  change 1 * (twoPow (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) * (1 * 1)) = 1 at e
  rw [twoPow] at e
  norm_num at e

/-- The Hopf link is not isotopic to two unknots, one above the other. -/
theorem not_isotopic_hopfLink :
    ¬ Isotopic (fun a : Multiplicative ℤ => a⁻¹)
      (TangleWord.hopfLink (fun a : Multiplicative ℤ => a⁻¹) (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1))
      ((TangleWord.unknot (fun a : Multiplicative ℤ => a⁻¹) (Multiplicative.ofAdd 1)).comp
        (TangleWord.unknot (fun a : Multiplicative ℤ => a⁻¹) (Multiplicative.ofAdd 1))) := by
  intro h
  have e := weight_eq_of_isotopic twoPow twoPow_mul_left twoPow_mul_right twoPow_ne_zero h
  change 1 * (1 * (twoPow (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) *
    (twoPow (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) * (1 * (1 * 1))))) =
      1 * (1 * (1 * (1 * 1))) at e
  rw [twoPow] at e
  norm_num at e

end NotIsotopic

end ReducedTangleFunctorSanity

end FusionRules
