import Canon.FusionRules.TangleWord
import Canon.Lemmas.FusionRules.TangleWeight
import Mathlib.Data.ZMod.Basic

/-!
# Tests for words of elementary tangles

* Elementary tangles: the rows of ends of a crossing, a cup and a cap, for any labels; the
  crossings exchange the two labels, the ends of a cup or a cap carry `a` and `â`.
* Words: the two rows of a word have lengths of the same parity, and with one label a word
  from `n` strands to `m` strands exists exactly when `n + m` is even; for labels in a
  commutative group with `â = -a` the two rows have the same sum; a word without cups and caps
  permutes the labels; the generator `σ_i` of the braid group is a word of one simple tangle;
  examples are the unknot and the Hopf link with labelled components.
* Operations: one word above another, parallel strands beside a word and a change of labels
  keep the simple tangles of the words, in their order.
* What fails: there is no word from one strand to none, and no word from `[1]` to `[2]` for
  the labels `ℤ/3` with `â = -a`.
-/

namespace FusionRules

namespace TangleWordSanity

universe u u'

variable {M : Type u} {dual : M → M}

/-! ### Elementary tangles -/

/-- The rows of the elementary tangles: a crossing leads from `(a, b)` to `(b, a)`, a cup from
the empty row to `(a, â)`, a cap from `(a, â)` to the empty row. -/
theorem rows_letter (a b : M) :
    ((TangleLetter.crossing a b).bottom dual = [a, b] ∧
        (TangleLetter.crossing a b).top dual = [b, a]) ∧
      ((TangleLetter.crossingInv a b).bottom dual = [a, b] ∧
        (TangleLetter.crossingInv a b).top dual = [b, a]) ∧
      ((TangleLetter.cup a).bottom dual = [] ∧ (TangleLetter.cup a).top dual = [a, dual a]) ∧
      (TangleLetter.cap a).bottom dual = [a, dual a] ∧ (TangleLetter.cap a).top dual = [] :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- An elementary tangle is one of the crossings `X₊` and `X₋`, a cup or a cap. -/
theorem letter_cases (g : TangleLetter M) :
    (∃ a b, g = .crossing a b) ∨ (∃ a b, g = .crossingInv a b) ∨ (∃ a, g = .cup a) ∨
      ∃ a, g = .cap a := by
  rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a
  · exact Or.inl ⟨a, b, rfl⟩
  · exact Or.inr (Or.inl ⟨a, b, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))

/-- A crossing has two ends below and two above, a cup none below and two above, a cap two below
and none above. -/
theorem length_letter (g : TangleLetter M) :
    ((g.bottom dual).length = 2 ∧ (g.top dual).length = 2) ∨
      ((g.bottom dual).length = 0 ∧ (g.top dual).length = 2) ∨
        ((g.bottom dual).length = 2 ∧ (g.top dual).length = 0) := by
  rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- The crossings `X₊` and `X₋` with the same labels are two elementary tangles. -/
theorem crossing_ne_crossingInv (a b : M) :
    TangleLetter.crossing a b ≠ TangleLetter.crossingInv a b := by
  intro h
  cases h

/-- The elementary tangle keeps its kind when the labels are changed: a crossing of strands
labelled `a` and `b` becomes one of strands labelled `f a` and `f b`. -/
theorem map_crossing {N : Type u'} (f : M → N) (a b : M) :
    (TangleLetter.crossing a b).map f = TangleLetter.crossing (f a) (f b) ∧
      (TangleLetter.crossingInv a b).map f = TangleLetter.crossingInv (f a) (f b) ∧
      (TangleLetter.cup a).map f = TangleLetter.cup (f a) ∧
      (TangleLetter.cap a).map f = TangleLetter.cap (f a) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Words -/

/-- The number of simple tangles of a word. -/
def length {r r' : List M} (w : TangleWord dual r r') : ℕ :=
  w.1.length

/-- The places of the simple tangles of a word, from the lowest: the number of parallel strands
on the left of the elementary tangle, and its number of ends below and above. -/
def shape {r r' : List M} (w : TangleWord dual r r') : List (ℕ × ℕ × ℕ) :=
  w.1.map fun t => (t.1.length, (t.2.1.bottom dual).length, (t.2.1.top dual).length)

/-- `1` for a crossing `X₊`, `-1` for a crossing `X₋`, and `0` for a cup and a cap. -/
def letterWrithe : TangleLetter M → ℤ
  | .crossing _ _ => 1
  | .crossingInv _ _ => -1
  | .cup _ => 0
  | .cap _ => 0

/-- The number of crossings `X₊` minus the number of crossings `X₋` of a word. -/
def writhe {r r' : List M} (w : TangleWord dual r r') : ℤ :=
  (w.1.map fun t => letterWrithe t.2.1).sum

/-- A word without cups and caps: a braid word. -/
def IsBraid {r r' : List M} (w : TangleWord dual r r') : Prop :=
  ∀ t ∈ w.1, (t.2.1.bottom dual).length = 2 ∧ (t.2.1.top dual).length = 2

/-- The empty word has no simple tangle. -/
theorem shape_nil (r : List M) : shape (TangleWord.nil r : TangleWord dual r r) = [] :=
  rfl

/-- The lowest simple tangle of the word `cons p g s h h' w` is `g` with `p` on its left. -/
theorem shape_cons (p : List M) (g : TangleLetter M) (s : List M) {r r' r'' : List M}
    (h : r = p ++ g.bottom dual ++ s) (h' : r' = p ++ g.top dual ++ s)
    (w : TangleWord dual r' r'') :
    shape (TangleWord.cons p g s h h' w) =
      (p.length, (g.bottom dual).length, (g.top dual).length) :: shape w :=
  rfl

/-- The two rows of a word have lengths of the same parity. -/
theorem length_mod_two {r r' : List M} (w : TangleWord dual r r') :
    r.length % 2 = r'.length % 2 := by
  induction w using TangleWord.induction_on with
  | nil r => rfl
  | cons p g s h h' w ih =>
    rw [← ih, h, h']
    rcases length_letter (dual := dual) g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [List.length_append, h1, h2] <;> omega

/-- For labels in a commutative group with `â = -a`, the two rows of a word have the same
sum: a crossing exchanges two labels, and the labels of the ends of a cup or a cap cancel. -/
theorem sum_eq {A : Type u} [AddCommGroup A] {r r' : List A}
    (w : TangleWord (fun a : A => -a) r r') : r.sum = r'.sum := by
  induction w using TangleWord.induction_on with
  | nil r => rfl
  | cons p g s h h' w ih =>
    rw [← ih, h, h']
    rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a
    · simp [TangleLetter.bottom, TangleLetter.top, add_left_comm]
    · simp [TangleLetter.bottom, TangleLetter.top, add_left_comm]
    · simp [TangleLetter.bottom, TangleLetter.top]
    · simp [TangleLetter.bottom, TangleLetter.top]

/-- A word without cups and caps permutes the labels. -/
theorem perm_of_isBraid {r r' : List M} (w : TangleWord dual r r') (hw : IsBraid w) :
    r.Perm r' := by
  induction w using TangleWord.induction_on with
  | nil r => exact List.Perm.refl _
  | cons p g s h h' w ih =>
    have hg := hw (p, g, s) List.mem_cons_self
    refine List.Perm.trans ?_ (ih fun t ht => hw t (List.mem_cons_of_mem _ ht))
    rw [h, h']
    rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a
    · exact List.Perm.append_right s (List.Perm.append_left p (List.Perm.swap b a []))
    · exact List.Perm.append_right s (List.Perm.append_left p (List.Perm.swap b a []))
    · exact absurd hg.1 (by simp [TangleLetter.bottom])
    · exact absurd hg.2 (by simp [TangleLetter.top])

/-- There is no word from one strand to none. -/
theorem isEmpty_word_single_nil (a : M) : IsEmpty (TangleWord dual [a] []) :=
  ⟨fun w => absurd (length_mod_two w) (by simp)⟩

/-- For the labels `ℤ/3` with `â = -a` there is no word from the row `(1)` to the row `(2)`:
a strand keeps its label. -/
theorem isEmpty_word_zmod_three : IsEmpty (TangleWord (fun a : ZMod 3 => -a) [1] [2]) :=
  ⟨fun w => absurd (sum_eq w) (by decide)⟩

/-- The generator `σ_i` of the braid group on `i + 2 + j` strands, here with labelled strands,
is a word of one simple tangle, `id^{⊗i} ⊗ X₊ ⊗ id^{⊗j}`. -/
theorem exists_generator (p s : List M) (a b : M) :
    ∃ w : TangleWord dual (p ++ [a, b] ++ s) (p ++ [b, a] ++ s),
      IsBraid w ∧ shape w = [(p.length, 2, 2)] ∧ writhe w = 1 :=
  ⟨.cons p (.crossing a b) s rfl rfl (.nil _), by simp [IsBraid, TangleWord.cons,
    TangleWord.nil, TangleLetter.bottom, TangleLetter.top], rfl, rfl⟩

/-- With one label a word from `n` strands to `m` strands exists exactly when `n` and `m` have
the same parity. -/
theorem nonempty_word_unit_iff (n m : ℕ) :
    Nonempty (TangleWord (id : Unit → Unit) (List.replicate n ()) (List.replicate m ())) ↔
      n % 2 = m % 2 := by
  constructor
  · rintro ⟨w⟩
    simpa using length_mod_two w
  · have up : ∀ k n : ℕ, Nonempty (TangleWord (id : Unit → Unit) (List.replicate n ())
        (List.replicate (n + 2 * k) ())) := by
      intro k
      induction k with
      | zero => exact fun n => ⟨.nil _⟩
      | succ k ih =>
        intro n
        obtain ⟨w⟩ := ih (n + 2)
        rw [show n + 2 * (k + 1) = n + 2 + 2 * k by omega]
        exact ⟨.cons (List.replicate n ()) (.cup ()) [] (by simp [TangleLetter.bottom])
          (by simp [TangleLetter.top, List.replicate_add]) w⟩
    have down : ∀ k n : ℕ, Nonempty (TangleWord (id : Unit → Unit)
        (List.replicate (n + 2 * k) ()) (List.replicate n ())) := by
      intro k
      induction k with
      | zero => exact fun n => ⟨.nil _⟩
      | succ k ih =>
        intro n
        obtain ⟨w⟩ := ih n
        rw [show n + 2 * (k + 1) = n + 2 * k + 2 by omega]
        exact ⟨.cons (List.replicate (n + 2 * k) ()) (.cap ()) []
          (by rw [List.replicate_add, List.append_nil]; rfl) (by simp [TangleLetter.top]) w⟩
    intro h
    rcases le_total n m with hnm | hnm
    · obtain ⟨k, rfl⟩ : ∃ k, m = n + 2 * k := ⟨(m - n) / 2, by omega⟩
      exact up k n
    · obtain ⟨k, rfl⟩ : ∃ k, n = m + 2 * k := ⟨(n - m) / 2, by omega⟩
      exact down k m

/-- Parallel strands may be put on both sides of a word. -/
theorem nonempty_word_append (p s : List M) {r r' : List M}
    (h : Nonempty (TangleWord dual r r')) :
    Nonempty (TangleWord dual (p ++ r ++ s) (p ++ r' ++ s)) :=
  h.map fun w => w.whisker p s rfl rfl

/-! ### Examples -/

/-- The unknot is a word of two simple tangles, a cup and a cap, without crossings. -/
theorem shape_unknot (a : M) :
    shape (TangleWord.unknot dual a) = [(0, 0, 2), (0, 2, 0)] ∧
      writhe (TangleWord.unknot dual a) = 0 :=
  ⟨rfl, rfl⟩

/-- The Hopf link is a word of six simple tangles, two nested cups, two crossings `X₊` of the
two strands on the left, and two nested caps. -/
theorem shape_hopfLink (a b : M) :
    shape (TangleWord.hopfLink dual a b) =
        [(0, 0, 2), (1, 0, 2), (0, 2, 2), (0, 2, 2), (1, 2, 0), (0, 2, 0)] ∧
      writhe (TangleWord.hopfLink dual a b) = 2 :=
  ⟨rfl, rfl⟩

/-! ### Operations -/

/-- The empty word between equal rows has no simple tangle. -/
theorem shape_ofEq {r r' : List M} (h : r = r') :
    shape (TangleWord.ofEq h : TangleWord dual r r') = [] ∧
      writhe (TangleWord.ofEq h : TangleWord dual r r') = 0 :=
  ⟨rfl, rfl⟩

/-- The simple tangles of `w` followed above by `v` are those of `w`, then those of `v`, and
the crossings of the two words are counted together. -/
theorem shape_comp {r r' r'' : List M} (w : TangleWord dual r r') (v : TangleWord dual r' r'') :
    shape (w.comp v) = shape w ++ shape v ∧ writhe (w.comp v) = writhe w + writhe v :=
  ⟨List.map_append, by
    change ((w.1 ++ v.1).map _).sum = _
    rw [List.map_append, List.sum_append]
    rfl⟩

/-- The empty word is a unit on both sides for putting one word above another, and this
operation is associative. -/
theorem comp_assoc {r₁ r₂ r₃ r₄ : List M} (w : TangleWord dual r₁ r₂)
    (v : TangleWord dual r₂ r₃) (t : TangleWord dual r₃ r₄) :
    (TangleWord.nil r₁).comp w = w ∧ w.comp (TangleWord.nil r₂) = w ∧
      (w.comp v).comp t = w.comp (v.comp t) :=
  ⟨rfl, Subtype.ext (List.append_nil _), Subtype.ext (List.append_assoc _ _ _)⟩

/-- Parallel strands `p` on the left and `s` on the right of a word move every simple tangle
to the right by the length of `p`, and keep the crossings. -/
theorem shape_whisker (p s : List M) {d c r r' : List M} (w : TangleWord dual d c)
    (h : r = p ++ d ++ s) (h' : r' = p ++ c ++ s) :
    shape (w.whisker p s h h') = (shape w).map (fun t => (p.length + t.1, t.2)) ∧
      writhe (w.whisker p s h h') = writhe w := by
  refine ⟨?_, ?_⟩
  · change (w.1.map _).map _ = (w.1.map _).map _
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun t _ => by simp
  · change ((w.1.map _).map _).sum = _
    rw [List.map_map]
    rfl

/-- A change of labels keeps the places of the simple tangles and the crossings. -/
theorem shape_map {N : Type u'} {dual' : N → N} (f : M → N) (hf : ∀ a, f (dual a) = dual' (f a))
    {r r' : List M} (w : TangleWord dual r r') :
    shape (w.map f hf) = shape w ∧ writhe (w.map f hf) = writhe w := by
  refine ⟨?_, ?_⟩
  · change (w.1.map _).map _ = w.1.map _
    rw [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp [TangleLetter.bottom_map f hf, TangleLetter.top_map f hf]
  · change ((w.1.map _).map _).sum = (w.1.map _).sum
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rcases t with ⟨p, ⟨a, b⟩ | ⟨a, b⟩ | a | a, s⟩ <;> rfl

end TangleWordSanity

end FusionRules
