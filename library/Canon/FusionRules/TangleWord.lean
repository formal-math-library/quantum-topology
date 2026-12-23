import Mathlib.Data.List.Basic

/-!
# Words of elementary tangles with labelled ends

A ribbon tangle whose ribbons carry labels is cut by horizontal planes into simple tangles, each
of which is one elementary tangle, a crossing, a cup or a cap, beside parallel strands. Such a
presentation is a word in the elementary tangles. The labels are taken from a set with an
involution `a ↦ â`: on a row of ends every end carries a label, a crossing exchanges the labels
of its two strands, and the two ends of a cup or of a cap carry a label and its image under the
involution.

## Main definitions

* `FusionRules.TangleLetter M`: the elementary tangles with labels in `M`, with their rows of
  ends `TangleLetter.bottom` and `TangleLetter.top`.
* `FusionRules.TangleWord dual r r'`: the words of elementary tangles beside parallel strands,
  from the row `r` below to the row `r'` above, with the operations `TangleWord.comp` (one word
  above another), `TangleWord.whisker` (parallel strands on both sides) and `TangleWord.map`
  (change of labels).
* `TangleWord.unknot`, `TangleWord.hopfLink`: the unknot and the Hopf link with labelled
  components.
-/

namespace FusionRules

universe u u'

variable {M : Type u} {N : Type u'}

/-- An elementary tangle whose ends carry labels from a set `M`: one of

* `crossing a b`: two strands cross, the strand from the lower left, labelled `a`, passing over
  the strand from the lower right, labelled `b` (the crossing `X₊`);
* `crossingInv a b`: the same with the strand from the lower left passing under (`X₋`);
* `cup a`: an arc with both ends above, labelled `a` and `â` (`min`);
* `cap a`: an arc with both ends below, labelled `a` and `â` (`max`).

The four kinds are the four summands of the type. -/
def TangleLetter (M : Type u) : Type u :=
  M × M ⊕ M × M ⊕ M ⊕ M

namespace TangleLetter

/-- The crossing `X₊` of a strand labelled `a`, from the lower left, over a strand labelled
`b`. -/
@[match_pattern, reducible]
def crossing (a b : M) : TangleLetter M :=
  Sum.inl (a, b)

/-- The crossing `X₋` of a strand labelled `a`, from the lower left, under a strand labelled
`b`. -/
@[match_pattern, reducible]
def crossingInv (a b : M) : TangleLetter M :=
  Sum.inr (Sum.inl (a, b))

/-- The cup: an arc with both ends above, labelled `a` and `â`. -/
@[match_pattern, reducible]
def cup (a : M) : TangleLetter M :=
  Sum.inr (Sum.inr (Sum.inl a))

/-- The cap: an arc with both ends below, labelled `a` and `â`. -/
@[match_pattern, reducible]
def cap (a : M) : TangleLetter M :=
  Sum.inr (Sum.inr (Sum.inr a))

/-- The row of labels of the ends below of an elementary tangle, from left to right, for the
involution `a ↦ â = dual a`. -/
@[reducible]
def bottom (dual : M → M) : TangleLetter M → List M
  | crossing a b => [a, b]
  | crossingInv a b => [a, b]
  | cup _ => []
  | cap a => [a, dual a]

/-- The row of labels of the ends above of an elementary tangle, from left to right: a strand
of a crossing keeps its label. -/
@[reducible]
def top (dual : M → M) : TangleLetter M → List M
  | crossing a b => [b, a]
  | crossingInv a b => [b, a]
  | cup a => [a, dual a]
  | cap _ => []

/-- The elementary tangle with its labels changed by a map `f`. -/
def map (f : M → N) : TangleLetter M → TangleLetter N
  | crossing a b => crossing (f a) (f b)
  | crossingInv a b => crossingInv (f a) (f b)
  | cup a => cup (f a)
  | cap a => cap (f a)

theorem bottom_map {dual : M → M} {dual' : N → N} (f : M → N)
    (hf : ∀ a, f (dual a) = dual' (f a)) (g : TangleLetter M) :
    (g.map f).bottom dual' = (g.bottom dual).map f := by
  rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a
  · rfl
  · rfl
  · rfl
  · exact congrArg (fun c => [f a, c]) (hf a).symm

theorem top_map {dual : M → M} {dual' : N → N} (f : M → N)
    (hf : ∀ a, f (dual a) = dual' (f a)) (g : TangleLetter M) :
    (g.map f).top dual' = (g.top dual).map f := by
  rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a
  · rfl
  · rfl
  · exact congrArg (fun c => [f a, c]) (hf a).symm
  · rfl

end TangleLetter

/-- A list of simple tangles `(p, g, s)`, the elementary tangle `g` with the parallel strands
`p` on its left and `s` on its right, is a word from the row `r` of labels to the row `r'`: the
first simple tangle starts at `r = p ++ g.bottom ++ s`, each one starts at the row
`p ++ g.top ++ s` where the one before ends, and the last ends at `r'`; the empty list is a
word from `r` to `r`. -/
def TangleWord.IsWord (dual : M → M) :
    List (List M × TangleLetter M × List M) → List M → List M → Prop
  | [], r, r' => r = r'
  | (p, g, s) :: w, r, r' =>
    r = p ++ g.bottom dual ++ s ∧ IsWord dual w (p ++ g.top dual ++ s) r'

/-- A word of elementary tangles with labelled ends, from the row `r` of labels below to the row
`r'` above: a product of simple tangles, read from the bottom to the top, each simple tangle
`(p, g, s)` being one elementary tangle `g` with the parallel strands `p` on its left and `s`
on its right, which leads from the row `p ++ g.bottom ++ s` to the row `p ++ g.top ++ s`. -/
def TangleWord (dual : M → M) (r r' : List M) : Type u :=
  {w : List (List M × TangleLetter M × List M) // TangleWord.IsWord dual w r r'}

namespace TangleWord

variable {dual : M → M}

/-- The empty word: parallel strands with the row `r` of labels. -/
def nil (r : List M) : TangleWord dual r r :=
  ⟨[], rfl⟩

/-- The empty word between two equal rows. -/
def ofEq {r r' : List M} (h : r = r') : TangleWord dual r r' :=
  ⟨[], h⟩

/-- The simple tangle made of the elementary tangle `g` with the parallel strands `p` on its
left and `s` on its right, from a row `r = p ++ g.bottom ++ s` to a row
`r' = p ++ g.top ++ s`, followed above by the word `w`. -/
def cons (p : List M) (g : TangleLetter M) (s : List M) {r r' r'' : List M}
    (h : r = p ++ g.bottom dual ++ s) (h' : r' = p ++ g.top dual ++ s)
    (w : TangleWord dual r' r'') : TangleWord dual r r'' :=
  ⟨(p, g, s) :: w.1, h, h' ▸ w.2⟩

theorem IsWord.append {w v : List (List M × TangleLetter M × List M)} {r r' r'' : List M}
    (hw : IsWord dual w r r') (hv : IsWord dual v r' r'') : IsWord dual (w ++ v) r r'' := by
  induction w generalizing r with
  | nil => exact hw ▸ hv
  | cons t w ih => exact ⟨hw.1, ih hw.2⟩

/-- The word `w` followed above by the word `v`. -/
def comp {r r' r'' : List M} (w : TangleWord dual r r') (v : TangleWord dual r' r'') :
    TangleWord dual r r'' :=
  ⟨w.1 ++ v.1, w.2.append v.2⟩

theorem IsWord.whisker (p s : List M) {w : List (List M × TangleLetter M × List M)}
    {d c r r' : List M} (hw : IsWord dual w d c) (h : r = p ++ d ++ s) (h' : r' = p ++ c ++ s) :
    IsWord dual (w.map fun t => (p ++ t.1, t.2.1, t.2.2 ++ s)) r r' := by
  induction w generalizing d r with
  | nil => exact h.trans ((congrArg (fun d => p ++ d ++ s) hw).trans h'.symm)
  | cons t w ih =>
    exact ⟨h.trans (by rw [hw.1]; simp), ih hw.2 (by simp)⟩

/-- The word `w`, from `d` to `c`, with the parallel strands `p` on its left and `s` on its
right, as a word from a row `r = p ++ d ++ s` to a row `r' = p ++ c ++ s`. -/
def whisker (p s : List M) {d c r r' : List M} (w : TangleWord dual d c) (h : r = p ++ d ++ s)
    (h' : r' = p ++ c ++ s) : TangleWord dual r r' :=
  ⟨w.1.map fun t => (p ++ t.1, t.2.1, t.2.2 ++ s), w.2.whisker p s h h'⟩

theorem IsWord.map {dual' : N → N} (f : M → N) (hf : ∀ a, f (dual a) = dual' (f a))
    {w : List (List M × TangleLetter M × List M)} {r r' : List M} (hw : IsWord dual w r r') :
    IsWord dual' (w.map fun t => (t.1.map f, t.2.1.map f, t.2.2.map f)) (r.map f)
      (r'.map f) := by
  induction w generalizing r with
  | nil => exact congrArg (List.map f) hw
  | cons t w ih =>
    refine ⟨?_, ?_⟩
    · rw [hw.1, TangleLetter.bottom_map f hf]
      simp
    · have h := ih hw.2
      rw [TangleLetter.top_map f hf]
      simpa using h

/-- The word with its labels changed by a map `f` that commutes with the involutions. -/
def map {dual' : N → N} (f : M → N) (hf : ∀ a, f (dual a) = dual' (f a)) {r r' : List M}
    (w : TangleWord dual r r') : TangleWord dual' (r.map f) (r'.map f) :=
  ⟨w.1.map fun t => (t.1.map f, t.2.1.map f, t.2.2.map f), w.2.map f hf⟩

/-- The unknot `O_a` with the label `a`: a cup below a cap. -/
def unknot (dual : M → M) (a : M) : TangleWord dual [] [] :=
  .cons [] (.cup a) [] rfl rfl (.cons [] (.cap a) [] rfl rfl (.nil []))

/-- The Hopf link `H_{a,b}` with components labelled `a` and `b`: the closure of two strands
labelled `a` and `b` that cross twice, each time the strand from the lower left passing over the
other one. -/
def hopfLink (dual : M → M) (a b : M) : TangleWord dual [] [] :=
  .cons [] (.cup a) [] rfl rfl <|
    .cons [a] (.cup b) [dual a] rfl rfl <|
      .cons [] (.crossing a b) [dual b, dual a] rfl rfl <|
        .cons [] (.crossing b a) [dual b, dual a] rfl rfl <|
          .cons [a] (.cap b) [dual a] rfl rfl <|
            .cons [] (.cap a) [] rfl rfl (.nil [])

end TangleWord

end FusionRules
