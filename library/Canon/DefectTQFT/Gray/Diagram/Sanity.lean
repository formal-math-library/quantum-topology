/-
Tests of words of surface labels and sequences of lines.
-/
import Canon.DefectTQFT.Gray.Diagram
import Canon.DefectTQFT.Gray.Diagram.Witnesses.Book
import Canon.Lemmas.DefectTQFT.Gray.NoSurfaces
import Canon.Lemmas.RefinedNotions.LineHalfTurns
import Mathlib.Combinatorics.Quiver.Symmetric

/-!
A wall between two phases with a line on it, and three surface labels in one phase meeting at a
line with a cyclic order.
-/

namespace DefectTQFT.GrayDiagramSanity

open CategoryTheory

/-- Two phases, one surface label from `false` to `true`, a line inside the surface and a line in
the phase `true` meeting no surface. -/
def wallData : DefectData₃.{0} where
  D3 := Bool
  D2 := Unit
  D1 := Bool
  source _ := false
  target _ := true
  fold X := if X then .inr ↑[((), (1 : ℤˣ)), ((), -1)] else .inl true
  fold_chain := by
    intro X c h
    cases X
    · simp at h
    · obtain rfl : (↑[((), (1 : ℤˣ)), ((), -1)] : Cycle (Unit × ℤˣ)) = c := by simpa using h
      exact ⟨by decide, by simp [DefectData₃.signedEnd, List.isChain_cons_cons]⟩

/-- One phase, three surface labels, one line met by them in the order `0`, `1`, `2`. -/
def cyclicData : DefectData₃.{0} where
  D3 := Unit
  D2 := Fin 3
  D1 := Unit
  source _ := ()
  target _ := ()
  fold _ := .inr ↑[((0 : Fin 3), (1 : ℤˣ)), (1, 1), (2, 1)]
  fold_chain := by
    intro X c h
    obtain rfl : (↑[((0 : Fin 3), (1 : ℤˣ)), (1, 1), (2, 1)] : Cycle (Fin 3 × ℤˣ)) = c := by
      simpa using h
    exact ⟨by decide, by simp [DefectData₃.signedEnd, List.isChain_cons_cons]⟩

/-- The three surface labels. -/
abbrev s₀ : cyclicData.D2 := (0 : Fin 3)
/-- The second surface label. -/
abbrev s₁ : cyclicData.D2 := (1 : Fin 3)
/-- The third surface label. -/
abbrev s₂ : cyclicData.D2 := (2 : Fin 3)

/-- The wall as a word from `false` to `true`. -/
def wall : SurfaceWord wallData false true := ⟨[((), 1)], rfl, rfl⟩

/-- A positively oriented surface leads from its source to its target, and not the other way. -/
theorem chain_positive :
    IsChainFrom wallData false [((), 1)] true ∧ ¬IsChainFrom wallData true [((), 1)] false :=
  ⟨⟨rfl, rfl⟩, fun h => by simpa [DefectData₃.signedEnd, wallData] using h.1⟩

/-- Two copies of the wall with the same orientation cannot be stacked. -/
theorem chain_not_doubled (b : Bool) : ¬IsChainFrom wallData false [((), 1), ((), 1)] b :=
  fun h => by simpa [DefectData₃.signedEnd, wallData] using h.2.1

/-- Reversal flips the orientation of a single wall. -/
theorem reverse_wall : wall.reverse.letters = [((), -1)] := rfl

/-- Reversal reads a word backwards. -/
theorem reverse_two :
    (⟨[(s₀, 1), (s₁, -1)], rfl, rfl, rfl⟩ : SurfaceWord cyclicData () ()).reverse.letters
    = [(s₁, 1), (s₀, -1)] := by
  simp [SurfaceWord.reverse]

/-- Fusion lists the first word first, so it is not commutative. -/
theorem comp_letters :
    ((⟨[(s₀, 1)], rfl, rfl⟩ : SurfaceWord cyclicData () ()).comp ⟨[(s₁, 1)], rfl, rfl⟩).letters =
      [(s₀, 1), (s₁, 1)] ∧
    (⟨[(s₀, 1)], rfl, rfl⟩ : SurfaceWord cyclicData () ()).comp ⟨[(s₁, 1)], rfl, rfl⟩ ≠
      SurfaceWord.comp ⟨[(s₁, 1)], rfl, rfl⟩ ⟨[(s₀, 1)], rfl, rfl⟩ :=
  ⟨rfl, fun h => by
    have := (List.cons.inj (congrArg SurfaceWord.letters h)).1
    exact absurd (congrArg Prod.fst this) (by decide : ¬((0 : Fin 3) = 1))⟩

/-- The line inside the wall separates the wall from itself. -/
def wallLine : LineLabel wall wall := ⟨true, 1, rfl⟩

/-- Two pieces of the wall, the first pointing backwards, in the phase `true`. -/
def pairWord : SurfaceWord wallData true true := ⟨[((), -1), ((), 1)], rfl, rfl, rfl⟩

/-- The downward line on which the two pieces end in the phase `true`. -/
def pairEnd : LineLabel pairWord (SurfaceWord.id (D := wallData) true) :=
  ⟨true, -1, (by simp [SurfaceWord.around, SurfaceWord.comp, SurfaceWord.reverse, pairWord,
    SurfaceWord.id, wallData]; exact congrArg Sum.inr (Cycle.coe_eq_coe.2 ⟨1, rfl⟩))⟩

/-- The line that meets no surface lies alone in the phase `true`, with either orientation, and no
line lies alone in the phase `false`. -/
theorem bulk_line :
    (∀ ε : ℤˣ, ∃ l : LineLabel (SurfaceWord.id (D := wallData) true)
      (SurfaceWord.id (D := wallData) true), l.label = false ∧ l.sign = ε) ∧
      IsEmpty (LineLabel (SurfaceWord.id (D := wallData) false)
        (SurfaceWord.id (D := wallData) false)) := by
  refine ⟨fun ε => ⟨⟨false, ε, (ite_self _).symm⟩, rfl, rfl⟩, ⟨fun l => ?_⟩⟩
  obtain ⟨X, ε, h⟩ := l
  replace h : wallData.fold X = .inl false := h.trans (ite_self _)
  cases X <;> simp [wallData] at h

/-- The surfaces `0`, `1` in front of a line whose other side carries `2` reversed. -/
def front : SurfaceWord cyclicData () () := ⟨[(s₀, 1), (s₁, 1)], rfl, rfl, rfl⟩

/-- The surface `2`, reversed. -/
def back : SurfaceWord cyclicData () () := ⟨[(s₂, -1)], rfl, rfl⟩

/-- With `0`, `1` as source the line must point upwards, as its positive loop then meets
`0`, `1`, `2`. -/
theorem sign_eq_one (l : LineLabel front back) : l.sign = 1 := by
  obtain ⟨X, ε, h⟩ := l
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · exfalso
    simp [SurfaceWord.around, SurfaceWord.comp, SurfaceWord.reverse, front, back, cyclicData] at h
    revert h
    decide

/-- The upward line from `0`, `1` to `2` reversed exists. -/
def cyclicLine : LineLabel front back := ⟨(), 1, rfl⟩

/-- The line met by `0`, `1`, `2` in this order is a vertex from `2` reversed to `0`, `1`, and there
is none in the other direction. -/
theorem vertex_direction : Nonempty (LineVertex back front) ∧ IsEmpty (LineVertex front back) := by
  refine ⟨⟨⟨(), rfl⟩⟩, ⟨fun v => ?_⟩⟩
  have h := sign_eq_one ⟨v.label, -1, v.fold_eq.trans (if_neg (by decide : ¬(-1 : ℤˣ) = 1)).symm⟩
  exact absurd h (by decide : ¬(-1 : ℤˣ) = 1)

/-- The line that meets no surface is the only vertex between empty words in the phase `true`, and
the phase `false` has none. -/
theorem vertex_in_bulk :
    (∃ v : LineVertex (SurfaceWord.id (D := wallData) true) (SurfaceWord.id (D := wallData) true),
      v.label = false ∧ ∀ w, w = v) ∧
      IsEmpty (LineVertex (SurfaceWord.id (D := wallData) false)
        (SurfaceWord.id (D := wallData) false)) := by
  refine ⟨⟨⟨false, rfl⟩, rfl, ?_⟩, ⟨?_⟩⟩ <;> rintro ⟨X, h⟩ <;> cases X
  · rfl
  · exact absurd h Sum.inr_ne_inl
  · exact absurd (Sum.inl_injective h) (by decide)
  · exact absurd h Sum.inr_ne_inl

/-- A step of the line inside the wall, with nothing beside it. -/
def wallStep : Step LineLabel wall wall :=
  ⟨false, true, SurfaceWord.id (D := wallData) false, wall, wall,
    SurfaceWord.id (D := wallData) true, wallLine, rfl, rfl⟩

/-- A step of the two pieces ending on their line. -/
def pairStep : Step LineLabel pairWord (SurfaceWord.id (D := wallData) true) :=
  ⟨true, true, SurfaceWord.id (D := wallData) true, pairWord, SurfaceWord.id (D := wallData) true,
    SurfaceWord.id (D := wallData) true, pairEnd, rfl, rfl⟩

/-- The line on the wall is not the empty 2-morphism, and doubling it gives a third one. -/
theorem stepSequence_distinct :
    ∃ X Y W : StepSequence LineLabel wall wall, X ≠ Y ∧ Y ≠ W ∧ X ≠ W :=
  ⟨.nil, .single wallStep, (StepSequence.single wallStep).comp (.single wallStep),
    fun h => by simpa [StepSequence.gens, StepSequence.single] using congrArg StepSequence.gens h,
    fun h => by
      simpa [StepSequence.gens, StepSequence.single, StepSequence.comp] using
        congrArg (fun X => (StepSequence.gens X).length) h,
    fun h => by
      simpa [StepSequence.gens, StepSequence.single, StepSequence.comp] using
        congrArg (fun X => (StepSequence.gens X).length) h⟩

/-- A step may replace its block by another one: the cyclic line joins two different words. -/
theorem step_changes_word :
    ∃ f g : SurfaceWord cyclicData () (), Nonempty (Step LineLabel f g) ∧ f.letters ≠ g.letters :=
  ⟨front, back, ⟨⟨(), (), SurfaceWord.id (D := cyclicData) (), front, back,
      SurfaceWord.id (D := cyclicData) (), cyclicLine, rfl, rfl⟩⟩,
    fun h => absurd (congrArg List.length h) (by simp [front, back])⟩

variable {D : DefectData₃.{0}} {a b c : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type}

/-- The composite lists the steps of the first sequence first. -/
theorem gens_comp {f g h : SurfaceWord D a b} (X : StepSequence G f g) (Y : StepSequence G g h) :
    (X.comp Y).gens = X.gens ++ Y.gens := by
  induction Y with
  | nil => simp [StepSequence.comp, StepSequence.gens]
  | cons p s ih => simp [StepSequence.comp, StepSequence.gens, ih]

/-- Surfaces added at the right do not change the generators. -/
theorem gens_whiskerRight {f g : SurfaceWord D a b} (X : StepSequence G f g)
    (e : SurfaceWord D b c) : (X.whiskerRight e).gens = X.gens := by
  induction X with
  | nil => rfl
  | cons p s ih => simp [StepSequence.whiskerRight, StepSequence.gens, Step.whiskerRight, ih]

/-- Surfaces added at the left do not change the generators. -/
theorem gens_whiskerLeft (e : SurfaceWord D a b) {f g : SurfaceWord D b c}
    (X : StepSequence G f g) : (X.whiskerLeft e).gens = X.gens := by
  induction X with
  | nil => rfl
  | cons p s ih => simp [StepSequence.whiskerLeft, StepSequence.gens, Step.whiskerLeft, ih]

/-- In the Gray product the lines of the first factor come first. -/
theorem gens_box {f f' : SurfaceWord D a b} {g g' : SurfaceWord D b c} (X : StepSequence G f f')
    (Y : StepSequence G g g') : (X.box Y).gens = X.gens ++ Y.gens := by
  rw [StepSequence.box, gens_comp, gens_whiskerRight, gens_whiskerLeft]

/-- The lines of a sequence all point down, so they are vertices of the printed generating set. -/
def PointsDown {f g : SurfaceWord D a b} (X : StepSequence LineLabel f g) : Prop :=
  ∀ t ∈ X.gens, t.2.2.2.sign = -1

/-- The sequences over the printed generating set contain the identities, and a composite or a Gray
product is one exactly when both factors are. So they form the narrower version of the construction,
in which no line points up. -/
theorem pointsDown_closed {f f' f'' : SurfaceWord D a b} {g g' : SurfaceWord D b c}
    (X : StepSequence LineLabel f f') (X' : StepSequence LineLabel f' f'')
    (Y : StepSequence LineLabel g g') :
    PointsDown (.nil : StepSequence LineLabel f f) ∧
      (PointsDown (X.comp X') ↔ PointsDown X ∧ PointsDown X') ∧
      (PointsDown (X.box Y) ↔ PointsDown X ∧ PointsDown Y) := by
  refine ⟨fun t ht => absurd ht List.not_mem_nil, ?_, ?_⟩
  · simp only [PointsDown, gens_comp, List.forall_mem_append]
  · simp only [PointsDown, gens_box, List.forall_mem_append]

/-- Surfaces added at the right stay there along a composite. -/
theorem whiskerRight_comp {f g : SurfaceWord D a b} (X : StepSequence G f g)
    (e : SurfaceWord D b c) : ∀ {h : SurfaceWord D a b} (Y : StepSequence G g h),
    (X.comp Y).whiskerRight e = (X.whiskerRight e).comp (Y.whiskerRight e)
  | _, .nil => rfl
  | _, .cons p _ => congrArg (StepSequence.cons · _) (whiskerRight_comp X e p)

/-- Surfaces added at the left stay there along a composite. -/
theorem whiskerLeft_comp (e : SurfaceWord D a b) {f g : SurfaceWord D b c}
    (X : StepSequence G f g) : ∀ {h : SurfaceWord D b c} (Y : StepSequence G g h),
    (X.comp Y).whiskerLeft e = (X.whiskerLeft e).comp (Y.whiskerLeft e)
  | _, .nil => rfl
  | _, .cons p _ => congrArg (StepSequence.cons · _) (whiskerLeft_comp e X p)

/-- The Gray product with an identity 2-morphism is a strict 2-functor: it keeps identities and
composites, and the product of any two sequences is taken apart into such products. -/
theorem box_functorial {f f' f'' : SurfaceWord D a b} {g g' g'' : SurfaceWord D b c}
    (X : StepSequence G f f') (X' : StepSequence G f' f'') (Y : StepSequence G g g')
    (Y' : StepSequence G g' g'') :
    (StepSequence.nil (G := G) (f := f)).box (StepSequence.nil (f := g)) = .nil ∧
      (X.comp X').box Y = (X.box (StepSequence.nil (f := g))).comp (X'.box Y) ∧
      X.box (Y.comp Y') = (X.box Y).comp ((StepSequence.nil (f := f')).box Y') := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [StepSequence.box, whiskerRight_comp, StepSequence.comp_assoc]
    rfl
  · rw [StepSequence.box, whiskerLeft_comp, ← StepSequence.comp_assoc]
    exact congrArg _ (StepSequence.nil_comp _).symm

/-- The generators of a sequence in order, each with the surfaces before and after it. -/
def placed {f : SurfaceWord D a b} : ∀ {g : SurfaceWord D a b}, StepSequence G f g →
    List (Σ p : D.D3 × D.D3, (SurfaceWord D a p.1 × SurfaceWord D p.2 b) ×
      Σ A A' : SurfaceWord D p.1 p.2, G A A')
  | _, .nil => []
  | _, .cons p s => placed p ++ [⟨(s.start, s.finish), (s.left, s.right), s.src, s.tgt, s.gen⟩]

/-- A sequence is known from its first word and its generators in their places. -/
theorem eq_of_placed {f : SurfaceWord D a b} : ∀ {g : SurfaceWord D a b} (X : StepSequence G f g)
    {g' : SurfaceWord D a b} (X' : StepSequence G f g'), placed X = placed X' → g = g' ∧ HEq X X'
  | _, .nil, _, .nil, _ => ⟨rfl, .rfl⟩
  | _, .nil, _, .cons _ _, h | _, .cons _ _, _, .nil, h => by simp [placed] at h
  | _, .cons p s, _, .cons p' s', h => by
    obtain ⟨h, hs⟩ := List.append_inj' h rfl
    obtain ⟨rfl, hp⟩ := eq_of_placed p p' h
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := s
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := s'
    cases hs
    cases hp
    exact ⟨rfl, .rfl⟩

/-- Sequences with equal first words and the same generators in the same places are equal. -/
theorem heq_of_placed {f f' g g' : SurfaceWord D a b} (hf : f = f') (X : StepSequence G f g)
    (X' : StepSequence G f' g') (h : placed X = placed X') : HEq X X' := by
  subst hf
  exact (eq_of_placed X X' h).2

/-- The generators of a composite are those of the first sequence and then those of the second. -/
theorem placed_comp {f g h : SurfaceWord D a b} (X : StepSequence G f g) (Y : StepSequence G g h) :
    placed (X.comp Y) = placed X ++ placed Y := by
  induction Y with
  | nil => simp [StepSequence.comp, placed]
  | cons p s ih => simp [StepSequence.comp, placed, ih]

/-- Surfaces added at the right lie after each generator. -/
theorem placed_whiskerRight {f g : SurfaceWord D a b} (X : StepSequence G f g)
    (e : SurfaceWord D b c) :
    placed (X.whiskerRight e) =
      (placed X).map fun t => ⟨t.1, (t.2.1.1, t.2.1.2.comp e), t.2.2⟩ := by
  induction X with
  | nil => rfl
  | cons p s ih => simp [StepSequence.whiskerRight, placed, Step.whiskerRight, ih]

/-- Surfaces added at the left lie before each generator. -/
theorem placed_whiskerLeft (e : SurfaceWord D a b) {f g : SurfaceWord D b c}
    (X : StepSequence G f g) :
    placed (X.whiskerLeft e) = (placed X).map fun t => ⟨t.1, (e.comp t.2.1.1, t.2.1.2), t.2.2⟩ := by
  induction X with
  | nil => rfl
  | cons p s ih => simp [StepSequence.whiskerLeft, placed, Step.whiskerLeft, ih]

/-- In the Gray product the first factor lies next to the unchanged second word, and the second
factor next to the changed first word. -/
theorem placed_box {f f' : SurfaceWord D a b} {g g' : SurfaceWord D b c} (X : StepSequence G f f')
    (Y : StepSequence G g g') : placed (X.box Y) =
      ((placed X).map fun t => ⟨t.1, (t.2.1.1, t.2.1.2.comp g), t.2.2⟩) ++
        (placed Y).map fun t => ⟨t.1, (f'.comp t.2.1.1, t.2.1.2), t.2.2⟩ := by
  rw [StepSequence.box, placed_comp, placed_whiskerRight, placed_whiskerLeft]

/-- The Gray product is strictly associative, and the empty sequence between empty words is its
unit: the sequences are equal, along the equality of the words. -/
theorem box_strict {d : D.D3} {f f' : SurfaceWord D a b} {g g' : SurfaceWord D b c}
    {h h' : SurfaceWord D c d} (X : StepSequence G f f') (Y : StepSequence G g g')
    (W : StepSequence G h h') :
    HEq ((X.box Y).box W) (X.box (Y.box W)) ∧
      HEq ((StepSequence.nil (G := G) (f := .id a)).box X) X ∧
        HEq (X.box (StepSequence.nil (G := G) (f := .id b))) X := by
  refine ⟨heq_of_placed (SurfaceWord.comp_assoc _ _ _) _ _ ?_, heq_of_placed rfl _ _ ?_,
    heq_of_placed (SurfaceWord.comp_id _) _ _ ?_⟩
  · simp [placed_box, Function.comp_def, SurfaceWord.comp_assoc]
  · exact (placed_box _ _).trans (by simp [placed, SurfaceWord.id_comp])
  · simp [placed_box, placed, SurfaceWord.comp_id]

/-- Whiskering keeps the new surfaces outside. -/
theorem whisker_sides {f g : SurfaceWord D b c} (s : Step G f g) (e : SurfaceWord D a b)
    (e' : SurfaceWord D c a) :
    (s.whiskerLeft e).left.letters = e.letters ++ s.left.letters ∧
      (s.whiskerRight e').right.letters = s.right.letters ++ e'.letters :=
  ⟨rfl, rfl⟩

/-- Fusion of words is strictly associative, with the empty words as units. -/
theorem fusion_strict (f : SurfaceWord D a b) (g : SurfaceWord D b c) {d : D.D3}
    (h : SurfaceWord D c d) : (f.comp g).comp h = f.comp (g.comp h) ∧
      (SurfaceWord.id a).comp f = f ∧ f.comp (SurfaceWord.id b) = f :=
  ⟨SurfaceWord.ext' (List.append_assoc _ _ _), SurfaceWord.ext' rfl,
    SurfaceWord.ext' (List.append_nil _)⟩

/-- No surface is lost when words are fused, so equal neighbours stay two surfaces. -/
theorem length_comp (f : SurfaceWord D a b) (g : SurfaceWord D b c) :
    (f.comp g).letters.length = f.letters.length + g.letters.length :=
  List.length_append

/-- Reversal is an involution that reverses fusion and fixes the empty words. -/
theorem reverse_involution (f : SurfaceWord D a b) (g : SurfaceWord D b c) :
    f.reverse.reverse = f ∧ (f.comp g).reverse = g.reverse.comp f.reverse ∧
      (SurfaceWord.id a).reverse = SurfaceWord.id a :=
  ⟨SurfaceWord.ext' (by simp [SurfaceWord.reverse, List.map_reverse, Function.comp_def]),
    SurfaceWord.ext' (by simp [SurfaceWord.reverse, SurfaceWord.comp]), SurfaceWord.ext' rfl⟩

/-- Composition of sequences is strictly associative, with the empty sequences as units. -/
theorem comp_strict {f g h i : SurfaceWord D a b} (X : StepSequence G f g)
    (Y : StepSequence G g h) (W : StepSequence G h i) :
    (X.comp Y).comp W = X.comp (Y.comp W) ∧ StepSequence.nil.comp X = X ∧
      X.comp StepSequence.nil = X :=
  ⟨StepSequence.comp_assoc X Y W, StepSequence.nil_comp X, rfl⟩

/-- The two orders of the lines on the wall and behind it are different 2-morphisms: lines do not
pass each other. -/
theorem interchange_fails :
    ((StepSequence.single wallStep).box (StepSequence.single pairStep)).gens.map
        (fun t => t.2.2.2.sign) = [1, -1] ∧
      ((StepSequence.single pairStep).whiskerLeft wall |>.comp
          ((StepSequence.single wallStep).whiskerRight
            (SurfaceWord.id (D := wallData) true))).gens.map
        (fun t => t.2.2.2.sign) = [-1, 1] :=
  ⟨rfl, rfl⟩

/-- The family that keeps its block. -/
abbrev Keep : ∀ {c d : cyclicData.D3},
    SurfaceWord cyclicData c d → SurfaceWord cyclicData c d → Type :=
  fun A A' => PLift (A = A')

/-- The surfaces beside the changed block are the same before and after a step: a step that keeps
its block cannot turn the surface `0` into the surface `1`. -/
theorem step_keeps_context :
    IsEmpty (Step Keep (⟨[(s₀, 1)], rfl, rfl⟩ : SurfaceWord cyclicData () ())
      ⟨[(s₁, 1)], rfl, rfl⟩) :=
  ⟨fun ⟨_, _, _, _, _, _, ⟨e⟩, h₁, h₂⟩ => by
    subst e
    exact absurd (congrArg Prod.fst (List.cons.inj
      (congrArg SurfaceWord.letters (h₁.trans h₂.symm))).1) (by decide : ¬((0 : Fin 3) = 1))⟩

/-- The family of births: a generator leads from no surface to some surfaces. -/
abbrev Birth : ∀ {c d : wallData.D3}, SurfaceWord wallData c d → SurfaceWord wallData c d → Type :=
  fun A A' => PLift (A.letters = [] ∧ A'.letters ≠ [])

/-- The pair is born from the empty word. -/
def birth : Step Birth (SurfaceWord.id (D := wallData) true) pairWord :=
  ⟨true, true, SurfaceWord.id (D := wallData) true, SurfaceWord.id (D := wallData) true, pairWord,
    SurfaceWord.id (D := wallData) true, ⟨⟨rfl, List.cons_ne_nil _ _⟩⟩, rfl, rfl⟩

/-- A step leads from the word with the source block to the word with the target block: a pair can
be born and cannot vanish by a birth. -/
theorem birth_direction :
    Nonempty (Step Birth (SurfaceWord.id (D := wallData) true) pairWord) ∧
      IsEmpty (Step Birth pairWord (SurfaceWord.id (D := wallData) true)) :=
  ⟨⟨birth⟩, ⟨fun ⟨_, _, l, _, t, r, ⟨_, ht⟩, _, h⟩ => by
    have h' := congrArg SurfaceWord.letters h
    simp [SurfaceWord.comp, SurfaceWord.id] at h'
    exact ht h'.2.1⟩⟩

/-- A sequence of births never makes a word shorter, so none leads back from the pair to the
empty word. -/
theorem births_no_return :
    Nonempty (StepSequence Birth (SurfaceWord.id (D := wallData) true) pairWord) ∧
      IsEmpty (StepSequence Birth pairWord (SurfaceWord.id (D := wallData) true)) := by
  refine ⟨⟨.single birth⟩, ⟨fun X => ?_⟩⟩
  have key : ∀ {f g : SurfaceWord wallData true true}, StepSequence Birth f g →
      f.letters.length ≤ g.letters.length := by
    intro f g Y
    induction Y with
    | nil => exact le_rfl
    | cons p s ih =>
      have h₁ := congrArg (fun w => w.letters.length) s.src_eq
      have h₂ := congrArg (fun w => w.letters.length) s.tgt_eq
      simp [SurfaceWord.comp, s.gen.down.1] at h₁ h₂
      omega
  simpa [pairWord, SurfaceWord.id] using key X

/-- The wall is a word from `false` to `true`, and the same oriented surface is no word from
`true` to `false`: there it needs the opposite orientation. -/
theorem wall_ends :
    (∃ w : SurfaceWord wallData false true, w.letters = [((), 1)]) ∧
      (¬∃ w : SurfaceWord wallData true false, w.letters = [((), 1)]) ∧
      ∃ w : SurfaceWord wallData true false, w.letters = [((), -1)] :=
  ⟨⟨wall, rfl⟩, fun ⟨⟨_, h⟩, e⟩ => by
    dsimp only at e
    subst e
    simpa [DefectData₃.signedEnd, wallData] using h.1,
    ⟨wall.reverse, rfl⟩⟩

/-- The downward lines between two words are exactly the labels of the printed fibre, one line for
each label. -/
theorem printed_fibre (f g : SurfaceWord D a b) :
    (∀ l : LineLabel f g, l.sign = -1 → D.fold l.label = (g.comp f.reverse).around) ∧
      ∀ X : D.D1, D.fold X = (g.comp f.reverse).around →
        ∃! l : LineLabel f g, l.sign = -1 ∧ l.label = X := by
  refine ⟨fun l h => ?_, fun X h => ?_⟩
  · simpa [h] using l.fold_eq
  · refine ⟨⟨X, -1, h.trans (if_neg (by decide)).symm⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨Y, ε, h'⟩ ⟨rfl, rfl⟩
    rfl

/-- The upward lines are the downward lines of the exchanged pair with the same labels: choosing
the orientation of a line adds no label that is in neither printed fibre. -/
theorem upward_fibre (f g : SurfaceWord D a b) :
    (∀ l : LineLabel f g, l.sign = 1 → ∃ m : LineLabel g f, m.sign = -1 ∧ m.label = l.label) ∧
      ∀ m : LineLabel g f, m.sign = -1 → ∃ l : LineLabel f g, l.sign = 1 ∧ l.label = m.label := by
  refine ⟨fun l h => ?_, fun m h => ?_⟩
  · exact ⟨⟨l.label, -1, by simpa [h] using l.fold_eq⟩, rfl, rfl⟩
  · exact ⟨⟨m.label, 1, by simpa [h] using m.fold_eq⟩, rfl, rfl⟩

/-- The lines that point down are the vertices with the same labels. -/
theorem exists_equiv_vertex (f g : SurfaceWord D a b) :
    ∃ e : LineVertex f g ≃ {l : LineLabel f g // l.sign = -1}, ∀ v, (e v).1.label = v.label := by
  refine ⟨⟨fun v => ⟨⟨v.label, -1, v.fold_eq.trans (if_neg (by decide)).symm⟩, rfl⟩,
    fun l => ⟨l.1.label, by simpa [l.2] using l.1.fold_eq⟩, fun _ => rfl, ?_⟩, fun _ => rfl⟩
  rintro ⟨⟨X, ε, h⟩, e⟩
  obtain rfl : ε = -1 := e
  rfl

/-- A line of a 2-morphism from `f` to `g` is a vertex from `f` to `g`, drawn downwards, or one from
`g` to `f`, drawn upside down. -/
theorem exists_equiv_vertices (f g : SurfaceWord D a b) :
    ∃ e : LineVertex f g ⊕ LineVertex g f ≃ LineLabel f g,
      (∀ v, (e (.inl v)).label = v.label ∧ (e (.inl v)).sign = -1) ∧
        ∀ v, (e (.inr v)).label = v.label ∧ (e (.inr v)).sign = 1 := by
  refine ⟨⟨Sum.elim (fun v => ⟨v.label, -1, v.fold_eq.trans (if_neg (by decide)).symm⟩)
      fun v => ⟨v.label, 1, v.fold_eq.trans (if_pos rfl).symm⟩,
    fun l => if h : l.sign = 1 then .inr ⟨l.label, l.fold_eq.trans (if_pos h)⟩
      else .inl ⟨l.label, l.fold_eq.trans (if_neg h)⟩, ?_, ?_⟩,
    fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · rintro (v | v) <;> rfl
  · rintro ⟨X, ε, h⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl

/-- The half turn of a line leads back from the second word to the first with the opposite
orientation and the same label, so a family of lines with a label of either orientation is closed
under it. -/
theorem half_turn (f g : SurfaceWord D a b) (l : LineLabel f g) :
    ∃ m : LineLabel g f, m.sign = -l.sign ∧ m.label = l.label := by
  rcases Int.units_eq_one_or l.sign with h | h
  · obtain ⟨m, h₁, h₂⟩ := (upward_fibre f g).1 l h
    exact ⟨m, by rw [h₁, h], h₂⟩
  · obtain ⟨m, h₁, h₂⟩ := (upward_fibre g f).2 l h
    exact ⟨m, by rw [h₁, h, neg_neg], h₂⟩

/-- What the loop around the reversed line meets: the same surfaces in the opposite cyclic order,
each with the other sign. -/
def turned (w : D.D3 ⊕ Cycle (D.D2 × ℤˣ)) : D.D3 ⊕ Cycle (D.D2 × ℤˣ) :=
  w.map id fun c => (c.map fun x => (x.1, -x.2)).reverse

/-- The folding map on oriented line labels, extending it as source and target are extended to
oriented surface labels: a downward label has its word, an upward one the turned word. -/
def orientedFold (X : D.D1) (ε : ℤˣ) : D.D3 ⊕ Cycle (D.D2 × ℤˣ) :=
  if ε = -1 then D.fold X else turned (D.fold X)

/-- Turning the word of a loop gives the word of the reversed loop. -/
theorem turned_around (f : SurfaceWord D a a) : turned f.around = f.reverse.around := by
  by_cases h : f.letters = [] <;>
    simp [turned, SurfaceWord.around, SurfaceWord.reverse, h]

/-- The lines from `f` to `g` are exactly one fibre of the oriented folding map, over the printed
word `g` followed by `f` reversed: one line for every oriented label in it and no other. -/
theorem oriented_fibre (f g : SurfaceWord D a b) :
    (∀ l : LineLabel f g, orientedFold l.label l.sign = (g.comp f.reverse).around) ∧
      ∀ (X : D.D1) (ε : ℤˣ), orientedFold X ε = (g.comp f.reverse).around →
        ∃! l : LineLabel f g, l.label = X ∧ l.sign = ε := by
  refine ⟨fun l => ?_, fun X ε h => ?_⟩
  · rcases Int.units_eq_one_or l.sign with e | e
    · rw [orientedFold, if_neg (by rw [e]; decide), l.fold_eq, if_pos e, turned_around,
        SurfaceWord.reverse_comp, SurfaceWord.reverse_reverse]
    · rw [orientedFold, if_pos e, l.fold_eq, if_neg (by rw [e]; decide)]
  · have key : D.fold X =
        if ε = 1 then (f.comp g.reverse).around else (g.comp f.reverse).around := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [orientedFold, if_neg (by decide)] at h
        have h' := congrArg turned h
        rw [turned_around, SurfaceWord.reverse_comp, SurfaceWord.reverse_reverse] at h'
        rw [if_pos rfl, ← h']
        cases D.fold X with
        | inl u => rfl
        | inr c =>
          induction c using Quotient.inductionOn with
          | _ m => simp [turned, List.map_reverse, Function.comp_def]
      · rw [orientedFold, if_pos rfl] at h
        rw [if_neg (by decide), h]
    refine ⟨⟨X, ε, key⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨Y, η, h'⟩ ⟨rfl, rfl⟩
    rfl

section Computad

attribute [local instance] DefectData₃.edgeQuiver

/-- Cyclic words over a smaller alphabet are told apart in a larger one. -/
theorem cycle_map_injective {α β : Type} {φ : α → β} (hφ : Function.Injective φ) :
    Function.Injective (Cycle.map φ) := by
  intro c d h
  induction c using Quotient.inductionOn with
  | _ l =>
    induction d using Quotient.inductionOn with
    | _ m =>
      obtain ⟨n, hn⟩ := Cycle.coe_eq_coe.1 h
      rw [← List.map_rotate] at hn
      exact Cycle.coe_eq_coe.2 ⟨n, List.map_injective_iff.2 hφ hn⟩

/-- The word of a path in the computad has one letter for each edge. -/
theorem length_pathWord : ∀ {b : D.D3} (p : Quiver.Path a b), (D.pathWord p).length = p.length
  | _, .nil => rfl
  | _, .cons p e => by simp [DefectData₃.pathWord, length_pathWord p]

/-- The downward lines from `f` to `g` are the 2-cells of the computad of the defect data between
paths that cross the surfaces of `f` and of `g`. -/
theorem exists_equiv_cell (f g : SurfaceWord D a b) (hne : f.letters ≠ [] ∨ g.letters ≠ [])
    (p q : Quiver.Path a b) (hp : D.pathWord p = f.letters.map .inr)
    (hq : D.pathWord q = g.letters.map .inr) :
    ∃ e : {l : LineLabel f g // l.sign = -1} ≃ D.computad.Cell p q,
      ∀ l, ∃ h, e l = .inl ⟨l.1.label, h⟩ := by
  have hw : D.pathWord q ++ D.sharp (D.pathWord p) = (g.comp f.reverse).letters.map .inr := by
    simp [hp, hq, DefectData₃.sharp, SurfaceWord.comp, SurfaceWord.reverse, List.map_reverse]
  have hne' : (g.comp f.reverse).letters ≠ [] := by
    rcases hne with h | h <;> simp [SurfaceWord.comp, SurfaceWord.reverse, h]
  have key (X : D.D1) : D.fold X = (g.comp f.reverse).around ↔
      (∃ c, D.fold X = .inr c ∧ c.map Sum.inr =
        (↑(D.pathWord q ++ D.sharp (D.pathWord p)) : Cycle (D.D3 ⊕ (D.D2 × ℤˣ)))) ∨
      ∃ u, D.fold X = .inl u ∧ D.pathWord q ++ D.sharp (D.pathWord p) = [Sum.inl u] := by
    rw [hw, SurfaceWord.around, if_neg (by simpa using hne')]
    refine ⟨fun h => .inl ⟨_, h, rfl⟩, ?_⟩
    rintro (⟨c, h, hc⟩ | ⟨u, -, hu⟩)
    · exact h.trans (congrArg Sum.inr (cycle_map_injective Sum.inr_injective
        (hc.trans (Cycle.map_coe ..).symm)))
    · obtain ⟨x, -, hx⟩ := List.map_eq_singleton_iff.1 hu
      exact absurd hx Sum.inr_ne_inl
  have hlen : ¬(p.length = 0 ∧ q.length = 0) := by
    rw [← length_pathWord, ← length_pathWord, hp, hq]
    rcases hne with h | h <;> simp [h]
  refine ⟨⟨fun l => .inl ⟨l.1.label, (key _).1 (by simpa [l.2] using l.1.fold_eq)⟩,
    Sum.elim (fun X => ⟨⟨X.1, -1, by simpa using (key _).2 X.2⟩, rfl⟩)
      fun h => absurd h.down hlen, ?_, ?_⟩, fun l => ⟨_, rfl⟩⟩
  · rintro ⟨⟨X, ε, h⟩, e⟩
    obtain rfl : ε = -1 := e
    rfl
  · rintro (X | h)
    · rfl
    · exact absurd h.down hlen

/-- So the vertices from `f` to `g` are the 2-cells of the computad between such paths. -/
theorem exists_equiv_vertexCell (f g : SurfaceWord D a b) (hne : f.letters ≠ [] ∨ g.letters ≠ [])
    (p q : Quiver.Path a b) (hp : D.pathWord p = f.letters.map .inr)
    (hq : D.pathWord q = g.letters.map .inr) :
    ∃ e : LineVertex f g ≃ D.computad.Cell p q, ∀ v, ∃ h, e v = .inl ⟨v.label, h⟩ := by
  obtain ⟨e, he⟩ := exists_equiv_vertex f g
  obtain ⟨e', he'⟩ := exists_equiv_cell f g hne p q hp hq
  refine ⟨e.trans e', fun v => ?_⟩
  obtain ⟨h, hv⟩ := he' (e v)
  exact ⟨he v ▸ h, hv.trans (congrArg Sum.inl (Subtype.ext (he v)))⟩

/-- The edge of the computad that is the bulk label `a`. -/
def bulkEdge (a : D.D3) : a ⟶ a := ⟨⟨.inl a, rfl, rfl⟩⟩

/-- The downward lines alone in the bulk `a` are 2-cells of the computad too, between the path
without edges and the bulk label `a` as an edge. -/
theorem exists_equiv_bulkCell (a : D.D3) :
    ∃ e : {l : LineLabel (SurfaceWord.id a) (SurfaceWord.id a) // l.sign = -1} ≃
        D.computad.Cell .nil (bulkEdge a).toPath,
      ∀ l, ∃ h, e l = .inl ⟨l.1.label, h⟩ := by
  have key (X : D.D1) : D.fold X = .inl a ↔ (∃ c, D.fold X = .inr c ∧ c.map Sum.inr =
        (([Sum.inl a] : List (D.D3 ⊕ (D.D2 × ℤˣ))) : Cycle (D.D3 ⊕ (D.D2 × ℤˣ)))) ∨
      ∃ u, D.fold X = .inl u ∧ [Sum.inl a] = [(Sum.inl u : D.D3 ⊕ (D.D2 × ℤˣ))] := by
    refine ⟨fun h => .inr ⟨a, h, rfl⟩, ?_⟩
    rintro (⟨c, -, hc⟩ | ⟨u, h, hu⟩)
    · induction c using Quotient.inductionOn with
      | _ m =>
        obtain ⟨x, -, hx⟩ := List.mem_map.1 ((Cycle.coe_eq_coe.1 hc).mem_iff.2
          (List.mem_singleton_self _))
        exact absurd hx Sum.inr_ne_inl
    · rw [h, Sum.inl_injective (List.singleton_inj.1 hu)]
  refine ⟨⟨fun l => .inl ⟨l.1.label, (key _).1 (l.1.fold_eq.trans (ite_self _))⟩,
    Sum.elim (fun X => ⟨⟨X.1, -1, ((key _).2 X.2).trans (ite_self _).symm⟩, rfl⟩)
      fun h => absurd h.down.2 Nat.one_ne_zero, ?_, ?_⟩, fun l => ⟨_, rfl⟩⟩
  · rintro ⟨⟨X, ε, h⟩, e⟩
    obtain rfl : ε = -1 := e
    rfl
  · rintro (X | h)
    · rfl
    · exact absurd h.down.2 Nat.one_ne_zero

end Computad

/-- The orientations of the half-planes around a line of orientation `ε`, and of the line, in the
standard neighbourhood in which the surfaces of `w` stand counterclockwise around the upward
direction. -/
def starSigns (w : List (D.D2 × ℤˣ)) (ε : ℤˣ) : Fin (w.length + 2) → ℤˣ :=
  Fin.snoc (α := fun _ => ℤˣ) (Fin.snoc (α := fun _ => ℤˣ) (fun i => -(w.get i).2) ε) 1

/-- The positive loop around an upward line reads the surfaces counterclockwise, that around a
downward line the other way round with the other signs. -/
theorem starFoldWord_starSigns (w : List (D.D2 × ℤˣ)) (hw : w ≠ []) (ε : ℤˣ)
    (lab : (Fin 3 → ℝ) → Σ j, D.labels j)
    (h : ∀ i : Fin w.length, lab (StratifiedModel.starRayPoint w.length i) = ⟨2, (w.get i).1⟩) :
    StratifiedModel.starFoldWord w.length (starSigns w ε) lab =
      .inr ↑((if ε = 1 then w else (w.map fun x => (x.1, -x.2)).reverse).map
        fun x => ((⟨2, x.1⟩ : Σ j, D.labels j), x.2)) := by
  have key : (List.ofFn fun i : Fin w.length => (lab (StratifiedModel.starRayPoint w.length i),
      -(-(w.get i).2 * ε))) = w.map fun x => ((⟨2, x.1⟩ : Σ j, D.labels j), x.2 * ε) := by
    simp only [h, neg_mul, neg_neg]
    conv_rhs => rw [← List.ofFn_get w, List.map_ofFn]
    rfl
  rw [StratifiedModel.starFoldWord, if_neg (by simpa using hw)]
  have e₁ : starSigns w ε (Fin.last w.length).castSucc = ε := by simp [starSigns]
  have e₂ : starSigns w ε (Fin.last (w.length + 1)) = 1 := by simp [starSigns]
  have e₃ (i : Fin w.length) : starSigns w ε i.castSucc.castSucc = -(w.get i).2 := by
    simp [starSigns]
  simp only [e₁, e₂, e₃, mul_one]
  rw [key]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp [Function.comp_def]

/-- The orientation of a line is that of the geometric folding map. Let the surfaces of `f`, then
those of `g` backwards, stand counterclockwise around the upward direction, or the bulk `a` alone if
there are none: the positive loop around a line with the orientation of `l` reads the word of its
label. -/
theorem starFoldWord_eq_foldLabels {f g : SurfaceWord D a b} (l : LineLabel f g)
    (lab : (Fin 3 → ℝ) → Σ j, D.labels j)
    (h : ∀ i : Fin (f.comp g.reverse).letters.length,
      lab (StratifiedModel.starRayPoint (f.comp g.reverse).letters.length i) =
        ⟨2, ((f.comp g.reverse).letters.get i).1⟩)
    (h₀ : (f.comp g.reverse).letters = [] → lab ![1 / 2, 0, 1 / 2] = ⟨3, a⟩) :
    StratifiedModel.starFoldWord _ (starSigns (f.comp g.reverse).letters l.sign) lab =
      D.foldLabels l.label := by
  have hrev : (f.comp g.reverse).reverse = g.comp f.reverse := by
    rw [SurfaceWord.reverse_comp, SurfaceWord.reverse_reverse]
  rw [DefectData₃.foldLabels, l.fold_eq, ← hrev]
  have hrev' : (f.comp g.reverse).reverse.letters =
      ((f.comp g.reverse).letters.map fun x => (x.1, -x.2)).reverse := rfl
  by_cases hne : (f.comp g.reverse).letters = []
  · rw [StratifiedModel.starFoldWord, if_pos (by rw [hne]; rfl), h₀ hne]
    simp [SurfaceWord.around, hrev', hne]
    rfl
  · rw [starFoldWord_starSigns _ hne _ _ h]
    rcases Int.units_eq_one_or l.sign with hl | hl
    · simp [SurfaceWord.around, hne, hl]
      rfl
    · simp [SurfaceWord.around, hrev', hne, hl, -List.map_map, -List.map_reverse]
      rfl

/-- The orientation is a choice: the line inside the wall may point either way. -/
theorem wall_both_orientations (ε : ℤˣ) :
    ∃ l : LineLabel wall wall, l.sign = ε ∧ l.label = true := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨wallLine, rfl, rfl⟩
  · exact ⟨⟨true, -1, rfl⟩, rfl, rfl⟩

/-- An orientation of a label in a printed fibre is not free: from `2` reversed to `0`, `1` the
label is in that fibre and cannot point upwards, as the loop would then meet the surfaces in the
opposite order. -/
theorem printed_not_both_orientations :
    cyclicData.fold () = (front.comp back.reverse).around ∧
      ¬∃ l : LineLabel back front, l.sign = 1 := by
  refine ⟨rfl, ?_⟩
  rintro ⟨l, hl⟩
  obtain ⟨m, hm, -⟩ := half_turn back front l
  rw [hl, sign_eq_one m] at hm
  exact absurd hm (by decide)

/-- A letter of the computad of defect data: a bulk label, from and to itself, or an oriented
surface label. -/
def IsComputadChain (D : DefectData₃.{0}) : D.D3 → List (D.D3 ⊕ D.D2 × ℤˣ) → D.D3 → Prop
  | a, [], b => a = b
  | a, .inl u :: l, b => u = a ∧ IsComputadChain D u l b
  | a, .inr x :: l, b => DefectData₃.signedEnd D.source D.target x = a ∧
      IsComputadChain D (DefectData₃.signedEnd D.target D.source x) l b

/-- Leaving out the bulk letters, which draw no plane, turns the composable lists of the computad
into exactly the words of surfaces: it keeps the ends and concatenation, is onto, and sends a bulk
letter to the identity cube of that label. -/
theorem computadChain_to_word (D : DefectData₃.{0}) :
    (∀ (l : List (D.D3 ⊕ D.D2 × ℤˣ)) (a b : D.D3), IsComputadChain D a l b →
      ∃ w : SurfaceWord D a b, w.letters = l.filterMap Sum.getRight?) ∧
    (∀ (a b : D.D3) (w : SurfaceWord D a b), ∃ l, IsComputadChain D a l b ∧
      l.filterMap Sum.getRight? = w.letters) ∧
    (∀ a : D.D3, [Sum.inl a].filterMap Sum.getRight? = (SurfaceWord.id (D := D) a).letters) ∧
    (∀ l m : List (D.D3 ⊕ D.D2 × ℤˣ), (l ++ m).filterMap Sum.getRight? =
      l.filterMap Sum.getRight? ++ m.filterMap Sum.getRight?) := by
  refine ⟨?_, ?_, fun a => rfl, fun l m => List.filterMap_append⟩
  · intro l
    induction l with
    | nil => exact fun a b h => ⟨⟨[], h⟩, rfl⟩
    | cons y l ih =>
      intro a b h
      cases y with
      | inl u =>
        obtain ⟨rfl, h⟩ := h
        obtain ⟨w, hw⟩ := ih _ _ h
        exact ⟨w, by rw [List.filterMap_cons_none rfl]; exact hw⟩
      | inr x =>
        obtain ⟨w, hw⟩ := ih _ _ h.2
        exact ⟨⟨x :: w.letters, h.1, w.isChain⟩, (congrArg (List.cons x) hw).trans
          (List.filterMap_cons_some (f := Sum.getRight?) (a := .inr x) rfl).symm⟩
  · rintro a b ⟨letters, h⟩
    refine ⟨letters.map .inr, ?_, (List.filterMap_map ..).trans List.filterMap_some⟩
    induction letters generalizing a with
    | nil => exact h
    | cons x l ih => exact ⟨h.1, ih _ h.2⟩


/-- The source of a letter of the computad of the data: a bulk label or an oriented surface. -/
def letterSource (x : D.D3 ⊕ (D.D2 × ℤˣ)) : D.D3 :=
  x.elim id (DefectData₃.signedEnd D.source D.target)

/-- The target of a letter of the computad of the data. -/
def letterTarget (x : D.D3 ⊕ (D.D2 × ℤˣ)) : D.D3 :=
  x.elim id (DefectData₃.signedEnd D.target D.source)

/-- `l` is a composable word of the computad from `a` to `b`. -/
def IsComputadWord : D.D3 → List (D.D3 ⊕ (D.D2 × ℤˣ)) → D.D3 → Prop
  | a, [], b => a = b
  | a, x :: l, b => letterSource x = a ∧ IsComputadWord (letterTarget x) l b

/-- The planes of a composable word of the computad, its surface letters, form a word with the
same ends: a bulk letter draws no plane and its two ends are that label. -/
theorem exists_word_of_computadWord :
    ∀ {a b : D.D3} {l : List (D.D3 ⊕ (D.D2 × ℤˣ))}, IsComputadWord a l b →
      ∃ f : SurfaceWord D a b, f.letters = l.filterMap Sum.getRight?
  | _, _, [], h => ⟨⟨[], h⟩, rfl⟩
  | _, _, .inl u :: l, ⟨h, h'⟩ => by
      obtain rfl : u = _ := h
      obtain ⟨f, hf⟩ := exists_word_of_computadWord (a := u) (l := l) h'
      exact ⟨f, hf.trans (List.filterMap_cons_none rfl).symm⟩
  | _, _, .inr x :: l, ⟨h, h'⟩ => by
      obtain ⟨f, hf⟩ := exists_word_of_computadWord h'
      exact ⟨⟨x :: f.letters, h, f.isChain⟩, by simp [hf]⟩

/-- Every word is a composable word of the computad, one plane for each letter. -/
theorem computadWord_of_word :
    ∀ {a b : D.D3} (l : List (D.D2 × ℤˣ)), IsChainFrom D a l b →
      IsComputadWord a (l.map Sum.inr) b
  | _, _, [], h => h
  | _, _, _ :: l, ⟨h, h'⟩ => ⟨h, computadWord_of_word l h'⟩

/-- The oriented surface labels as arrows between the bulk labels on their two sides. -/
abbrev labelQuiver (D : DefectData₃.{0}) : Quiver D.D3 where
  Hom a b := {x : D.D2 × ℤˣ // DefectData₃.signedEnd D.source D.target x = a ∧
    DefectData₃.signedEnd D.target D.source x = b}

attribute [local instance] labelQuiver

/-- The word of a path of oriented surface labels. -/
def ofPath : ∀ {b : D.D3}, Quiver.Path a b → SurfaceWord D a b
  | _, .nil => .id a
  | _, .cons p x => (ofPath p).comp ⟨[x.1], x.2⟩

/-- The word of a composite of paths is the concatenation of their words. -/
theorem ofPath_comp (p : Quiver.Path a b) (q : Quiver.Path b c) :
    ofPath (p.comp q) = (ofPath p).comp (ofPath q) := by
  induction q with
  | nil => exact (SurfaceWord.comp_id _).symm
  | cons q x ih => exact (congrArg (SurfaceWord.comp · _) ih).trans (SurfaceWord.comp_assoc _ _ _)

/-- The words are Mathlib's paths in the quiver of oriented surface labels, so with concatenation
they are the morphisms of the free category on it. -/
theorem ofPath_bijective : Function.Bijective (ofPath : Quiver.Path a b → SurfaceWord D a b) := by
  refine ⟨fun p => ?_, fun f => ?_⟩
  · induction p with
    | nil =>
      rintro (_ | ⟨q, y⟩) h
      · rfl
      · exact absurd (congrArg SurfaceWord.letters h).symm
          (by simp [ofPath, SurfaceWord.comp, SurfaceWord.id])
    | cons p x ih =>
      rintro (_ | ⟨q, y⟩) h
      · exact absurd (congrArg SurfaceWord.letters h)
          (by simp [ofPath, SurfaceWord.comp, SurfaceWord.id])
      · obtain ⟨h1, h2⟩ := List.append_inj' (congrArg SurfaceWord.letters h) rfl
        obtain ⟨x, rfl, hx⟩ := x
        obtain ⟨y, hy, hy'⟩ := y
        obtain rfl : x = y := List.singleton_inj.1 h2
        subst hy
        rw [ih (SurfaceWord.ext' h1)]
  · obtain ⟨l, h⟩ := f
    induction l generalizing a with
    | nil => obtain rfl := h; exact ⟨.nil, rfl⟩
    | cons x l ih =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨p, hp⟩ := ih h
      let y : DefectData₃.signedEnd D.source D.target x ⟶
        DefectData₃.signedEnd D.target D.source x := ⟨x, rfl, rfl⟩
      exact ⟨y.toPath.comp p, (ofPath_comp _ _).trans (by rw [hp]; rfl)⟩

/-- An oriented surface label read backwards has the other orientation. -/
abbrev labelReverse (D : DefectData₃.{0}) : Quiver.HasReverse D.D3 where
  reverse' x := ⟨(x.1.1, -x.1.2), (signedEnd_neg _ _ _ _).trans x.2.2,
    (signedEnd_neg _ _ _ _).trans x.2.1⟩

attribute [local instance] labelReverse

/-- The reverse of a word is that of Mathlib's path. -/
theorem ofPath_reverse (p : Quiver.Path a b) : ofPath p.reverse = (ofPath p).reverse := by
  induction p with
  | nil => rfl
  | cons p x ih =>
    exact (ofPath_comp _ _).trans ((congrArg _ ih).trans
      (SurfaceWord.reverse_comp (ofPath p) ⟨[x.1], x.2⟩).symm)

/-- The sequences of steps are Mathlib's paths in the quiver of words and steps, compatibly with
composition: the morphisms of the free category on the steps. -/
theorem exists_equiv_path :
    letI : Quiver (SurfaceWord D a b) := ⟨Step G⟩
    ∃ e : ∀ f g : SurfaceWord D a b, StepSequence G f g ≃ Quiver.Path f g,
      (∀ f, e f f .nil = .nil) ∧ (∀ f g (s : Step G f g), e f g (.single s) = Quiver.Hom.toPath s) ∧
        ∀ f g h (X : StepSequence G f g) (Y : StepSequence G g h),
          e f h (X.comp Y) = (e f g X).comp (e g h Y) := by
  let : Quiver (SurfaceWord D a b) := ⟨Step G⟩
  let F : ∀ {f g : SurfaceWord D a b}, StepSequence G f g → Quiver.Path f g := fun X =>
    StepSequence.rec (motive := fun g _ => Quiver.Path _ g) .nil (fun _ s p => p.cons s) X
  let B : ∀ {f g : SurfaceWord D a b}, Quiver.Path f g → StepSequence G f g := fun p =>
    Quiver.Path.rec (motive := fun g _ => StepSequence G _ g) .nil (fun _ s X => .cons X s) p
  refine ⟨fun f g => ⟨F, B, fun X => ?_, fun p => ?_⟩, fun _ => rfl, fun _ _ _ => rfl,
    fun f g h X Y => ?_⟩
  · induction X with
    | nil => rfl
    | cons X s ih => exact congrArg (StepSequence.cons · s) ih
  · induction p with
    | nil => rfl
    | cons p s ih => exact congrArg (Quiver.Path.cons · s) ih
  · induction Y with
    | nil => rfl
    | cons Y s ih => exact congrArg (Quiver.Path.cons · s) ih

/-- In a theory without surfaces the 2-endomorphisms of the identity of `a` are the finite sequences
of oriented lines in the bulk `a`, composed by concatenation. -/
theorem exists_equiv_bulkLines [IsEmpty D.D2] (a : D.D3) :
    ∃ e : List ({X : D.D1 // D.fold X = .inl a} × ℤˣ) ≃
        StepSequence LineLabel (SurfaceWord.id a) (SurfaceWord.id a),
      (∀ l, (e l).gens.map (fun t => (t.2.2.2.label, t.2.2.2.sign)) = l.map fun x => (x.1.1, x.2)) ∧
        ∀ l m, e (l ++ m) = (e l).comp (e m) := by
  let F : {X : D.D1 // D.fold X = .inl a} × ℤˣ ≃
      LineLabel (SurfaceWord.id a) (SurfaceWord.id a) :=
    ⟨fun x => ⟨x.1.1, x.2, x.1.2.trans (ite_self _).symm⟩,
      fun l => (⟨l.label, l.fold_eq.trans (ite_self _)⟩, l.sign), fun _ => rfl, fun _ => rfl⟩
  refine ⟨F.listEquivOfEquiv.trans (Equiv.ofBijective _ StepSequence.ofList_bijective),
    fun l => ?_, fun l m => ?_⟩
  · exact (congrArg _ (StepSequence.gens_ofList _)).trans (by simp [F, Equiv.listEquivOfEquiv])
  · exact (congrArg _ (List.map_append ..)).trans (StepSequence.ofList_append _ _)

end DefectTQFT.GrayDiagramSanity

namespace Supplements.GrayDiagram

open DefectTQFT DefectTQFT.GrayDiagramSanity OrientedStratified OrientedStratified.Stratification
open OrientedStratified.Sanity (bookPage)

variable {D : DefectData₃.{0}} {a b : D.D3}

/-- The value of the folding map as a cyclic word in the letters `K₁` of (3.4), the bulk labels and
the oriented surface labels. A bulk label is a word of one letter. -/
def foldWord (X : D.D1) : Cycle (D.D3 ⊕ (D.D2 × ℤˣ)) :=
  (D.fold X).elim (fun u => ↑([Sum.inl u] : List (D.D3 ⊕ (D.D2 × ℤˣ)))) (Cycle.map Sum.inr)

/-- A list of letters without bulk letters is the list of its surfaces. -/
theorem eq_map_inr {A : List (D.D3 ⊕ (D.D2 × ℤˣ))} (h : ∀ u, Sum.inl u ∉ A) :
    A = (A.filterMap Sum.getRight?).map Sum.inr := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    cases x with
    | inl u => exact absurd List.mem_cons_self (h u)
    | inr x => simpa using ih fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- A label that is folded to a bulk label `u` lies in two of the printed fibres: `m = 1`, `m' = 0` with
the word `A = u`, and `m = 0`, `m' = 1` with `A' = u`. -/
theorem printed_words_of_bulk {X : D.D1} {u : D.D3} (h : D.fold X = .inl u)
    (A A' : List (D.D3 ⊕ (D.D2 × ℤˣ))) : foldWord X = ↑(A' ++ D.sharp A) ↔
      A = [.inl u] ∧ A' = [] ∨ A = [] ∧ A' = [.inl u] := by
  rw [foldWord, h, Sum.elim_inl, Cycle.coe_eq_coe, List.isRotated_singleton_iff', eq_comm,
    List.append_eq_singleton_iff]
  refine or_congr (and_comm.trans (and_congr_left' ?_)) (and_comm.trans (and_congr_left' ?_))
  · rw [DefectData₃.sharp, List.reverse_eq_iff, List.reverse_singleton, List.map_eq_singleton_iff]
    refine ⟨?_, fun e => ⟨_, e, rfl⟩⟩
    rintro ⟨v | x, rfl, hx⟩
    · rw [show v = u from Sum.inl_injective hx]
    · exact absurd hx Sum.inr_ne_inl
  · simp [DefectData₃.sharp]

/-- The vertices from `f` to `g` are the ones printed in (3.4). A label `X` is one exactly if it is in
the fibre of the folding map over `A'` followed by `A` reversed, for two composable words `A` and `A'`
in the letters `K₁`, not both empty, with the surfaces of `f` and of `g`. Bulk letters draw no plane. -/
theorem exists_vertex_iff_printed (f g : SurfaceWord D a b) (X : D.D1) :
    (∃ v : LineVertex f g, v.label = X) ↔
      ∃ A A' : List (D.D3 ⊕ (D.D2 × ℤˣ)), IsComputadWord a A b ∧ IsComputadWord a A' b ∧
        (A.length, A'.length) ≠ (0, 0) ∧ foldWord X = ↑(A' ++ D.sharp A) ∧
        A.filterMap Sum.getRight? = f.letters ∧ A'.filterMap Sum.getRight? = g.letters := by
  have hw : g.letters.map Sum.inr ++ D.sharp (f.letters.map Sum.inr) =
      (g.comp f.reverse).letters.map Sum.inr := by
    simp [DefectData₃.sharp, SurfaceWord.comp, SurfaceWord.reverse, List.map_reverse]
  constructor
  · rintro ⟨⟨X, h⟩, rfl⟩
    by_cases hne : (g.comp f.reverse).letters = []
    · obtain ⟨hg, hf⟩ : g.letters = [] ∧ f.letters = [] := by
        simpa [SurfaceWord.comp, SurfaceWord.reverse] using hne
      obtain rfl : a = b := by simpa [hf, IsChainFrom] using f.isChain
      refine ⟨[.inl a], [], ⟨rfl, rfl⟩, rfl, by simp, ?_, hf.symm, hg.symm⟩
      rw [foldWord, h, SurfaceWord.around, if_pos (by rw [hne]; rfl)]
      rfl
    · refine ⟨f.letters.map .inr, g.letters.map .inr, computadWord_of_word _ f.isChain,
        computadWord_of_word _ g.isChain, fun e => hne ?_, ?_,
        (List.filterMap_map ..).trans List.filterMap_some,
        (List.filterMap_map ..).trans List.filterMap_some⟩
      · simpa [SurfaceWord.comp, SurfaceWord.reverse, and_comm] using e
      · rw [foldWord, h, SurfaceWord.around, if_neg (by simpa using hne), hw]
        rfl
  · rintro ⟨A, A', hA, hA', hne, h, hf, hg⟩
    refine ⟨⟨X, ?_⟩, rfl⟩
    cases hX : D.fold X with
    | inl u =>
      obtain ⟨rfl, hf, hg⟩ : u = a ∧ f.letters = [] ∧ g.letters = [] := by
        rcases (printed_words_of_bulk hX A A').1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hA.1, hf.symm, hg.symm⟩, ⟨hA'.1, hf.symm, hg.symm⟩]
      rw [SurfaceWord.around, if_pos (by simp [SurfaceWord.comp, SurfaceWord.reverse, hf, hg])]
    | inr c =>
      rw [foldWord, hX, Sum.elim_inr] at h
      have hno (u : D.D3) : Sum.inl u ∉ A' ++ D.sharp A := fun hu => by
        rw [← Cycle.mem_coe_iff, ← h, Cycle.mem_map] at hu
        obtain ⟨x, -, hx⟩ := hu
        exact Sum.inr_ne_inl hx
      obtain ⟨h₁, h₂⟩ : (∀ u, Sum.inl u ∉ A') ∧ ∀ u, Sum.inl u ∉ A := by
        simpa [DefectData₃.sharp, forall_and] using hno
      obtain rfl := hg ▸ eq_map_inr h₁
      obtain rfl := hf ▸ eq_map_inr h₂
      rw [hw] at h
      rw [SurfaceWord.around, if_neg, cycle_map_injective Sum.inr_injective
        (h.trans (Cycle.map_coe ..).symm)]
      simpa [SurfaceWord.comp, SurfaceWord.reverse, and_comm] using hne

/-- Space around a line with the label `X` is a `D`-decorated 3-manifold. The line is the last axis of
space, oriented upwards for `η = 1` and downwards for `η = -1`. The surfaces of `w` end on it as half
planes, in this order counterclockwise around the upward direction, each oriented as its sign says,
and if there are none the line lies in the bulk `a`. The two conditions are those on the labels of a
decorated bordism, `DefectData₃.Decoration`. -/
def IsDecoratedAround (w : SurfaceWord D a a) (η : ℤˣ) (X : D.D1) : Prop :=
  ∃ (bulk : (BookSpace.strat (pageSigns w) η).toHalf.strataOfDim 3 → D.D3)
    (surface : (BookSpace.strat (pageSigns w) η).toHalf.strataOfDim 2 → D.D2),
    (∀ α, surface (bookPage _ η α) = (w.letters.get α).1) ∧ (w.letters = [] → ∀ β, bulk β = a) ∧
      (∀ T, Prod.map bulk bulk (sourceTarget (isAdmissible (pageSigns w) η) (T, 1)) =
        (D.source (surface T), D.target (surface T))) ∧
      ∀ s, D.fold X = (foldingMap (isAdmissible (pageSigns w) η) s).map bulk
        (Cycle.map (Prod.map surface id))

/-- A label and an orientation belong to a line from `f` to `g` exactly if space around the line is a
decorated 3-manifold, where the surfaces of `f` and then those of `g` backwards are met
counterclockwise around the upward direction. -/
theorem exists_line_iff_isDecoratedAround (f g : SurfaceWord D a b) (X : D.D1) (η : ℤˣ) :
    (∃ l : LineLabel f g, l.label = X ∧ l.sign = η) ↔
      IsDecoratedAround (f.comp g.reverse) η X := by
  have key : (if η = 1 then (f.comp g.reverse).around else (f.comp g.reverse).reverse.around) =
      if η = 1 then (f.comp g.reverse).around else (g.comp f.reverse).around := by
    rw [SurfaceWord.reverse_comp, SurfaceWord.reverse_reverse]
  constructor
  · rintro ⟨l, rfl, rfl⟩
    obtain ⟨bulk, surface, hs, hb, h⟩ := exists_labels (f.comp g.reverse) l.sign
    refine ⟨bulk, surface, hs, hb, h, fun s => ?_⟩
    rw [eq_spine _ _ s, foldingMap_labels _ _ hs hb, key, l.fold_eq]
  · rintro ⟨bulk, surface, hs, hb, -, h⟩
    exact ⟨⟨X, η, (h _).trans ((foldingMap_labels _ _ hs hb).trans key)⟩, rfl, rfl⟩

/-- One phase, three surface labels and two line labels, which meet them in opposite cyclic orders. -/
def twoLines : DefectData₃.{0} where
  D3 := Unit
  D2 := Fin 3
  D1 := Bool
  source _ := ()
  target _ := ()
  fold X := .inr (if X then ↑[((0 : Fin 3), (1 : ℤˣ)), (1, 1), (2, 1)]
    else ↑[((2 : Fin 3), (-1 : ℤˣ)), (1, -1), (0, -1)])
  fold_chain := by
    intro X c h
    cases X <;> obtain rfl := Sum.inr_injective h <;>
      exact ⟨by decide, by simp [DefectData₃.signedEnd, List.isChain_cons_cons]⟩

/-- The orientation of a line is independent of that of the surfaces around it. Between the surfaces
`0`, `1` and the surface `2` reversed lie a line that points down and one that points up, although
no line label meets these surfaces in both cyclic orders. The vertices alone would give the line that
points down. -/
theorem orientation_independent :
    ∃ f g : SurfaceWord twoLines () (), (∀ ε, ∃ l : LineLabel f g, l.sign = ε) ∧
      (∃ v : LineVertex f g, ∀ w, w = v) ∧ ¬∃ (v : LineVertex f g) (w : LineVertex g f),
        v.label = w.label := by
  let f : SurfaceWord twoLines () () := ⟨[((0 : Fin 3), 1), ((1 : Fin 3), 1)], rfl, rfl, rfl⟩
  let g : SurfaceWord twoLines () () := ⟨[((2 : Fin 3), -1)], rfl, rfl⟩
  have hne : ¬(↑[((0 : Fin 3), (1 : ℤˣ)), (1, 1), (2, 1)] : Cycle (Fin 3 × ℤˣ)) =
      ↑[((2 : Fin 3), (-1 : ℤˣ)), (1, -1), (0, -1)] := by decide
  have h₁ : ∀ v : LineVertex f g, v.label = false
    | ⟨false, _⟩ => rfl
    | ⟨true, h⟩ => absurd (Sum.inr_injective h) hne
  have h₂ : ∀ v : LineVertex g f, v.label = true
    | ⟨true, _⟩ => rfl
    | ⟨false, h⟩ => absurd (Sum.inr_injective h).symm hne
  refine ⟨f, g, fun ε => ?_, ⟨⟨false, rfl⟩, fun w => ?_⟩, fun ⟨v, w, h⟩ => ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨⟨true, 1, rfl⟩, rfl⟩, ⟨⟨false, -1, rfl⟩, rfl⟩]
  · obtain ⟨X, h⟩ := w
    obtain rfl : X = false := h₁ ⟨X, h⟩
    rfl
  · exact Bool.false_ne_true ((h₁ v).symm.trans (h.trans (h₂ w)))

/-- The orientation of a line cannot be chosen freely over a vertex of the computad. The line label is
a vertex from `2` reversed to `0`, `1` and none in the other direction. Between these words, in either
order, space around the line is a decorated 3-manifold for one orientation only: downwards in the
direction of the vertex, upwards in the other. -/
theorem orientation_of_vertex :
    (Nonempty (LineVertex back front) ∧ IsEmpty (LineVertex front back)) ∧
      (∀ η, IsDecoratedAround (back.comp front.reverse) η () ↔ η = -1) ∧
      ∀ η, IsDecoratedAround (front.comp back.reverse) η () ↔ η = 1 := by
  refine ⟨vertex_direction, fun η => (exists_line_iff_isDecoratedAround back front () η).symm.trans
    ⟨fun ⟨l, _, h⟩ => ?_, fun h => ?_⟩, fun η =>
      (exists_line_iff_isDecoratedAround front back () η).symm.trans
        ⟨fun ⟨l, _, h⟩ => h ▸ sign_eq_one l, fun h => ⟨cyclicLine, rfl, h.symm⟩⟩⟩
  · obtain ⟨m, hm, -⟩ := half_turn back front l
    rw [← h, ← neg_neg l.sign, ← hm, sign_eq_one m]
  · obtain ⟨m, hm, -⟩ := half_turn front back cyclicLine
    exact ⟨m, rfl, hm.trans h.symm⟩

/-- The lines are the smallest family of labelled, oriented lines between stacks of surfaces that has
the vertices of the computad, drawn downwards, and the half turn of each of its lines. -/
theorem exists_line_iff_halfTurn (f g : SurfaceWord D a b) (X : D.D1) (η : ℤˣ) :
    (∃ l : LineLabel f g, l.label = X ∧ l.sign = η) ↔
      ∀ F : SurfaceWord D a b → SurfaceWord D a b → D.D1 → ℤˣ → Prop,
        (∀ h k (v : LineVertex h k), F h k v.label (-1)) →
        (∀ h k Y ε, F h k Y ε → F k h Y (-ε)) → F f g X η :=
  RefinedNotions.exists_line_iff_halfTurn f g X η

/-- The lines are more than the vertices of the computad in the same direction. Let a surface begin
on a line. No vertex leads from the surface back to the empty word, but the half turn of the line
does, and every line that ends the surface points up. -/
theorem surface_ends_without_vertex :
    ∃ (D : DefectData₃.{0}) (a : D.D3) (s : SurfaceWord D a a), s.letters.length = 1 ∧
      Nonempty (LineVertex (.id a) s) ∧ IsEmpty (LineVertex s (.id a)) ∧
        Nonempty (LineLabel s (.id a)) ∧ ∀ l : LineLabel s (.id a), l.sign = 1 := by
  let D : DefectData₃.{0} := ⟨Unit, Unit, Unit, fun _ => (), fun _ => (),
    fun _ => .inr ↑[((), (1 : ℤˣ))], fun _ c h => by
      obtain rfl := Sum.inr_injective h
      exact ⟨by simp, by rw [Cycle.chain_singleton]⟩⟩
  let s : SurfaceWord D () () := ⟨[((), 1)], rfl, rfl⟩
  have h : IsEmpty (LineVertex s (.id (D := D) ())) := ⟨fun v => by
    have h := Sum.inr_injective v.fold_eq
    exact absurd h (by decide)⟩
  refine ⟨D, (), s, rfl, ⟨⟨(), rfl⟩⟩, h, ⟨⟨(), 1, rfl⟩⟩, fun l => ?_⟩
  rcases Int.units_eq_one_or l.sign with e | e
  · exact e
  · exact h.elim ⟨l.label, l.fold_eq.trans (if_neg (by rw [e]; decide))⟩

end Supplements.GrayDiagram
