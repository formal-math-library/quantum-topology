/-
An invariant of the words of a word category: the weights of the strands before the boxes.
-/
import Canon.Lemmas.Autonomous.WordCatGen
import Mathlib.Tactic.Ring

/-!
# The strands before the boxes of a word

Give every label of a word category an integer weight, such that the weights of a label and of
its dual add up to zero and the inputs of every box weigh as much as its outputs.  Then the sum,
over the boxes of a word, of the total weights of the passive strands before the box is the same
for related words, so it is defined for the morphisms of the word category
(`Autonomous.WordCat.homBoxWeight`).  It tells a box drawn above a strand from the same box
drawn below it.
-/

universe u

open CategoryTheory

namespace Autonomous.WordCat

variable {S : Sig.{u}}

/-- The total weight of the passive strands before the generator of a slab when the generator is
a box, and zero when it is a cup or a cap. -/
def Slab.boxWeight (wt : S.Label → ℤ) (s : Slab S) : ℤ :=
  match s.gen with
  | .box _ => weight wt s.left
  | _ => 0

/-- The sum, over the boxes of a word, of the total weights of the passive strands before the
box. -/
def boxWeight (wt : S.Label → ℤ) (w : List (Slab S)) : ℤ := (w.map (Slab.boxWeight wt)).sum

/-- The empty word has box weight zero. -/
@[simp] theorem boxWeight_nil (wt : S.Label → ℤ) : boxWeight wt ([] : List (Slab S)) = 0 := rfl

/-- The box weight of a word is the box weight of its first slab plus that of the rest. -/
@[simp] theorem boxWeight_cons (wt : S.Label → ℤ) (s : Slab S) (w : List (Slab S)) :
    boxWeight wt (s :: w) = s.boxWeight wt + boxWeight wt w := by
  simp [boxWeight]

/-- The box weight is additive under concatenation of words. -/
@[simp] theorem boxWeight_append (wt : S.Label → ℤ) (w w' : List (Slab S)) :
    boxWeight wt (w ++ w') = boxWeight wt w + boxWeight wt w' := by
  simp [boxWeight]

/-- The weights are balanced: the weights of a label and of its dual add up to zero, and the
inputs of every box weigh as much as its outputs. -/
def IsBalanced (wt : S.Label → ℤ) : Prop :=
  (∀ x, wt x + wt (S.dual x) = 0) ∧ ∀ b : S.Box, weight wt (S.dom b) = weight wt (S.cod b)

/-- For balanced weights the inputs of every generator weigh as much as its outputs. -/
theorem IsBalanced.gen {wt : S.Label → ℤ} (h : IsBalanced wt) (g : Gen S) :
    weight wt g.dom = weight wt g.cod := by
  rcases g with b | x | x
  · exact h.2 b
  · change (0 : ℤ) = wt x + (wt (S.dual x) + 0)
    rw [add_zero, h.1]
  · change wt (S.dual x) + (wt x + 0) = 0
    rw [add_zero, add_comm, h.1]

/-- A basic relation between words keeps the weights of the strands before the boxes. -/
theorem Basic.boxWeight_eq {wt : S.Label → ℤ} (hw : IsBalanced wt) {u v : List (Slab S)}
    (h : Basic u v) : boxWeight wt u = boxWeight wt v := by
  cases h with
  | interchange l m r g g' =>
    have hg := hw.gen g
    rcases g with g | x | x <;> rcases g' with g' | x' | x' <;>
      simp only [boxWeight_cons, boxWeight_nil, Slab.boxWeight, weight_append, hg] <;> ring
  | zig l r x => simp [Slab.boxWeight]
  | zag l r x => simp [Slab.boxWeight]

/-- A rewriting step keeps the weights of the strands before the boxes. -/
theorem Step.boxWeight_eq {wt : S.Label → ℤ} (hw : IsBalanced wt) {w w' : List (Slab S)}
    (h : Step w w') : boxWeight wt w = boxWeight wt w' := by
  obtain ⟨p, q, h⟩ := h
  simp [h.boxWeight_eq hw]

/-- For balanced weights, the sum over the boxes of a morphism of the word category of the total
weights of the passive strands before the box: it is the same for all words of the morphism. -/
def homBoxWeight {wt : S.Label → ℤ} (hw : IsBalanced wt) {X Y : Obj S} (f : X ⟶ Y) : ℤ :=
  Quot.lift (fun w : Word X Y => boxWeight wt w.slabs) (fun _ _ h => h.boxWeight_eq hw) f

end Autonomous.WordCat
