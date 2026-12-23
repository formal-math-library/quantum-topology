/-
Mirror images of words of boxes, cups and caps.
-/
import Canon.CategoryTheory.Dagger.Monoidal
import Canon.Lemmas.Autonomous.WordCat

/-!
# Mirror images of planar diagrams

Let the duality of strands be an involution, and let every box have a mirror image, a box from its
outputs to its inputs.  The mirror image of a word of boxes, cups and caps is the word read
backwards, with the mirror images of the boxes and with caps in place of cups.  It turns the word
category into a dagger monoidal category.

## Main definitions

* `Autonomous.WordCat.Mirror`: mirror images of boxes.

## Main results

* `Autonomous.WordCat.dagger_homMk`: the adjoint of the morphism of a word is that of its mirror
  image.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Autonomous.WordCat

/-- Mirror images of the boxes of some generating data in which the dual of the dual of a strand is
the strand. -/
class Mirror (S : Sig.{u}) where
  /-- The dual of the dual of a strand is the strand. -/
  dual_dual (x : S.Label) : S.dual (S.dual x) = x
  /-- The mirror image of a box. -/
  box : S.Box → S.Box
  /-- The mirror image of the mirror image of a box is the box. -/
  box_box (b : S.Box) : box (box b) = b
  /-- The inputs of the mirror image of a box are its outputs. -/
  dom_box (b : S.Box) : S.dom (box b) = S.cod b

variable {S : Sig.{u}} [Mirror S]

namespace Mirror

/-- The outputs of the mirror image of a box are its inputs. -/
theorem cod_box (b : S.Box) : S.cod (box b) = S.dom b := by
  rw [← dom_box, box_box]

/-- The mirror image of a generator: cups and caps change places. -/
def gen : Gen S → Gen S
  | .box b => .box (box b)
  | .cup x => .cap (S.dual x)
  | .cap x => .cup (S.dual x)

/-- The source of the mirror image of a generator is its target. -/
@[simp] theorem gen_dom (g : Gen S) : (gen g).dom = g.cod := by
  cases g with
  | box b => exact dom_box b
  | _ x => simp [gen, Gen.dom, Gen.cod, dual_dual]

/-- The target of the mirror image of a generator is its source. -/
@[simp] theorem gen_cod (g : Gen S) : (gen g).cod = g.dom := by
  cases g with
  | box b => exact cod_box b
  | _ x => simp [gen, Gen.dom, Gen.cod, dual_dual]

/-- The mirror image of the mirror image of a generator is the generator. -/
@[simp] theorem gen_gen (g : Gen S) : gen (gen g) = g := by
  cases g <;> simp [gen, dual_dual, box_box]

/-- The mirror image of a word of slabs. -/
def word (w : List (Slab S)) : List (Slab S) :=
  (w.map fun s => ⟨s.left, gen s.gen, s.right⟩).reverse

/-- Mirror images reverse the order of composition. -/
@[simp] theorem word_append (w w' : List (Slab S)) : word (w ++ w') = word w' ++ word w := by
  simp [word]

/-- The mirror image of the mirror image of a word is the word. -/
@[simp] theorem word_word (w : List (Slab S)) : word (word w) = w := by
  simp [word, Function.comp_def]

/-- The mirror image of a path from `X` to `Y` is a path from `Y` to `X`. -/
theorem isPath_word {X Y : List S.Label} {w : List (Slab S)} (h : IsPath X w Y) :
    IsPath Y (word w) X := by
  induction w generalizing X with
  | nil => exact h.symm
  | cons s w ih =>
    have h' : IsPath s.tgt [⟨s.left, gen s.gen, s.right⟩] X := by
      simp [IsPath, Slab.src, Slab.tgt, h.1]
    simpa [word] using (ih h.2).append h'

/-- The mirror images of two words related by a rewriting step are related by one, in one of the
two directions. -/
theorem step_word {w w' : List (Slab S)} (h : Step w w') :
    Step (word w) (word w') ∨ Step (word w') (word w) := by
  obtain ⟨p, q, hb⟩ := h
  suffices H : ∀ {u v : List (Slab S)}, Basic u v →
      Basic (word u) (word v) ∨ Basic (word v) (word u) by
    refine (H hb).imp (fun h => ?_) fun h => ?_ <;>
      simpa [List.append_assoc] using Step.mk (word q) (word p) h
  intro u v h
  cases h with
  | interchange l m r g g' =>
    have := Basic.interchange l m r (gen g) (gen g')
    exact .inr (by simpa [word] using this)
  | zig l r x => exact .inl (by simpa [word, gen, dual_dual] using Basic.zag l r (S.dual x))
  | zag l r x => exact .inl (by simpa [word, gen] using Basic.zig l r (S.dual x))

end Mirror

/-- The mirror image of a typed word. -/
def Word.mirror {X Y : Obj S} (w : Word X Y) : Word Y X :=
  ⟨Mirror.word w.slabs, Mirror.isPath_word w.isPath⟩

/-- The adjoint of a planar diagram is its mirror image. -/
instance : DaggerCategory (Obj S) where
  dagger f := Quot.lift (fun w => homMk w.mirror) (fun _ _ h =>
    (Mirror.step_word h).elim (fun h => homMk_sound h) fun h => (homMk_sound h).symm) f
  dagger_id _ := rfl
  dagger_comp f g := by
    induction f using hom_induction with | _ w =>
    induction g using hom_induction with | _ w' =>
    exact homMk_congr (Mirror.word_append _ _)
  dagger_dagger f := by
    induction f using hom_induction with | _ w =>
    exact homMk_congr (Mirror.word_word _)

/-- The adjoint of the morphism of a word is the morphism of its mirror image. -/
theorem dagger_homMk {X Y : Obj S} (w : Word X Y) : (homMk w)† = homMk w.mirror := rfl

/-- The word category is a dagger monoidal category. -/
instance : IsDaggerMonoidal (Obj S) where
  dagger_tensorHom {X₁ Y₁ X₂ Y₂} f g := by
    have hl : (Y₁ ◁ g)† = Y₁ ◁ g† := by
      induction g using hom_induction with | _ w =>
      exact homMk_congr (by
        simp [Word.mirror, Mirror.word, Word.whiskerLeft, Function.comp_def, Slab.addLeft])
    have hr : (f ▷ X₂)† = f† ▷ X₂ := by
      induction f using hom_induction with | _ w =>
      exact homMk_congr (by
        simp [Word.mirror, Mirror.word, Word.whiskerRight, Function.comp_def, Slab.addRight])
    rw [MonoidalCategory.tensorHom_def, DaggerCategory.dagger_comp, hl, hr,
      ← MonoidalCategory.tensorHom_def']
  isUnitary_associator _ _ _ := ⟨rfl, rfl⟩
  isUnitary_leftUnitor _ := ⟨rfl, rfl⟩
  isUnitary_rightUnitor _ := ⟨rfl, rfl⟩

end Autonomous.WordCat
