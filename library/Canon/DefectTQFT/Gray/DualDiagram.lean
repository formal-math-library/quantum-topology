/-
Lines and folds in a stack of parallel surfaces, with their rotations.
-/
import Canon.DefectTQFT.Gray.Diagram

/-!
# Diagrams with folds

The Gray category with duals of a defect theory allows surfaces to bend back. Beside the lines,
a 2-morphism may therefore contain the two bends of an oriented surface. A bend counts as a step
of the diagram: it may not pass another step, and a pair of bends does not cancel.

## Main definitions

* `DefectTQFT.FoldLabel src tgt`: the bends between two words.
* `DefectTQFT.FoldedSequence f g`: sequences of lines and bends.
* `DefectTQFT.FoldedSequence.dagger`: the rotation exchanging source and target.
* `DefectTQFT.FoldedSequence.coev`: the U-shaped fold of a whole word.
* `DefectTQFT.FoldedSequence.zorro`: the two folds in the shape of a Z.
-/

universe u

open CategoryTheory

namespace DefectTQFT

variable {D : DefectData₃.{u}} {a b c : D.D3}

/-- A bend of one oriented surface `x`: it leads from the empty word to the two-letter word
made of `x` with its orientation flipped and then `x`, or back (a birth or a death of the
pair). -/
structure FoldLabel (src tgt : SurfaceWord D a b) : Type u where
  /-- The second of the two parallel pieces of the bent surface. -/
  letter : D.D2 × ℤˣ
  ends_eq : src.letters = [] ∧ tgt.letters = [(letter.1, -letter.2), letter] ∨
    tgt.letters = [] ∧ src.letters = [(letter.1, -letter.2), letter]

/-- The bend seen with source and target exchanged. -/
def FoldLabel.dagger {src tgt : SurfaceWord D a b} (x : FoldLabel src tgt) : FoldLabel tgt src :=
  ⟨x.letter, x.ends_eq.symm⟩

/-- A step in a diagram with folds: a vertex from `src` to `tgt`, drawn as a line that points down, a
vertex from `tgt` to `src` after a half turn, so that its line points up, or a bend. -/
def FoldedLabel (src tgt : SurfaceWord D a b) : Type u :=
  (LineVertex src tgt ⊕ LineVertex tgt src) ⊕ FoldLabel src tgt

namespace FoldedLabel

variable {src tgt : SurfaceWord D a b}

/-- The half turn of a line or bend. -/
def dagger : FoldedLabel src tgt → FoldedLabel tgt src :=
  Sum.map Sum.swap FoldLabel.dagger

theorem dagger_dagger (x : FoldedLabel src tgt) : x.dagger.dagger = x := by
  rcases x with (_ | _) | _ <;> rfl

end FoldedLabel

/-- A 2-morphism of the Gray category with duals of a defect theory: a finite sequence of lines
and bends leading from the word `f` to the word `g`. The lines are the vertices of the computad and
their half turns, so they have either orientation and may also lie alone in a bulk region.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.25
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.18

Convention: a bend's tip is a step like a line: steps in different positions cannot pass each other and two bends do not cancel, as in the free pivotal pre-2-category; the lines are the vertices of (3.4) and their half turns, while the bulk labels adjoined there, being identities, add no step. -/
abbrev FoldedSequence (f g : SurfaceWord D a b) : Type u := StepSequence FoldedLabel f g

/-- The step turned upside down. -/
def Step.dagger {f g : SurfaceWord D a b} (s : Step FoldedLabel f g) : Step FoldedLabel g f where
  start := s.start
  finish := s.finish
  left := s.left
  src := s.tgt
  tgt := s.src
  right := s.right
  gen := s.gen.dagger
  src_eq := s.tgt_eq
  tgt_eq := s.src_eq

theorem Step.dagger_dagger {f g : SurfaceWord D a b} (s : Step FoldedLabel f g) :
    s.dagger.dagger = s := by
  cases s; simp [Step.dagger, FoldedLabel.dagger_dagger]

/-- A sequence with its endpoints replaced by equal words. -/
def StepSequence.copy {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g f' g' : SurfaceWord D a b} (X : StepSequence G f g) (hf : f = f') (hg : g = g') :
    StepSequence G f' g' :=
  hf ▸ hg ▸ X

namespace FoldedSequence

variable {f g h : SurfaceWord D a b}

/-- The dagger dual of a 2-morphism: the cube turned by half a turn about the axis parallel to
the direction in which the surfaces are stacked, so the steps are read in the opposite order and
all lines change their orientation. This holds also for the lines that lie alone in a bulk region:
their labels are folded to a bulk label, which is a word of one letter in (3.4), so they are
vertices like the others.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.40
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.41 -/
def dagger : ∀ {g : SurfaceWord D a b}, FoldedSequence f g → FoldedSequence g f
  | _, .nil => .nil
  | _, .cons X s => (StepSequence.single s.dagger).comp (dagger X)

theorem dagger_comp (X : FoldedSequence f g) : ∀ {h : SurfaceWord D a b}
    (Y : FoldedSequence g h), dagger (StepSequence.comp X Y) =
      StepSequence.comp (dagger Y) (dagger X)
  | _, .nil => (StepSequence.nil_comp _).symm
  | _, .cons Y s => by
      simp only [StepSequence.comp, dagger, dagger_comp X Y]
      exact (StepSequence.comp_assoc _ _ _).symm

theorem dagger_dagger : ∀ {g : SurfaceWord D a b} (X : FoldedSequence f g),
    dagger (dagger X) = X
  | _, .nil => rfl
  | _, .cons X s => by
      rw [dagger, dagger_comp, dagger_dagger X]
      simp [StepSequence.single, StepSequence.comp, dagger, Step.dagger_dagger]

/-- The birth of a bent surface `x`, inside the word `f` reversed and `f` that follow it. -/
def birth (x : D.D2 × ℤˣ) (f : SurfaceWord D (DefectData₃.signedEnd D.target D.source x) b) :
    Step FoldedLabel (f.reverse.comp f)
      (((SurfaceWord.single x).comp f).reverse.comp ((SurfaceWord.single x).comp f)) where
  start := DefectData₃.signedEnd D.target D.source x
  finish := DefectData₃.signedEnd D.target D.source x
  left := f.reverse
  src := SurfaceWord.id _
  tgt := (SurfaceWord.single x).reverse.comp (SurfaceWord.single x)
  right := f
  gen := .inr ⟨x, .inl ⟨rfl, rfl⟩⟩
  src_eq := rfl
  tgt_eq := SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.reverse, SurfaceWord.single])

/-- The U-shape of a word given by its letters. -/
def coevList : ∀ {a b : D.D3} (l : List (D.D2 × ℤˣ)) (h : IsChainFrom D a l b),
    FoldedSequence (SurfaceWord.id b) ((⟨l, h⟩ : SurfaceWord D a b).reverse.comp ⟨l, h⟩)
  | _, _, [], h => by cases h; exact .nil
  | _, _, x :: l, h => StepSequence.comp (coevList l h.2)
      ((StepSequence.single (birth x ⟨l, h.2⟩)).copy rfl (by
        obtain ⟨h₁, h₂⟩ := h
        subst h₁
        rfl))

/-- The fold of a word `f`: the U-shape of all its surfaces, from the empty word to `f` reversed
followed by `f`. The bend of the last surface of `f` is the outermost and is met first.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.25
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39 -/
def coev (f : SurfaceWord D a b) :
    FoldedSequence (SurfaceWord.id b) (f.reverse.comp f) :=
  coevList f.letters f.isChain

/-- The dagger dual of the fold of the reversed word. -/
def ev (f : SurfaceWord D a b) : FoldedSequence (f.comp f.reverse) (SurfaceWord.id a) :=
  (dagger (coev f.reverse)).copy (congrArg (·.comp f.reverse) f.reverse_reverse) rfl

/-- The source 2-morphism `(1_f □ ev_f) ⊗ (coev_f □ 1_f)` of a triangulator, Zorro's Z on the
word `f`: the fold beside `f`, then the opposite fold on the other side of `f`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.26
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.40

Convention: this is the 2-morphism from which the triangulator starts and which is drawn at the south pole of its sphere; the invertible 3-morphism to the straight surfaces is no part of this notion. -/
def zorro (f : SurfaceWord D a b) :
    FoldedSequence (f.comp (SurfaceWord.id b)) ((SurfaceWord.id a).comp f) :=
  StepSequence.comp ((coev f).whiskerLeft f)
    (((ev f).whiskerRight f).copy (SurfaceWord.comp_assoc _ _ _) rfl)

/-- The parallel surfaces of `f`, drawn straight. -/
def straight (f : SurfaceWord D a b) :
    FoldedSequence (f.comp (SurfaceWord.id b)) ((SurfaceWord.id a).comp f) :=
  StepSequence.nil.copy rfl f.comp_id

end FoldedSequence

end DefectTQFT
