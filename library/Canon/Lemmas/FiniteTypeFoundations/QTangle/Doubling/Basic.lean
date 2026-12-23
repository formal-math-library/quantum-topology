/-
Words of slabs with marked strands, and the value of a diagram with marked strands doubled.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.SameValue
import Canon.Lemmas.StrandChord.FibreTwist
import Canon.Lemmas.StrandChord.ZigzagDoubling
import Canon.Lemmas.StrandChord.ZigzagUnit

/-!
# Doubled strands

The strands of a word of slabs may be marked. Without the marks this is a word of slabs, and with
every marked strand replaced by two parallel ones it is another. A diagram of the second word is a
*double* of a diagram of the first when its value is that of the first, cabled on the two copies
of every marked strand, up to powers of one series on the two copies, one for each half turn.

## Main definitions

* `FiniteTypeFoundations.markedSig`: signs with marks.
* `FiniteTypeFoundations.plainSlab`, `doubleSlab`: a slab without marks, and doubled.
* `FiniteTypeFoundations.QTangleDecomposition.IsDouble`: a diagram with marked strands doubled.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull fibreTwist component_glue component_pull
  component_zero_eq_one_of_pull_eq_one)
open Autonomous.WordCat (Sig Slab Gen)
open TangleB (RibbonCat)

/-- The data of the ribbon category with marks: a label is a sign and whether the strand is
marked. -/
@[reducible] def markedSig : Sig.{0} where
  Label := Bool × Bool
  dual := ⟨fun s => (!s.1, s.2), fun s => (!s.1, s.2), fun s => by simp, fun s => by simp⟩
  Box := Bool × (Bool × Bool) × (Bool × Bool)
  dom g := [g.2.1, g.2.2]
  cod g := [g.2.2, g.2.1]

/-- The copies of a strand: two for a marked one. -/
def copies (s : Bool × Bool) : List Bool := if s.2 then [s.1, s.1] else [s.1]

/-- A generator without marks. -/
def plainGen : Gen markedSig → Gen RibbonCat.sig
  | .box g => .box (g.1, g.2.1.1, g.2.2.1)
  | .cup s => .cup s.1
  | .cap s => .cap s.1

/-- A slab without marks. -/
def plainSlab (s : Slab markedSig) : Slab RibbonCat.sig :=
  ⟨s.left.map Prod.fst, plainGen s.gen, s.right.map Prod.fst⟩

/-- The crossings of the copies of two strands: each copy of the second strand, from the left,
crosses the copies of the first one, from the right. -/
def doubleBox (p : Bool) (s t : Bool × Bool) : List (Slab RibbonCat.sig) :=
  let X : Gen RibbonCat.sig := .box (p, s.1, t.1)
  match s.2, t.2 with
  | false, false => [⟨[], X, []⟩]
  | true, false => [⟨[s.1], X, []⟩, ⟨[], X, [s.1]⟩]
  | false, true => [⟨[], X, [t.1]⟩, ⟨[t.1], X, []⟩]
  | true, true => [⟨[s.1], X, [t.1]⟩, ⟨[], X, [s.1, t.1]⟩, ⟨[t.1, s.1], X, []⟩, ⟨[t.1], X, [s.1]⟩]

/-- The slabs, read upwards, of a generator with its marked strands doubled. -/
def doubleGen : Gen markedSig → List (Slab RibbonCat.sig)
  | .box g => doubleBox g.1 g.2.1 g.2.2
  | .cup s => if s.2 then [⟨[], .cup s.1, []⟩, ⟨[s.1], .cup s.1, [!s.1]⟩] else [⟨[], .cup s.1, []⟩]
  | .cap s => if s.2 then [⟨[!s.1], .cap s.1, [s.1]⟩, ⟨[], .cap s.1, []⟩] else [⟨[], .cap s.1, []⟩]

/-- The slabs, read upwards, of a slab with its marked strands doubled. -/
def doubleSlab (s : Slab markedSig) : List (Slab RibbonCat.sig) :=
  (doubleGen s.gen).map
    (Slab.addLeft (s.left.flatMap copies) ∘ Slab.addRight (s.right.flatMap copies))

/-- A word of signs without marks. -/
def plainWord : NonAssocWord (Bool × Bool) →* NonAssocWord Bool :=
  WithOne.lift (FreeMagma.lift fun s => NonAssocWord.of s.1)

/-- A word of signs with every marked letter `s` replaced by `(s s)`. -/
def doubleWord : NonAssocWord (Bool × Bool) →* NonAssocWord Bool :=
  WithOne.lift (FreeMagma.lift fun s =>
    if s.2 then NonAssocWord.of s.1 * NonAssocWord.of s.1 else NonAssocWord.of s.1)

/-- The marked signs of a word as slabs read them, `true` for downwards. -/
def markedSigns (w : NonAssocWord (Bool × Bool)) : List (Bool × Bool) :=
  (FreeMonoid.toList (NonAssocWord.toFreeMonoid w)).map fun s => (!s.1, s.2)

/-- The number of the letter of which the letter `i` of the doubled word is a copy. -/
def source : List (Bool × Bool) → ℕ → ℕ
  | [], i => i
  | s :: l, i => if i < (copies s).length then 0 else source l (i - (copies s).length) + 1

/-- The boundary place of which a boundary place of the doubled picture is a copy, `t` and `b`
being the words on the two lines. -/
def sourcePlace (t b : NonAssocWord (Bool × Bool)) (e : Bool × ℕ) : Bool × ℕ :=
  (e.1, source (markedSigns (if e.1 then t else b)) e.2)

namespace QTangleDecomposition

variable {X Y : Type}

/-- The number of half turns of an arc: `1` for a maximum, `-1` for a minimum and `0` for a strand
from one line to the other. -/
def halfTurns (D : QTangleDecomposition X) (x : X) : ℤ :=
  (if (D.entryPlace x).1 then 0 else 1) - if (D.exitPlace x).1 then 1 else 0

variable {R : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq X] [Fintype X] [DecidableEq Y]
  [Fintype Y]

/-- The diagram `D'` is `D` with the marked strands doubled, `t` and `b` being the marked words on
the top and bottom lines: every arc of `D'` runs along one of `D`, and its value is that of `D`
cabled along the copies, with a power of `χ` on the two copies of an arc for its half turns. -/
structure IsDouble (Φ : CompletedChordAlgebra R (Fin 3)) (χ : (CompletedChordAlgebra R (Fin 2))ˣ)
    (t b : NonAssocWord (Bool × Bool)) (D : QTangleDecomposition X) (D' : QTangleDecomposition Y) :
    Prop where
  /-- The top word of `D`. -/
  top : D.top = plainWord t
  /-- The bottom word of `D`. -/
  bottom : D.bottom = plainWord b
  /-- The top word of `D'`. -/
  top' : D'.top = doubleWord t
  /-- The bottom word of `D'`. -/
  bottom' : D'.bottom = doubleWord b
  /-- The diagram `D` has arcs only. -/
  arc : ∀ x, D.closed x = false
  /-- The diagram `D'` has arcs only. -/
  arc' : ∀ y, D'.closed y = false
  /-- The arcs of `D'` lie over those of `D`, and so does the value. -/
  exists_over : ∃ f : Y → X,
    (∀ y, D.entryPlace (f y) = sourcePlace t b (D'.entryPlace y)) ∧
    (∀ y, D.exitPlace (f y) = sourcePlace t b (D'.exitPlace y)) ∧
    D'.withNu Φ D'.numMinima =
      (fibreTwist χ f D.halfTurns).val * pull R (fun y => some (f y)) (D.withNu Φ D.numMinima)

end QTangleDecomposition

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The series `χ` of an associator is invertible. -/
theorem isUnit_foldChi (h : IsAssociator R Φ) : IsUnit (foldChi Φ) := by
  have h0 := component_zero_eq_one_of_pull_eq_one R _ h.delete_zero
  refine GradedCompletion.isUnit_of_component_zero_eq_one _ ?_
  unfold foldChi
  rw [component_glue, GradedCompletion.component_zero_mul, component_pull, component_pull, h0,
    map_one, map_one, one_mul]
  exact ChordAlgebra.glue_one (by decide) _

/-- The series of the two copies of a maximum. -/
def turnUnit (h : IsAssociator R Φ) : (CompletedChordAlgebra R (Fin 2))ˣ := (isUnit_foldChi h).unit

theorem pullU_turnUnit (h : IsAssociator R Φ) :
    pullU R ![some 1, some 0] (turnUnit h) = turnUnit h := by
  refine Units.ext ?_
  show pull R _ (foldChi Φ) = foldChi Φ
  rw [foldChi_eq, foldG_symm h, foldG_symm h]

end FiniteTypeFoundations

end
