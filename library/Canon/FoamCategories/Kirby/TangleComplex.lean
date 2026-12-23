/-
Bar-Natan complexes of planar words of cups, caps and crossings, and of towers of such words.
-/
import Canon.FoamCategories.Kirby.TangleWord
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.SignedCrossing
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift

/-!
# Complexes of towers of planar words

A planar word is a sequence of cups, caps and crossings among straight strands, given by their
places.  Its complex is obtained by stacking the complexes of its pieces in Bar-Natan's category
of dotted cobordisms.  A stage is a planar word with a homological and a quantum shift; a tower
of stages is stacked in the same way.  The shift of a stage with `c` crossings is chosen as half
of `c`, which makes the bracket independent of orientations.

## Main definitions

* `FoamCat.PlanarPiece`, `FoamCat.wordComplex`: pieces and the complex of a planar word.
* `FoamCat.TowerStage`, `FoamCat.towerComplex`: shifted words and the complex of a tower.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- A piece of a planar word: a cup whose legs become the strands `i` and `i + 1`, a cap on these
strands, or their crossing, in which the strand from the bottom `i` is above when `o` holds. -/
abbrev PlanarPiece : Type := ℕ ⊕ ℕ ⊕ (ℕ × Bool)

namespace PlanarPiece

/-- A cup. -/
@[match_pattern] abbrev cup (i : ℕ) : PlanarPiece := .inl i

/-- A cap. -/
@[match_pattern] abbrev cap (i : ℕ) : PlanarPiece := .inr (.inl i)

/-- A crossing. -/
@[match_pattern] abbrev cross (i : ℕ) (o : Bool) : PlanarPiece := .inr (.inr (i, o))

/-- The number of strands above a piece with `n` strands below. -/
def after : PlanarPiece → ℕ → ℕ
  | cup _, n => n + 2
  | cap _, n => n - 2
  | cross _ _, n => n

/-- Whether a piece is a crossing, counted. -/
def crossings : PlanarPiece → ℕ
  | cross _ _ => 1
  | cup _ | cap _ => 0

/-- The piece of a layer of labelled strands. -/
def ofLayer {r : ℕ} (l : TangleLayer r) : PlanarPiece :=
  match l.2.1 with
  | .inl f => f.elim
  | .inr (.inl _) => cap l.1.length
  | .inr (.inr (.inl _)) => cup l.1.length
  | .inr (.inr (.inr (_, _, o))) => cross l.1.length o

end PlanarPiece

/-- The number of strands above a planar word with `n` strands below. -/
def wordAfter : ℕ → List PlanarPiece → ℕ
  | n, [] => n
  | n, p :: w => wordAfter (p.after n) w

variable (k : Type) [CommRing k]

/-- Complexes over shifted dotted smoothings that are bounded above. -/
abbrev TangleKom (n : ℕ) : Type 1 :=
  {K : CochainComplex (Mat_ (ShiftedDotted k n)) ℤ // boundedAbove K}

variable {k}

/-- The complex with no summand. -/
def TangleKom.empty (n : ℕ) : TangleKom k n :=
  ⟨{ X := fun _ => ⟨PEmpty, PEmpty.elim⟩
     d := fun _ _ => 0
     shape := fun _ _ _ => rfl
     d_comp_d' := fun _ _ _ _ _ => Limits.zero_comp },
    0, fun i _ =>
      haveI : IsEmpty (⟨PEmpty, PEmpty.elim⟩ : Mat_ (ShiftedDotted k n)).ι :=
        inferInstanceAs (IsEmpty PEmpty)
      isZero_mat_of_isEmpty _⟩

/-- One smoothing with a shift, in one degree. -/
def TangleKom.single {n : ℕ} (O : Smoothing n) (h q : ℤ) : TangleKom k n :=
  ⟨oneSummand _ h (ShiftedDotted.of k O q), boundedAbove_oneSummand _ _⟩

/-- A complex put on top of another. -/
def TangleKom.stack {a b c : ℕ} (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) :
    TangleKom k (a + c) :=
  ⟨stackComplex (Or.inl rfl) X.1 Y.1 X.2 Y.2, boundedAbove_stackComplex _ _ _⟩

/-- A complex moved up by `h` degrees and by `q` in the quantum degree. -/
def TangleKom.shift {n : ℕ} (h q : ℤ) (X : TangleKom k n) : TangleKom k n :=
  ⟨shiftedComplex (ShiftedDotted.shiftBy k n q) h (Or.inl rfl) X.1,
    boundedAbove_shiftedComplex _ _ _ X.2⟩

variable (k)

/-- The bracket of a piece among `n` strands: one smoothing for a cup or a cap, the unshifted
complex of the crossing for a crossing; a piece with no room among `n` strands, which occurs in
no diagram, gets the empty complex. -/
def pieceComplex (n : ℕ) : (p : PlanarPiece) → TangleKom k (n + p.after n)
  | .cup i =>
    if h : i ≤ n then .single (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupAt i h)) 0 0
    else .empty _
  | .cap i =>
    if h : i + 1 < n then .single (Smoothing.ofDiagram (capDiagram n i h)) 0 0 else .empty _
  | .cross i o =>
    if h : i + 1 < n then
      ⟨signedCrossing k i h (!o) 0 (show (ComplexShape.up ℤ).Rel 0 1 by simp),
        boundedAbove_twoTermOf _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)⟩
    else .empty _

/-- **The Bar-Natan bracket of a planar word** with `n` strands below: the complexes of its
pieces stacked, the first lowest, and straight strands for the empty word.

See more: bar-natan-tangles-cobordisms p.25
See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.10
Convention: p.10's bracket of an unoriented word, the r-th term at height r with shift {r}: an orientation moves it by [−n₋] to p.10's and {n₊−2n₋} to p.26's (one crossing tested), left to the stages' shifts; pieces compose by Eq. (3), upper box first; a piece with no room gives the empty complex. -/
def wordComplex : (n : ℕ) → (w : List PlanarPiece) → TangleKom k (n + wordAfter n w)
  | n, [] => .single (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) 0 0
  | n, p :: w => (wordComplex (p.after n) w).stack (pieceComplex k n p)

/-- A stage of a tower: a homological shift, a quantum shift and a planar word. -/
abbrev TowerStage : Type := ℤ × ℤ × List PlanarPiece

namespace TowerStage

/-- The homological shift. -/
abbrev hShift (s : TowerStage) : ℤ := s.1

/-- The quantum shift. -/
abbrev qShift (s : TowerStage) : ℤ := s.2.1

/-- The word. -/
abbrev word (s : TowerStage) : List PlanarPiece := s.2.2

/-- The number of crossings of a stage. -/
def crossings (s : TowerStage) : ℕ := (s.word.map PlanarPiece.crossings).sum

/-- A word with half of its crossings, rounded down, taken off both degrees. -/
def balanced (w : List PlanarPiece) : TowerStage :=
  let c := (w.map PlanarPiece.crossings).sum
  ⟨-((c / 2 : ℕ) : ℤ), -((c / 2 : ℕ) : ℤ), w⟩

/-- A stage with further shifts. -/
def addShift (h q : ℤ) (s : TowerStage) : TowerStage := ⟨s.hShift + h, s.qShift + q, s.word⟩

/-- The complex of a stage. -/
def toKom (n : ℕ) : (s : TowerStage) → TangleKom k (n + wordAfter n s.word)
  | ⟨h, q, []⟩ => .single (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) h q
  | ⟨h, q, p :: w⟩ => (wordComplex k n (p :: w)).shift h q

end TowerStage

/-- The number of strands above a tower with `n` strands below. -/
def towerAfter : ℕ → List TowerStage → ℕ
  | n, [] => n
  | n, [s] => wordAfter n s.word
  | n, s :: t :: S => towerAfter (wordAfter n s.word) (t :: S)

/-- **The complex of a tower of stages** with `n` strands below: composition of tangles carried
to complexes and repeated.  The bracket of each word is shifted in height and in degree by its
stage, and these are composed one above another, the first lowest, with the sum and the signs of
Equation (3) for two boxes one above the other; with no shifts the tower is the bracket of the
composed word.

See more: bar-natan-tangles-cobordisms p.25
See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.26
See more: rozansky-infinite-torus-braid p.6
Convention: `Cob³/l` is in its dotted form of §11.2, over any ring. The composites are tangle diagrams one above another, not in other arc diagrams; brackets compose by Eq. (3). A crossing's terms are at heights 0 and 1; a stage's formal shifts of height and degree, applied first, move them; no third grading. -/
def towerComplex : (n : ℕ) → (S : List TowerStage) → TangleKom k (n + towerAfter n S)
  | n, [] => .single (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) 0 0
  | n, [s] => s.toKom k n
  | n, s :: t :: S => (towerComplex (wordAfter n s.word) (t :: S)).stack (s.toKom k n)

end FoamCat

end
