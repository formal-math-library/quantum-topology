/-
The four types of faces of the odd Khovanov cube and the sign assignments of types X and Y.
-/
import Canon.Khovanov.Ladybug
import Canon.Khovanov.Odd.Homology

/-!
# Sign assignments of odd Khovanov homology

The two composites of edge maps around a square face of the cube of resolutions commute or
anticommute.  A face on which they are not zero is of type `C` or of type `A` accordingly; the
remaining faces are the ladybug configurations, on which both composites are zero, and they are
of type `X` or of type `Y` by the way their two arrows lie.  A sign assignment prescribes the
parity of every face by its type.

## Main definitions

* `OddKhovanov.Face D`: the square faces of the cube of resolutions.
* `OddKhovanov.IsTypeA`, `IsTypeC`, `IsTypeX`, `IsTypeY`: the types of faces.
* `OddKhovanov.IsTypeXAssignment`, `IsTypeYAssignment`: the two kinds of sign assignment.
* `OddKhovanov.IsAnticommuting`: signs for which every face anticommutes.
-/

noncomputable section

namespace OddKhovanov

open Diagram

universe u

/-- A square face of the cube of resolutions, given by its initial state and the two crossings
that change along it, both with the 0-smoothing in that state.

See more: ors-odd-khovanov-homology p.5
Convention: the unordered pair of crossings is written as `fst < snd` in the numbering of the code, so that each square is one face; which composite is `path` and which `path'` enters neither the types, nor the parity, nor anticommutation. -/
@[ext]
structure Face (D : PD) where
  /-- The initial state. -/
  source : D.State
  /-- The crossing with the smaller number. -/
  fst : D.Crossing
  /-- The crossing with the larger number. -/
  snd : D.Crossing
  /-- The two crossings are written in increasing order, so in particular they differ. -/
  fst_lt_snd : fst < snd
  /-- The first crossing has the 0-smoothing at the start. -/
  source_fst : source fst = false
  /-- The second crossing has the 0-smoothing at the start. -/
  source_snd : source snd = false

namespace Face

variable {D : PD} (f : Face D)

/-- The two crossings of a face differ. -/
theorem fst_ne_snd : f.fst ≠ f.snd :=
  f.fst_lt_snd.ne

/-- The edge from the start that changes the first crossing. -/
def edge₁ : Edge D := ⟨(f.source, f.fst), f.source_fst⟩

/-- The edge that follows `edge₁` and changes the second crossing. -/
def edge₂ : Edge D :=
  ⟨(Function.update f.source f.fst true, f.snd), by
    simp [Function.update_of_ne f.fst_ne_snd.symm, f.source_snd]⟩

/-- The edge from the start that changes the second crossing. -/
def edge₃ : Edge D := ⟨(f.source, f.snd), f.source_snd⟩

/-- The edge that follows `edge₃` and changes the first crossing. -/
def edge₄ : Edge D :=
  ⟨(Function.update f.source f.snd true, f.fst), by
    simp [Function.update_of_ne f.fst_ne_snd, f.source_fst]⟩

/-- The composite along the side of a face that changes the first crossing first, as an
endomorphism of the chain group.

See more: ors-odd-khovanov-homology p.4 -/
def path (R : Type u) [CommRing R] (a : Arrows D) :
    ChainGroup R D →ₗ[R] ChainGroup R D :=
  edgeHom R a f.edge₂ ∘ₗ edgeHom R a f.edge₁

/-- The composite along the side of a face that changes the second crossing first, as an
endomorphism of the chain group.

See more: ors-odd-khovanov-homology p.4 -/
def path' (R : Type u) [CommRing R] (a : Arrows D) :
    ChainGroup R D →ₗ[R] ChainGroup R D :=
  edgeHom R a f.edge₄ ∘ₗ edgeHom R a f.edge₃

/-- The product of the four signs around a face: `1` for an even face, `-1` for an odd one. -/
def sign (ε : Edge D → ℤˣ) : ℤˣ :=
  ε f.edge₁ * ε f.edge₂ * (ε f.edge₃ * ε f.edge₄)

end Face

/-- A face is of type `A` when its two composites are not zero and anticommute.

See more: ors-odd-khovanov-homology p.4
See more: ors-odd-khovanov-homology p.5
Convention: the composites are those over ℤ, as in the source. -/
def IsTypeA {D : PD} (a : Arrows D) (f : Face D) : Prop :=
  f.path ℤ a ≠ 0 ∧ f.path ℤ a = -f.path' ℤ a

/-- A face is of type `C` when its two composites are not zero and commute.

See more: ors-odd-khovanov-homology p.4
See more: ors-odd-khovanov-homology p.5
Convention: the composites are those over ℤ, as in the source. -/
def IsTypeC {D : PD} (a : Arrows D) (f : Face D) : Prop :=
  f.path ℤ a ≠ 0 ∧ f.path ℤ a = f.path' ℤ a

/-- A face is of type `X` when it is a ladybug configuration, so that both composites vanish,
and the ladybug matching pairs the circle at the tail of the first turned arrow with the circle
at the tail of the second.  Each arrow is turned after the surgery along it.

See more: ors-odd-khovanov-homology p.5
Convention: the source tells X from Y by a picture only; X is taken to be the ladybug in which the right pair of `KhovanovB.LadybugMatched` matches the tails of the two counterclockwise-turned arrows, and Y the one in which it matches a tail with a head. -/
def IsTypeX {D : PD} (a : Arrows D) (f : Face D) : Prop :=
  KhovanovB.IsLadybug D f.source f.fst f.snd ∧
    KhovanovB.LadybugMatched D f.source f.fst f.snd
      (D.dartCircle _ (a.turnedTail f.fst)) (D.dartCircle _ (a.turnedTail f.snd))

/-- A face is of type `Y` when it is a ladybug configuration and the ladybug matching pairs the
circle at the tail of each turned arrow with the circle at the head of the other.

See more: ors-odd-khovanov-homology p.5
Convention: Y is the ladybug with tail matched to head by the right pair, the opposite of `IsTypeX`. -/
def IsTypeY {D : PD} (a : Arrows D) (f : Face D) : Prop :=
  KhovanovB.IsLadybug D f.source f.fst f.snd ∧
    KhovanovB.LadybugMatched D f.source f.fst f.snd
      (D.dartCircle _ (a.turnedTail f.fst)) (D.dartCircle _ (a.turnedHead f.snd))

/-- A sign assignment of type X: an assignment of `1` or `-1` to the edges for which the faces
of types `A` and `X` are even and those of types `C` and `Y` are odd.

See more: ors-odd-khovanov-homology p.6 -/
def IsTypeXAssignment {D : PD} (a : Arrows D) (ε : Edge D → ℤˣ) : Prop :=
  ∀ f : Face D, (IsTypeA a f ∨ IsTypeX a f → f.sign ε = 1) ∧
    (IsTypeC a f ∨ IsTypeY a f → f.sign ε = -1)

/-- A sign assignment of type Y: an assignment of `1` or `-1` to the edges for which the faces
of types `A` and `Y` are even and those of types `C` and `X` are odd.

See more: ors-odd-khovanov-homology p.6 -/
def IsTypeYAssignment {D : PD} (a : Arrows D) (ε : Edge D → ℤˣ) : Prop :=
  ∀ f : Face D, (IsTypeA a f ∨ IsTypeY a f → f.sign ε = 1) ∧
    (IsTypeC a f ∨ IsTypeX a f → f.sign ε = -1)

/-- The signs `ε` make every square face of the cube anticommute: the sum of the two signed
composites around each face is zero.  This is what makes the differential square to zero.

See more: ors-odd-khovanov-homology p.6 -/
def IsAnticommuting {D : PD} (a : Arrows D) (ε : Edge D → ℤˣ) : Prop :=
  ∀ f : Face D, ((ε f.edge₁ * ε f.edge₂ : ℤˣ) : ℤ) • f.path ℤ a +
    ((ε f.edge₃ * ε f.edge₄ : ℤˣ) : ℤ) • f.path' ℤ a = 0

end OddKhovanov
