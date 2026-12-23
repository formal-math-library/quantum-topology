import Canon.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.VertexFree

/-!
# Tests of the closing of the line

The closure of the class of a linear diagram is the class of the same diagram on the circle. The
closure is onto, it keeps the degree, and where `2` is invertible, so over a field of
characteristic zero, it is a bijection from `𝒜ˡ` to `𝒜` (Bar-Natan's Lemma 3.1). The closure of
the empty diagram is the unit of `𝒜` and the closure of two linear diagrams put one after the
other is the connected sum of their closures. Two nested chords and two chords side by side have
the same closure; two crossing chords have another.
-/

namespace Jacobi

namespace LineClosureSanity

open TangleDiagram TangleSpace SmallDiagram

section ring

variable (k : Type*) [CommRing k]

/-- The closure of the class of a linear diagram is the class of the same diagram, with the same
list of legs, on the circle. -/
theorem lineClosure_of (D : TangleDiagram Unit) :
    lineClosure k (of k (fun _ : Unit => SiteKind.interval) D)
      = of k (fun _ : Unit => SiteKind.circle) D :=
  _root_.Jacobi.lineClosure_of k D

/-- The closure of the linear diagram with one chord is the chord diagram with one chord, which is
not zero. -/
theorem lineClosure_of_strut_ne_zero [Nontrivial k] :
    lineClosure k (of k (fun _ : Unit => SiteKind.interval) strut) ≠ 0 := by
  rw [_root_.Jacobi.lineClosure_of]
  exact of_ne_zero_of_card_eq_zero k _ strut rfl

/-- Every element of `𝒜` is the closure of an element of `𝒜ˡ`. -/
theorem lineClosure_surjective : Function.Surjective (lineClosure k) :=
  _root_.Jacobi.lineClosure_surjective k

/-- The closure of an element of degree `n` has degree `n`. -/
theorem lineClosure_mem_degreePart (n : ℕ) (x : LineSpace k)
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.interval) n) :
    lineClosure k x ∈ degreePart k (fun _ : Unit => SiteKind.circle) n :=
  _root_.Jacobi.lineClosure_mem_degreePart k hx

/-- Two nested chords and two chords side by side have the same closure: on the circle the one is
the other turned by one leg. -/
theorem lineClosure_of_nestedChords :
    lineClosure k (of k (fun _ : Unit => SiteKind.interval) nestedChords)
      = lineClosure k (of k (fun _ : Unit => SiteKind.interval) parallelChords) :=
  _root_.Jacobi.lineClosure_of_nestedChords k

/-- Two crossing chords and two chords side by side have different closures. -/
theorem lineClosure_of_crossedChords_ne [CharZero k] :
    lineClosure k (of k (fun _ : Unit => SiteKind.interval) crossedChords)
      ≠ lineClosure k (of k (fun _ : Unit => SiteKind.interval) parallelChords) :=
  _root_.Jacobi.lineClosure_of_crossedChords_ne k

end ring

section two

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- Where `2` is invertible the closure is one to one. -/
theorem lineClosure_injective : Function.Injective (lineClosure k) :=
  _root_.Jacobi.lineClosure_injective k

/-- The closure of the empty linear diagram is the unit of the algebra `𝒜`. -/
theorem lineClosure_one : lineClosure k 1 = 1 :=
  _root_.Jacobi.lineClosure_one k

/-- The closure of two linear diagrams put one after the other on the line is the connected sum
of their closures. -/
theorem lineClosure_mul (x y : LineSpace k) :
    lineClosure k (x * y) = lineClosure k x * lineClosure k y :=
  _root_.Jacobi.lineClosure_mul k x y

end two

/-- Over a field of characteristic zero, the setting of the source, the closure is a bijection
from `𝒜ˡ` to `𝒜` (Bar-Natan's Lemma 3.1). -/
theorem lineClosure_bijective (k : Type*) [Field k] [CharZero k] :
    Function.Bijective (lineClosure k) :=
  haveI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  _root_.Jacobi.lineClosure_bijective k

end LineClosureSanity

end Jacobi
