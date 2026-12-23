import Canon.Lemmas.BarNatan.LocalEquivReduction
import Canon.Lemmas.BarNatan.ReidemeisterTwoReduction

/-!
# The chain maps of the second Reidemeister move

The entries `BarNatan.bigonEntry` and `BarNatan.bigonEntryInv` of the chain maps of the second
Reidemeister move, the matrices `(1 - h d) ι` and `ι' (1 - d h)` built from the homotopy `h`
that contracts the circle of the bigon, are the entries of mutually inverse homotopy
equivalences of degree `0` between the brackets of the bigon and of the parallel strands
(`BarNatan.exists_localEquiv_bigon`, `BarNatan.exists_localEquiv_bigon_inv`).
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- **The chain map of the second Reidemeister move is a homotopy equivalence of degree `0`**:
for two oriented tangle diagrams whose underlying diagrams are the bigon and the parallel
strands, the entries `bigonEntry` are those of a homotopy equivalence of degree `0` between
their brackets. -/
theorem exists_localEquiv_bigon {a b c d : Bool} (L L' : OrientedTangleDiagram [a, b, c, d])
    (hL : L.toTangleDiagram = bigon) (hL' : L'.toTangleDiagram = parallel) :
    ∃ E : LocalEquiv L L', HEq E.entry bigonEntry := by
  have hn := OrientedTangleDiagram.numNegative_of_bigon L hL
  have hp := OrientedTangleDiagram.numPositive_of_bigon L hL
  have hn' := OrientedTangleDiagram.numNegative_eq_zero L'
    (congrArg TangleDiagram.numCrossings hL')
  have hp' : L'.numPositive = 0 := by
    have h := L'.numPositive_add_numNegative
    rw [hn', congrArg TangleDiagram.numCrossings hL'] at h
    exact h
  have e : ((L'.numNegative : ℕ) : ℤ) - L.numNegative = -1 := by
    rw [hn, hn']
    rfl
  have hw : ((L.numPositive : ℕ) : ℤ) - L.numNegative = L'.numPositive - L'.numNegative := by
    rw [hn, hn', hp, hp']
    rfl
  obtain ⟨T, st, h1, h2, h3⟩ := L
  obtain ⟨T', st', h1', h2', h3'⟩ := L'
  subst hL hL'
  exact ⟨LocalEquiv.ofMatReduction (e ▸ isMatReduction_bigon) hw, HEq.rfl⟩

/-- **The chain map of the second Reidemeister move that passes a strand over another one is a
homotopy equivalence of degree `0`**: the entries `bigonEntryInv` are those of a homotopy
equivalence of degree `0` from the bracket of the parallel strands to the bracket of the
bigon. -/
theorem exists_localEquiv_bigon_inv {a b c d : Bool} (L L' : OrientedTangleDiagram [a, b, c, d])
    (hL : L.toTangleDiagram = bigon) (hL' : L'.toTangleDiagram = parallel) :
    ∃ E : LocalEquiv L' L, HEq E.entry bigonEntryInv := by
  have hn := OrientedTangleDiagram.numNegative_of_bigon L hL
  have hp := OrientedTangleDiagram.numPositive_of_bigon L hL
  have hn' := OrientedTangleDiagram.numNegative_eq_zero L'
    (congrArg TangleDiagram.numCrossings hL')
  have hp' : L'.numPositive = 0 := by
    have h := L'.numPositive_add_numNegative
    rw [hn', congrArg TangleDiagram.numCrossings hL'] at h
    exact h
  have e : ((L.numNegative : ℕ) : ℤ) - L'.numNegative = - -1 := by
    rw [hn, hn']
    rfl
  have hw : ((L'.numPositive : ℕ) : ℤ) - L'.numNegative = L.numPositive - L.numNegative := by
    rw [hn, hn', hp, hp']
    rfl
  obtain ⟨T, st, h1, h2, h3⟩ := L
  obtain ⟨T', st', h1', h2', h3'⟩ := L'
  subst hL hL'
  exact ⟨LocalEquiv.ofMatReduction (e ▸ isMatReduction_bigon.symm) hw, HEq.rfl⟩

end BarNatan
