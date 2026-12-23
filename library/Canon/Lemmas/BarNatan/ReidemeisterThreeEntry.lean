import Canon.Lemmas.BarNatan.LocalEquivReduction
import Canon.Lemmas.BarNatan.ReidemeisterThreeReduction
import Canon.Lemmas.BarNatan.TriangleConeIdent

/-!
# The chain maps of the third Reidemeister move

The entries `BarNatan.triangleEntry h` and `BarNatan.triangleEntryInv h` of the chain maps of
the third Reidemeister move, the matrices `(1 - h d) ι (1 - d' h')` and its mirror image built
from the homotopies that contract the circles of the two triangles, are the entries of mutually
inverse homotopy equivalences of degree `0` between the brackets of the two triangles
(`BarNatan.exists_localEquiv_triangle`, `BarNatan.exists_localEquiv_triangle_inv`).
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- **The chain map of the third Reidemeister move is a homotopy equivalence of degree `0`**:
for two oriented tangle diagrams whose underlying diagrams are the two triangles, the entries
`triangleEntry h` are those of a homotopy equivalence of degree `0` between their brackets. -/
theorem exists_localEquiv_triangle {a b c d e f : Bool} (h : Equiv.Perm (Fin 3))
    (L L' : OrientedTangleDiagram [a, b, c, d, e, f])
    (hL : L.toTangleDiagram = triangle h) (hL' : L'.toTangleDiagram = triangle' h) :
    ∃ E : LocalEquiv L L', HEq E.entry (triangleEntry h) := by
  have hn := OrientedTangleDiagram.numNegative_triangle_eq h L L' hL hL'
  have hp : L.numPositive = L'.numPositive := by
    have h1 := L.numPositive_add_numNegative
    have h2 := L'.numPositive_add_numNegative
    have h3 : L.numCrossings = 3 := (congrArg TangleDiagram.numCrossings hL).trans rfl
    have h4 : L'.numCrossings = 3 := (congrArg TangleDiagram.numCrossings hL').trans rfl
    omega
  have e0 : ((L'.numNegative : ℕ) : ℤ) - L.numNegative = 0 := by
    rw [hn]
    exact sub_self _
  have hw : ((L.numPositive : ℕ) : ℤ) - L.numNegative = L'.numPositive - L'.numNegative := by
    rw [hn, hp]
  obtain ⟨T, st, h1, h2, h3⟩ := L
  obtain ⟨T', st', h1', h2', h3'⟩ := L'
  subst hL hL'
  exact ⟨LocalEquiv.ofMatReduction (e0 ▸ isMatReduction_triangle h) hw,
    heq_of_eq (triangleEntry_eq h).symm⟩

/-- **The chain map of the third Reidemeister move, backwards, is a homotopy equivalence of
degree `0`**: the entries `triangleEntryInv h` are those of a homotopy equivalence of degree
`0` from the bracket of the second triangle to the bracket of the first one. -/
theorem exists_localEquiv_triangle_inv {a b c d e f : Bool} (h : Equiv.Perm (Fin 3))
    (L L' : OrientedTangleDiagram [a, b, c, d, e, f])
    (hL : L.toTangleDiagram = triangle h) (hL' : L'.toTangleDiagram = triangle' h) :
    ∃ E : LocalEquiv L' L, HEq E.entry (triangleEntryInv h) := by
  have hn := OrientedTangleDiagram.numNegative_triangle_eq h L L' hL hL'
  have hp : L.numPositive = L'.numPositive := by
    have h1 := L.numPositive_add_numNegative
    have h2 := L'.numPositive_add_numNegative
    have h3 : L.numCrossings = 3 := (congrArg TangleDiagram.numCrossings hL).trans rfl
    have h4 : L'.numCrossings = 3 := (congrArg TangleDiagram.numCrossings hL').trans rfl
    omega
  have e0 : ((L.numNegative : ℕ) : ℤ) - L'.numNegative = -0 := by
    rw [hn, neg_zero]
    exact sub_self _
  have hw : ((L'.numPositive : ℕ) : ℤ) - L'.numNegative = L.numPositive - L.numNegative := by
    rw [hn, hp]
  obtain ⟨T, st, h1, h2, h3⟩ := L
  obtain ⟨T', st', h1', h2', h3'⟩ := L'
  subst hL hL'
  exact ⟨LocalEquiv.ofMatReduction (e0 ▸ (isMatReduction_triangle h).symm) hw, HEq.rfl⟩

end BarNatan
