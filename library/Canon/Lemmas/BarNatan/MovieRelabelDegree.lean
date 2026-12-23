/-
A relabelling of the record of a link diagram keeps the signs of the crossings, and its entries
are homogeneous.
-/
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.MovieLocal
import Canon.Lemmas.BarNatan.MovieRelabel

/-!
# The degrees of the entries of a relabelling

A relabelling of the record of an oriented link diagram renumbers the crossings by a bijection
`e` and turns the numbering of the four darts at each crossing `c` by `r c`.  Turning the darts
by a quarter exchanges the over and the under strand in the record and changes the relative
position of the directions of the two strands, so the sign of every crossing is kept, and with
it the numbers of positive and of negative crossings.  The entries of the chain map of the
relabelling are signed product cobordisms between corresponding states, which have the same
height; hence every entry is homogeneous of the difference of the degree shifts of its two
smoothings.

## Main results

* `BarNatan.OrientedTangleDiagram.IsRelabelling.sign_eq`: a relabelling keeps the sign of every
  crossing.
* `BarNatan.OrientedTangleDiagram.IsRelabelling.numNegative_eq`: it keeps the numbers of negative
  and of positive crossings.
* `BarNatan.relabelEntry_mem_homogeneous`: the entries of a relabelling are homogeneous.
-/

open CategoryTheory

namespace BarNatan

/-- The rule behind the sign of a crossing under a rotation of its darts: if the directions `a`
of the four darts are opposite at opposite darts, and `b` lists the same directions with the
numbering turned by `r`, then the comparison of the first two directions changes exactly when
`r` is odd, which is when the over strand changes its parity. -/
theorem beq_rotate_eq (a b : Fin 4 → Bool) (r : Fin 4) (o : Bool)
    (ha : ∀ p, a (p + 2) = !a p) (hb : ∀ p, b (p + r) = a p) :
    ((b 0 == b 1) != (o != decide (r = 1 ∨ r = 3))) = ((a 0 == a 1) != o) := by
  have hb' : ∀ q, b q = a (q - r) := fun q => by rw [← hb (q - r), sub_add_cancel]
  have ha' : a = ![a 0, a 1, !a 0, !a 1] := by
    funext p
    fin_cases p
    · rfl
    · rfl
    · exact ha 0
    · exact ha 1
  have aux : ∀ (r : Fin 4) (o x y : Bool),
      ((![x, y, !x, !y] (0 - r) == ![x, y, !x, !y] (1 - r)) !=
        (o != decide (r = 1 ∨ r = 3))) = ((x == y) != o) := by decide
  rw [hb' 0, hb' 1, ha']
  exact aux r o (a 0) (a 1)

/-- A relabelling of the record of a link diagram keeps the sign of every crossing. -/
theorem OrientedTangleDiagram.IsRelabelling.sign_eq {X Y : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π)
    (c : Fin X.numCrossings) : Y.sign (e c) = X.sign c := by
  have hb : ∀ p : Fin 4, Y.start (Sum.inr ⟨e c, p + r c⟩) = X.start (Sum.inr ⟨c, p⟩) :=
    fun p => h.2.2.1 (Sum.inr ⟨c, p⟩)
  have key := beq_rotate_eq (fun p => X.start (Sum.inr ⟨c, p⟩))
    (fun q => Y.start (Sum.inr ⟨e c, q⟩)) (r c) (X.oddOver c) (X.start_opp c) hb
  unfold OrientedTangleDiagram.sign
  rw [h.2.1 c, key]

/-- A relabelling of the record of a link diagram keeps the numbers of negative and of positive
crossings. -/
theorem OrientedTangleDiagram.IsRelabelling.numNegative_eq {X Y : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π) :
    Y.numNegative = X.numNegative ∧ Y.numPositive = X.numPositive := by
  constructor
  · unfold OrientedTangleDiagram.numNegative
    refine (Finset.card_equiv e fun c => ?_).symm
    rw [Finset.mem_filter, Finset.mem_filter, h.sign_eq c]
    simp
  · unfold OrientedTangleDiagram.numPositive
    refine (Finset.card_equiv e fun c => ?_).symm
    rw [Finset.mem_filter, Finset.mem_filter, h.sign_eq c]
    simp

/-- The entries of a relabelling are homogeneous of degree `0`: the entry from a state `a` to a
state `a'` is homogeneous of the difference of the degree shifts of the two smoothings. -/
theorem relabelEntry_mem_homogeneous {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (h : X.IsRelabelling Y e r π)
    (a : X.State) (a' : Y.State) :
    relabelEntry e r π a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
      (LocalEquiv.grade X a - LocalEquiv.grade Y a') := by
  by_cases ha : a' = cubeReindex e a
  · subst ha
    rw [relabelEntry_cubeReindex e r π h.1 h.2.1]
    refine zsmul_mem (Cob3l.homMk_mem_homogeneous_of_eq _
      ((Cobordism.degree_ofIso _).trans ?_)) _
    unfold LocalEquiv.grade
    rw [cubeHeight_cubeReindex, h.numNegative_eq.1, h.numNegative_eq.2]
    exact eq_sub_iff_add_eq.2 (zero_add _)
  · rw [relabelEntry_eq_zero e r π ha]
    exact zero_mem _

end BarNatan
