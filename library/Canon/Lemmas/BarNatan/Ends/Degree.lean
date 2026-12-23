/-
The morphism that a planar arc diagram with ends induces from homogeneous morphisms in a hole is
homogeneous.
-/
import Canon.Lemmas.BarNatan.Ends.ActEntry
import Canon.Lemmas.BarNatan.MovieDegree

/-!
# The degree of a morphism placed into a tangle diagram

Bar-Natan's cobordisms are graded, and the operation of a planar arc diagram adds up degrees.
So a morphism in a small disk whose entries are homogeneous, between the smoothings with their
degree shifts, induces a morphism with homogeneous entries between the smoothings of the whole
tangle diagrams, shifted by the same amount.

## Main results

* `BarNatan.grade_composite_pieces`: the degree shift of a state of a composite diagram.
* `BarNatan.OrientedPlanarArcCode.tangleActEntry_mem_homogeneous`: the morphism that a planar arc
  diagram induces from a morphism in its hole `0` keeps the degree.
-/

open CategoryTheory

namespace BarNatan

/-- The number of negative crossings of a composite tangle diagram is the sum of the numbers of
negative crossings of its pieces. -/
theorem OrientedPlanarArcCode.numNegative_composite {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ}
    (J : D.PieceRegion T → Fin m) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (hJ : D.IsRegionGluing T J) :
    (D.composite T J ν hJ).numNegative = ∑ i, (T i).numNegative :=
  D.toPlanarArcCode.toArcDiagram.numNegative_wireActOriented D.toPlanarArcCode.isRegions.1
    D.oriented T

/-- The numbers of negative crossings of a tangle diagram in the hole `0` and of the diagrams in the
other holes. -/
theorem sum_numNegative_withActive {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j)) :
    ∑ i, (withActive L T i).numNegative = L.numNegative + ∑ l, (T l).numNegative :=
  Fin.sum_univ_succ fun i => (withActive L T i).numNegative

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The number of negative crossings of a composite diagram: those of the diagram in the hole
`0` and those of the diagrams in the other holes. -/
theorem numNegative_composite_pieces :
    (D.composite (withActive L T) J ν hJ).numNegative =
      L.numNegative + ∑ l, (T l).numNegative :=
  (D.numNegative_composite (withActive L T) J ν hJ).trans (sum_numNegative_withActive L T)

/-- The number of positive crossings of a composite diagram: those of the diagram in the hole
`0` and those of the diagrams in the other holes. -/
theorem numPositive_composite_pieces :
    (D.composite (withActive L T) J ν hJ).numPositive =
      L.numPositive + ∑ l, (T l).numPositive :=
  (D.toPlanarArcCode.toArcDiagram.numPositive_wireActOriented D.toPlanarArcCode.isRegions.1
    D.oriented (withActive L T)).trans
    (Fin.sum_univ_succ (fun i => (withActive L T i).numPositive))

/-- The height of a state of a composite diagram: that of its state in the hole `0` plus those of
its states in the other holes. -/
theorem cubeHeight_composite_pieces (a : (D.composite (withActive L T) J ν hJ).State) :
    cubeHeight a = @cubeHeight L.Crossing _ (pieceState (withActive L T) a 0) +
      ∑ l : Fin d, cubeHeight (pieceState (withActive L T) a l.succ) :=
  (D.toPlanarArcCode.toArcDiagram.cubeHeight_eq_sum_partState D.toPlanarArcCode.isRegions.1
    (pieces L T) a).trans (Fin.sum_univ_succ _)

/-- The degree shift of a state of a composite diagram: that of its state in the hole `0`, plus
the heights of its states in the other holes and the numbers of positive crossings there, minus
twice the numbers of negative crossings there. -/
theorem grade_composite_pieces (a : (D.composite (withActive L T) J ν hJ).State) :
    LocalEquiv.grade (D.composite (withActive L T) J ν hJ) a =
      LocalEquiv.grade L (pieceState (withActive L T) a 0) +
        ((∑ l : Fin d, cubeHeight (pieceState (withActive L T) a l.succ) : ℕ) : ℤ) +
        ((∑ l, (T l).numPositive : ℕ) : ℤ) -
          2 * ((∑ l, (T l).numNegative : ℕ) : ℤ) := by
  unfold LocalEquiv.grade
  rw [cubeHeight_composite_pieces D T J ν hJ a, numPositive_composite_pieces D T J ν hJ,
    numNegative_composite_pieces D T J ν hJ]
  push_cast
  ring

/-- **The morphism induced by a planar arc diagram keeps the degree.**  If the entry of `f`
from a state `t` to a state `u` is homogeneous of the difference of the degree shifts of the two
smoothings plus `c`, then so are the entries that `D` induces between the states of the two
composite diagrams. -/
theorem OrientedPlanarArcCode.tangleActEntry_mem_homogeneous (c : ℤ)
    (hf : ∀ t u, f t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u + c))
    (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State) :
    D.tangleActEntry f T J ν hJ J' ν' hJ' a a' ∈ Cob3l.homogeneous _ _
      (LocalEquiv.grade (D.composite (withActive L T) J ν hJ) a -
        LocalEquiv.grade (D.composite (withActive L' T) J' ν' hJ') a' + c) := by
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  by_cases hne : ∃ j : Fin d, pieceState (withActive L T) a j.succ ≠
      pieceState (withActive L' T) a' j.succ
  · obtain ⟨j, hj⟩ := hne
    rw [D.tangleActEntry_eq_zero_of_ne f T J ν hJ J' ν' hJ' a a' hj]
    exact zero_mem _
  · push Not at hne
    rw [D.tangleActEntry_eq f T J ν hJ J' ν' hJ' a a']
    unfold wireEntry
    refine zsmul_mem ?_ _
    have hA : Cob3l.homMk (Cobordism.ofMatching
        (D.toPlanarArcCode.toArcDiagram.SameClosedCurve (hD := hD) (pieces L T) ν a)) ∈
        Cob3l.homogeneous _ _ 0 := by
      rw [D.toPlanarArcCode.toArcDiagram.ofMatching_sameClosedCurve hD (pieces L T) ν a]
      exact Cob3l.homMk_mem_homogeneous_of_eq _ (Cobordism.degree_ofIso _)
    have hC : Cob3l.homMk (Cobordism.ofMatching (Function.swap
        (D.toPlanarArcCode.toArcDiagram.SameClosedCurve (hD := hD) (pieces L' T) ν' a'))) ∈
        Cob3l.homogeneous _ _ 0 := by
      rw [Cobordism.ofMatching_swap_eq_ofIso_symm
        (D.toPlanarArcCode.toArcDiagram.closedCurveIso hD (pieces L' T) ν' a')
        (fun l l' => (D.toPlanarArcCode.toArcDiagram.closedCurveIso_loop_eq_iff hD (pieces L' T)
          ν' a' l l').symm)]
      exact Cob3l.homMk_mem_homogeneous_of_eq _ (Cobordism.degree_ofIso _)
    have hB := D.toPlanarArcCode.toArcDiagram.coblMap_mem_homogeneous hD
      (O := fun j => (pieces L T j).smoothing (pieceState (withActive L T) a j))
      (O' := fun j => (pieces L' T j).smoothing (pieceState (withActive L' T) a' j))
      (Fin.cases
        (motive := fun j =>
          Cob3l.of ((pieces L T j).smoothing (pieceState (withActive L T) a j)) ⟶
            Cob3l.of ((pieces L' T j).smoothing (pieceState (withActive L' T) a' j)))
        (f (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0))
        (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
          (pieceState (withActive L T) a j.succ) (pieceState (withActive L' T) a' j.succ)))
      (Fin.cases (LocalEquiv.grade L (pieceState (withActive L T) a 0) -
        LocalEquiv.grade L' (pieceState (withActive L' T) a' 0) + c) (fun _ => 0))
      (fun j => Fin.cases (hf _ _)
        (fun l => cubeDelta_mem_homogeneous (T l).toTangleDiagram _ _) j)
    have key := Cob3l.comp_mem_homogeneous hA (Cob3l.comp_mem_homogeneous hB hC)
    have e1 := grade_composite_pieces D T J ν hJ a
    have e2 := grade_composite_pieces D T J' ν' hJ' a'
    have ht : (∑ l : Fin d, cubeHeight (pieceState (withActive L T) a l.succ)) =
        ∑ l : Fin d, cubeHeight (pieceState (withActive L' T) a' l.succ) :=
      Finset.sum_congr rfl fun l _ => congrArg cubeHeight (hne l)
    have ht' := congrArg (Nat.cast : ℕ → ℤ) ht
    have e : (0 : ℤ) + (∑ j : Fin (d + 1), (Fin.cases (motive := fun _ => ℤ)
        (LocalEquiv.grade L (pieceState (withActive L T) a 0) -
          LocalEquiv.grade L' (pieceState (withActive L' T) a' 0) + c) (fun _ => 0) j : ℤ) + 0) =
        LocalEquiv.grade (D.composite (withActive L T) J ν hJ) a -
          LocalEquiv.grade (D.composite (withActive L' T) J' ν' hJ') a' + c := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_const_zero]
      linarith
    rw [e] at key
    exact key

/-- **The morphism induced by a planar arc diagram keeps the homological degree.**  If the entries
`f` vanish between states of different homological degrees, so do the entries that `D` induces. -/
theorem OrientedPlanarArcCode.tangleActEntry_eq_zero_of_degree
    (hf : ∀ t u, (cubeHeight t : ℤ) - L.numNegative ≠ cubeHeight u - L'.numNegative → f t u = 0)
    (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State)
    (h : (cubeHeight a : ℤ) - (D.composite (withActive L T) J ν hJ).numNegative ≠
      cubeHeight a' - (D.composite (withActive L' T) J' ν' hJ').numNegative) :
    D.tangleActEntry f T J ν hJ J' ν' hJ' a a' = 0 := by
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  by_cases hne : ∃ j : Fin d, pieceState (withActive L T) a j.succ ≠
      pieceState (withActive L' T) a' j.succ
  · obtain ⟨j, hj⟩ := hne
    exact D.tangleActEntry_eq_zero_of_ne f T J ν hJ J' ν' hJ' a a' hj
  · push Not at hne
    have ht : (∑ l : Fin d, cubeHeight (pieceState (withActive L T) a l.succ)) =
        ∑ l : Fin d, cubeHeight (pieceState (withActive L' T) a' l.succ) :=
      Finset.sum_congr rfl fun l _ => congrArg cubeHeight (hne l)
    rw [cubeHeight_composite_pieces D T J ν hJ a, cubeHeight_composite_pieces D T J' ν' hJ' a',
      numNegative_composite_pieces D T J ν hJ, numNegative_composite_pieces D T J' ν' hJ', ht] at h
    refine (D.tangleActEntry_eq f T J ν hJ J' ν' hJ' a a').trans (zsmul_comp_comp_eq_zero _ _ _ ?_)
    refine (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp hD).map_eq_zero _ 0
      (hf (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0) fun h' => h ?_)
    push_cast
    linarith

end Act

end BarNatan
