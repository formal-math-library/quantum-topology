/-
Rasmussen's invariant of Piccirillo's knot does not vanish.
-/
import Canon.Knot.PiccirilloKnot.Statements
import Canon.Knot.PiccirilloKnot.Proofs.Reduction
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Knot.PiccirilloCycle.Values

/-!
# Rasmussen's invariant of Piccirillo's knot does not vanish

* `Knot.piccirilloKnot_rasmussenInvariant_ne_zero_proved`: Piccirillo's knot `K'` exists and
  `s(K') ≠ 0`.
-/

open scoped Manifold

namespace Knot

open Diagram KhovanovB ColourCycle PiccirilloCycle

/-- The crossings in the order of the tree. -/
def diagramCrossings : List ℕ :=
  [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33, 18, 19, 20, 21, 5, 34, 39, 22, 10,
    11, 51, 50, 49, 38, 37, 23, 36, 24, 30, 29, 12, 53, 43, 17, 1, 35, 4, 2, 48,
    47, 3, 13, 46, 14, 45, 15, 28, 25, 54, 0, 16, 44, 26, 27]

/-- The negative crossings as a state of the diagram. -/
def negativeState : piccirilloKnotDiagram.State := fun c => witnessState c.val

/-- The state on all numbers extends that of the crossings. -/
theorem extendState_negativeState : extendState negativeState = witnessState := by
  funext i
  unfold extendState
  split_ifs with h
  · rfl
  · rw [witnessState, bit_eq_testBit, Nat.testBit_lt_two_pow]
    exact lt_of_lt_of_le (by decide +kernel)
      (Nat.pow_le_pow_right (by norm_num) (show 55 ≤ i from not_lt.1 h))

/-- The colouring follows the arcs and the smoothings of the state. -/
theorem witnessColouring_invariant :
    Invariant (piccirilloPoints.perm negativeState) witnessColouring := by
  have hinv : ∀ x, piccirilloDartPoint (piccirilloPointDart x) = x := by decide +kernel
  have hstep : ∀ x, witnessColouring (piccirilloDartPoint (piccirilloKnotDiagram.edge
      (piccirilloKnotDiagram.smooth negativeState (piccirilloPointDart x)))) =
      witnessColouring x := by decide +kernel
  intro x
  have h : piccirilloPointDart (piccirilloPoints.perm negativeState x) =
      piccirilloKnotDiagram.edge
        (piccirilloKnotDiagram.smooth negativeState (piccirilloPointDart x)) :=
    piccirilloPoints.ι_perm negativeState x
  rw [← hstep x, ← h, hinv]

/-- A knot with the diagram exists. -/
theorem exists_isPiccirilloKnot :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsPiccirilloKnot K := by
  obtain ⟨k, L, hL⟩ := PD.exists_isDiagramOf piccirilloKnotDiagram piccirilloDirection
  obtain rfl : k = 1 :=
    hL.numComponents_eq.symm.trans numComponentsB_piccirilloKnotDiagram
  exact ⟨L.toSphere, piccirilloDirection, hL.toSphere⟩

/-- **Piccirillo's knot has nonzero Rasmussen invariant.**

Route: the published proof reads `s(K') = 2` off the rational Khovanov homology of `K'`, computed
with Bar-Natan's programs, and the bidegrees of the differentials to Lee homology.  Departure: the
computation is replaced by a certificate checked here.  A tree joins tangles of the diagram of
`K'` two at a time (`PiccirilloCycle.isPiece108`, by `ColourCycle.isPiece_node`); it gives a Lee
cycle of high degree (`ColourCycle.sum_edgeSign_rootValue`, `ColourCycle.rootValue_mem_fil`) that
is nonzero at an alternating colouring (`PiccirilloCycle.value108_witness_ne_zero`), so the
greatest grading of a Lee class is at least `3` and `s ≠ 0`
(`rasmussenInvariant_ne_zero_of_colourCycle`).  Lee's computation of her homology is used in the
form of its coordinates at the alternating colourings (`KhovanovB.leeCoordEquiv`): they show that
the cycle is not a boundary.  Her spectral sequence is not needed.  By definition `s` is one less
than the greatest grading, for every diagram (`rasmussenInvariant_eq_of_isDiagramOfSphere`), so
Rasmussen's theorem that Lee homology lies in the gradings `s ± 1` is not needed either.  The
existence is that of a knot with the diagram (`exists_isPiccirilloKnot`). -/
theorem piccirilloKnot_rasmussenInvariant_ne_zero_proved :
    (∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsPiccirilloKnot K) ∧
      ∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        IsPiccirilloKnot K → rasmussenInvariant K ≠ 0 := by
  refine ⟨exists_isPiccirilloKnot, fun K hK => ?_⟩
  have hperm : diagramCrossings.Perm
      (List.range piccirilloKnotDiagram.numCrossings) := by decide +kernel
  have hab : ∀ c : piccirilloKnotDiagram.Crossing,
      piccirilloPointFst c = point 110 (2 * c.val) ∧
        piccirilloPointSnd c = point 110 (2 * c.val + 1) := by decide +kernel
  refine rasmussenInvariant_ne_zero_of_colourCycle
    (rootValue diagramCrossings value108) ?_ ?_ ?_ K hK
  · exact fun s κ _ => sum_edgeSign_rootValue piccirilloPoints isPiece108 hperm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun c => (hab c).1) (fun c => (hab c).2) s κ
  · exact fun s => rootValue_mem_fil piccirilloPoints isPiece108 hperm (by decide +kernel)
      (by decide +kernel) rfl (M := 17) (by decide +kernel) s
  · refine ⟨negativeState, witnessColouring, witnessColouring_invariant, ?_, ?_⟩
    · have h : ∀ c, witnessColouring (piccirilloPointFst c) ≠
          witnessColouring (piccirilloPointSnd c) := by decide +kernel
      exact h
    · rw [rootValue, extendState_negativeState]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun x _ => root_ne_zero _)))
        value108_witness_ne_zero

end Knot
