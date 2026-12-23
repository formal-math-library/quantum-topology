/-
Parallel curves with crossover arrows have the type D structure of a curve with a local system.
-/
import Canon.Lemmas.BorderedFloer.TrainTrack.Transports
import Canon.Lemmas.BorderedFloer.TrainTrack.Valid
import Canon.Lemmas.LinearAlgebra.SimilarTranspose

/-!
# The local system of a train track of parallel curves

The crossover arrows on an arc give a transport along it, and the underlying type D structure of the
train track is made of these transports.  So it is homotopy equivalent to the structure of the
reduced word of the curve with the local system that the arrows define once round the curve.

## Main definitions

* `BorderedFloer.ParallelTrack.transport`: the transport along an arc.

## Main results

* `BorderedFloer.ParallelTrack.hasTransports`: the underlying type D structure.
* `BorderedFloer.ParallelTrack.isHomotopyEquivalent_wordPiece`: it is the structure of the word of
  the curve with the local system of the arrows.
-/

noncomputable section

namespace BorderedFloer.ParallelTrack

open CurveClassification CurvePairing CurveUniqueness TrainTrack

variable {n : ℕ} (T : ParallelTrack n)

/-- The transport along the arc after a crossing, on column vectors. -/
def transport (i : Fin (T.last + 1)) : GL (Fin n) (ZMod 2) where
  val := (arrowMatrix (T.arrows i)).transpose
  inv := (arrowMatrix (T.arrows i).reverse).transpose
  val_inv := by
    have h := arrowMatrix_mul_reverse (l := (T.arrows i).reverse) (by simpa using T.arrow_ne i)
    rw [List.reverse_reverse] at h
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, arrowMatrix_mul_reverse (T.arrow_ne i), Matrix.transpose_one]

/-- The underlying type D structure of the train track has the transports of its arrows. -/
theorem hasTransports {w : Fin (T.last + 1) → ZMod 4} (hw : ∀ i : Fin (T.last + 1),
    T.startSide i = inSide (w i) ∧ T.endSide i = outSide (w (i + 1))) :
    HasTransports w T.transport T.extendedTypeD.underlying := by
  refine ⟨fun x => ?_, fun x y a b => ?_⟩
  · have key : ∀ d : ZMod 4, sideIdem (inSide d) = (d.val : ZMod 2) + 1 := by decide
    exact (congrArg sideIdem (hw x.1).1).trans (key _)
  · have h1 : (T.extendedTypeD.underlying.δ x y).1 a b =
        (Nat.card (T.SquarePath (x, a) (y, b)) : ZMod 2) * if a < b then 1 else 0 := by
      change TrivSqZeroExt.fst (T.matrix (x, a) (y, b)) = _
      rw [matrix, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_natCast]
      split_ifs <;> rfl
    rw [h1, natCast_card_squarePath, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, add_comm]
    simp only [place, arrowsFrom, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true, Prod.mk.injEq, (hw i).1, (hw i).2]
    congr 1 <;> rw [ite_mul, zero_mul, mul_ite, mul_one, mul_zero, ← ite_and] <;>
      exact if_congr (by tauto) rfl rfl

/-- Once round the curve the transports give the local system. -/
theorem prod_transport :
    (List.ofFn T.transport).reverse.prod.1 = T.localSystem.transpose := by
  have h1 : T.localSystem = (List.ofFn fun i => arrowMatrix (T.arrows i)).prod := by
    refine Matrix.ext fun p q => ?_
    rw [localSystem, StrandPath.natCast_card, arrowMatrix, List.map_flatten, List.prod_flatten,
      List.map_map, List.map_ofFn]
    rfl
  rw [h1, Matrix.transpose_list_prod, List.map_ofFn, ← Units.coeHom_apply, map_list_prod,
    List.map_reverse, List.map_ofFn]
  rfl

/-- **The type D structure of the train track is that of the word of its curve**, with any local
system similar to the one that the crossover arrows define once round the curve. -/
theorem isHomotopyEquivalent_wordPiece {w : Fin (T.last + 1) → ZMod 4} (hw : IsReducedWord w)
    (hs : ∀ i : Fin (T.last + 1), T.startSide i = inSide (w i) ∧ T.endSide i = outSide (w (i + 1)))
    {A : GL (Fin n) (ZMod 2)} (hA : ∃ P : GL (Fin n) (ZMod 2), P.1 * T.localSystem = A.1 * P.1) :
    T.extendedTypeD.underlying.IsHomotopyEquivalent (wordPiece hw A) := by
  refine (T.hasTransports hs).isHomotopyEquivalent_wordPiece hw ?_
  obtain ⟨P, hP⟩ := hA
  obtain ⟨Q, hQ⟩ := Matrix.exists_mul_eq_transpose_mul T.localSystem
  have hQ' : Q⁻¹.1 * T.localSystem.transpose = T.localSystem * Q⁻¹.1 := by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hQ, mul_assoc, Units.mul_inv, mul_one]
  refine isConj_iff.2 ⟨P * Q⁻¹, mul_inv_eq_iff_eq_mul.2 (Units.ext ?_)⟩
  rw [Units.val_mul, prod_transport, Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc, hQ',
    ← mul_assoc, hP, mul_assoc]

end BorderedFloer.ParallelTrack
