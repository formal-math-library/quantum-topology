/-
A loop of the half-turn manifold that is not the track of a homotopy from the identity to itself.
-/
import Canon.Lemmas.FloerAnalysis.HalfTurnQuarter
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Convex.PathConnected

/-!
# The screw loop of the half-turn manifold

The track of a base point under a homotopy from the identity to itself commutes with every loop
there.  The loop along half the first axis, which closes up by the screw motion, does not commute
with the loop along the second axis: lifted to space, the two products end at different points.

## Main definitions

* `FloerAnalysis.HalfTurnModel.screwLoop`: the loop along half the first axis.

## Main results

* `FloerAnalysis.HalfTurnModel.not_homotopic_evalAt_screwLoop`: no homotopy from the identity to
  itself has it as track.
-/

open scoped Manifold ContDiff unitInterval
open Manifold

noncomputable section

namespace FloerAnalysis.HalfTurnModel

/-- The screw motion closes the segment along half the first axis to a loop. -/
theorem proj_single_zero : origin = HalfTurn.proj (EuclideanSpace.single 0 (1 / 2)) := by
  rw [origin, ← HalfTurn.proj_screw_eq 0]
  congr 1
  ext i
  fin_cases i <;> simp [HalfTurn.screw_apply]

/-- The lattice closes the segment along the second axis to a loop. -/
theorem proj_add_single_one (z : EuclideanSpace ℝ (Fin 3)) :
    HalfTurn.proj (z + EuclideanSpace.single 1 1) = HalfTurn.proj z :=
  congrArg HalfTurn.mk (FlatTorus.proj_eq_proj_iff.2 fun i =>
    ⟨if i = 1 then -1 else 0, by fin_cases i <;> simp⟩)

/-- The loop along half the first axis. -/
def screwLoop : Path origin origin :=
  ((Path.segment (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single 0 (1 / 2))).map
    HalfTurn.continuous_proj).cast rfl proj_single_zero

/-- The loop along the second axis. -/
def axisLoop : Path origin origin :=
  ((Path.segment (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single 1 1)).map
    HalfTurn.continuous_proj).cast rfl
      ((proj_add_single_one 0).symm.trans (congrArg HalfTurn.proj (zero_add _)))

/-- The loop along the second axis is the image of the segment. -/
theorem axisLoop_apply (t : I) : axisLoop t = HalfTurn.proj (segment t) :=
  congrArg HalfTurn.proj (by simp [Path.segment, segment, AffineMap.lineMap_apply_module])

/-- The two loops do not commute in the fundamental group. -/
theorem not_homotopic_commutator :
    ¬ (axisLoop.trans screwLoop).Homotopic (screwLoop.trans axisLoop) := by
  intro h
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2)
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let A : Path (0 : EuclideanSpace ℝ (Fin 3)) e₀ := Path.segment 0 e₀
  let B : Path (0 : EuclideanSpace ℝ (Fin 3)) e₁ := Path.segment 0 e₁
  have hscrew : Continuous HalfTurn.screw := HalfTurn.rot.continuous.add continuous_const
  let L : Path (0 : EuclideanSpace ℝ (Fin 3)) (HalfTurn.screw e₁) :=
    A.trans ((B.map hscrew).cast (by ext i; fin_cases i <;> simp [e₀, HalfTurn.screw_apply]) rfl)
  let R : Path (0 : EuclideanSpace ℝ (Fin 3)) (e₀ + e₁) :=
    B.trans ((A.map (continuous_add_const e₁)).cast (zero_add _).symm rfl)
  have hR : ∀ t, HalfTurn.proj (R t) = (axisLoop.trans screwLoop) t := fun t => by
    simp only [R, Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht, dif_pos ht]
      rfl
    · rw [dif_neg ht, dif_neg ht]
      exact proj_add_single_one _
  have hL : ∀ t, HalfTurn.proj (L t) = (screwLoop.trans axisLoop) t := fun t => by
    simp only [L, Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht, dif_pos ht]
      rfl
    · rw [dif_neg ht, dif_neg ht]
      exact HalfTurn.proj_screw_eq _
  have e := eq_of_homotopicRel_proj R.toContinuousMap L.toContinuousMap
    (R.source.trans L.source.symm)
    (Nonempty.map (fun H : (axisLoop.trans screwLoop).Homotopy (screwLoop.trans axisLoop) =>
      ContinuousMap.HomotopyRel.cast H (ContinuousMap.ext fun t => (hR t).symm)
        (ContinuousMap.ext fun t => (hL t).symm)) h)
  have e' : (e₀ + e₁) 1 = HalfTurn.screw e₁ 1 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1)
      (R.target.symm.trans (e.trans L.target))
  simp [e₀, e₁, HalfTurn.screw_apply] at e'
  norm_num at e'

/-- No homotopy from the identity of the half-turn manifold to itself moves the image of the
origin around the screw loop. -/
theorem not_homotopic_evalAt_screwLoop
    (F : (ContinuousMap.id HalfTurn).Homotopy (ContinuousMap.id HalfTurn)) :
    ¬ (F.evalAt origin).Homotopic screwLoop := fun hF =>
  not_homotopic_commutator
    (((Path.Homotopic.refl axisLoop).hcomp hF.symm).trans
      ((Path.Homotopic.map_trans_evalAt F axisLoop).trans
        (hF.hcomp (Path.Homotopic.refl axisLoop))))

end FloerAnalysis.HalfTurnModel
