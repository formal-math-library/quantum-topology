/-
The graph-like vectors of coloured trees in the standard handlebody.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LongitudeProduct
import Canon.Bridge.Proofs.GilmerMasbaum.TreeColourings

/-!
# Graph-like vectors of coloured trees

As for combs: the tree with the same colours whose loops are half the sticks has its loop `j`
multiplied `a j - c j` times by `z j + 2`.  The loops round the holes commute as factors.

## Main definitions

* `Canon.BHMVPlanar.TreeColouring.halfLoops`, `exponent`;
* `Canon.BHMVPlanar.treeGraphVector`.

## Main results

* `Canon.BHMVPlanar.commute_stateMul_loopVector`.
-/

noncomputable section

open Finset Function
open Canon.StrandShift (rowOffset)
open Canon.TL (truncatedCG)

namespace Canon.BHMVPlanar

variable {τ : Bracketing} {m g : ℕ}

namespace TreeColouring

/-- Half the sticks, as loops. -/
def halfLoops (x : TreeColouring τ m g) (t : Fin g) : Fin m :=
  ⟨x.1.2.leafColour t / 2, by
    have h := x.2.2 t t.isLt
    have := (x.1.1 t).isLt
    rw [loopsExt, dif_pos t.isLt, TL.truncatedCG_eq_one_iff] at h
    simp only [Fin.eta] at h
    omega⟩

/-- The exponent of `h` that rescales a tree. -/
def exponent (x : TreeColouring τ m g) : ℕ :=
  ∑ t : Fin g, ((x.1.1 t : ℕ) - x.1.2.leafColour t / 2) +
    (∑ t : Fin g, x.1.2.leafColour t / 2) / 2

end TreeColouring

/-- The tree with loops half the sticks, loop `j` multiplied `a j - c j` times by `z j + 2`. -/
def treeGraphVector (A : ℂˣ) {δ : ℂ} (hδ : δ ≠ 0) (x : TreeColouring τ m g) :
    bhmvStateSpace ℂ A [g] :=
  (List.ofFn fun j : Fin g => (stateMul g ℂ A (loopVector A hδ j) + (2 : ℂ) • 1) ^
      ((x.1.1 j : ℕ) - x.1.2.leafColour j / 2)).prod
    (treeVector A hδ x.halfLoops x.1.2)

variable {A : ℂˣ} {δ : ℂ} (hA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ : δ ≠ 0)
include hA

/-- The loops round two holes commute as factors. -/
theorem commute_stateMul_loopVector (i j : Fin g) :
    Commute (stateMul g ℂ A (loopVector A hδ i)) (stateMul g ℂ A (loopVector A hδ j)) := by
  have key : ∀ i j : Fin g, i < j → ∀ (a : Fin g → ℕ) (f : TL.StableTangle δ),
      stateMul g ℂ A (loopVector A hδ i) (stateMul g ℂ A (loopVector A hδ j)
        (rowVector A hδ a f)) = stateMul g ℂ A (loopVector A hδ j)
          (stateMul g ℂ A (loopVector A hδ i) (rowVector A hδ a f)) := fun i j h a f => by
    have hij : (i : ℕ) < j := h
    simp only [stateMul_loopVector_rowVector hA hδ]
    rw [update_of_ne h.ne, update_of_ne h.ne', update_comm h.ne',
      StrandShift.rowOffset_update_of_le _ _ _ hij.le]
    have hoff := StrandShift.rowOffset_update_of_lt a i (a i + 1) hij
    have hroom : rowOffset a i + 2 * a i ≤ rowOffset a j := by
      rw [← StrandShift.rowOffset_succ a i.isLt]
      exact Finset.sum_le_sum_of_subset (fun t ht => by
        simp only [mem_filter, mem_univ, true_and] at ht ⊢; omega)
    rw [show rowOffset (update a i (a i + 1)) j + a j = rowOffset a j + a j + 2 by omega,
      ← mul_assoc, ← mul_assoc]
    refine congrArg (fun y => rowVector A hδ _ (y * f)) ?_
    have hN : ∀ (N : ℕ) (w : TL.StableTangle δ), (TL.stableStrands δ).sh (N + 2) w *
        (TL.stableStrands δ).cup = (TL.stableStrands δ).cup * (TL.stableStrands δ).sh N w :=
      fun N w => by
        rw [← (TL.stableStrands δ).shift_shift_mul_cup, ← (TL.stableStrands δ).sh_sh
          (i := 2) (j := N) (k := N + 2) (by omega)]
        rfl
    obtain ⟨N, hN'⟩ : ∃ N, rowOffset a j + a j = rowOffset a i + a i + N :=
      ⟨rowOffset a j + a j - (rowOffset a i + a i), by omega⟩
    rw [hN', ← (TL.stableStrands δ).sh_sh (i := rowOffset a i + a i) (j := N) rfl, ← map_mul,
      ← (TL.stableStrands δ).sh_sh (i := rowOffset a i + a i) (j := N + 2)
        (k := rowOffset a i + a i + N + 2) (by omega), ← map_mul,
      hN]
  refine LinearMap.ext fun v => ?_
  have hv := (iSup_range_mkQ_petalVector (g := g) (A := A) hA hδ).ge (Submodule.mem_top (x := v))
  simp only [Module.End.mul_apply]
  induction hv using Submodule.iSup_induction' with
  | mem a w hw =>
    obtain ⟨f, rfl⟩ := hw
    have e : (Submodule.mkQ _).comp (petalVector A δ a) f = rowVector A hδ a (TL.stableOf f) := by
      rw [rowVector, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        TL.stableClose_stableOf]
    rw [e]
    rcases lt_trichotomy i j with h | rfl | h
    · exact key i j h a _
    · rfl
    · exact (key j i h a _).symm
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]

end Canon.BHMVPlanar

end
