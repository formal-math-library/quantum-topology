/-
The link of some cycles of a drawing.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnStrands
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.DrawnStrand

/-!
# The link of some cycles of a drawing

Slots on different cycles of the permutation of a word give a link of drawn loops.

## Main definitions

* `ShortProofs.SurgeryHQFT.drawnLink`: the link.
-/

open Set Function Braid Braid.ClosedBraid FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (f : Fin m → Fin n)

/-- A power of a permutation that fixes a point is a multiple of the period there. -/
theorem dvd_minimalPeriod_of_zpow_apply_eq {α : Type*} (σ : Equiv.Perm α) (a : α) {z : ℤ}
    (h : (σ ^ z) a = a) : (minimalPeriod σ a : ℤ) ∣ z := by
  have h' := (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := a) (n := z)).1
    (by rw [Equiv.Perm.smul_def]; exact h)
  exact h'

/-- The drawn loops through slots on different cycles, as a link. -/
def drawnLink (hf : ∀ c c', (strandPerm w).SameCycle (f c) (f c') → c = c') :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m where
  toFun c t := drawnLoop w (f c) t
  contMDiff' c := ((contDiff_drawnStrand w (f c)).comp
    (contDiff_const.mul contDiff_id)).contMDiff
  periodic' c t := by
    simp only [drawnLoop_eq_drawnStrand]
    refine (drawnStrand_eq_iff w).2 ⟨minimalPeriod (strandPerm w) (f c), by push_cast; ring, ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, iterate_minimalPeriod]
  mfderiv_ne_zero' c t := by
    have h : deriv (fun s => drawnLoop w (f c) s) t ≠ 0 := by
      have hd := ((contDiff_drawnStrand w (f c)).differentiable (by simp)
        ((minimalPeriod (strandPerm w) (f c) : ℝ) * t)).hasDerivAt.scomp t
          ((hasDerivAt_id t).const_mul ((minimalPeriod (strandPerm w) (f c) : ℝ)))
      show deriv (drawnStrand w (f c) ∘
        fun s => (minimalPeriod (strandPerm w) (f c) : ℝ) * s) t ≠ 0
      rw [hd.deriv]
      exact smul_ne_zero
        (by simpa using (ClosedBraid.minimalPeriod_pos (strandPerm w) (f c)).ne')
        (deriv_drawnStrand_ne_zero w _ _)
    rw [mfderiv_eq_fderiv]
    intro e
    exact h (by rw [← fderiv_apply_one_eq_deriv, e]; rfl)
  injective' i j s t h := by
    rw [drawnLoop_eq_drawnStrand, drawnLoop_eq_drawnStrand] at h
    obtain ⟨z, hz, hk⟩ := (drawnStrand_eq_iff w).1 h
    obtain rfl := hf i j ⟨z, hk⟩
    obtain ⟨q, rfl⟩ : (minimalPeriod (strandPerm w) (f i) : ℤ) ∣ z :=
      dvd_minimalPeriod_of_zpow_apply_eq _ _ hk
    refine ⟨rfl, q, mul_left_cancel₀ (Nat.cast_ne_zero.2
      (ClosedBraid.minimalPeriod_pos (strandPerm w) (f i)).ne') ?_⟩
    push_cast at hz
    linear_combination hz

end ShortProofs.SurgeryHQFT

end
