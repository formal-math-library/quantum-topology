/-
The integral of the rational surgery formula is the printed pairing with the surgery kernel.
-/
import Canon.Aarhus.SurgeryPairing
import Canon.Lemmas.Aarhus.SurgeryIntegral

/-!
# The surgery pairing and the kernel of the surgery formula

The formal Gaussian integral of the rational surgery formula, taken of a series `C` of open
diagrams without struts, is a power of the exponential of `θ` times the pairing of `C` with
`Ω_x⁻¹ Ω_{x/p} exp (-q x² / 2p)`. The series may have components without legs.

## Main results

* `Aarhus.seriesPairing_completedDiffOp_of_strutless`: an operator of wheels on one side of a
  pairing is multiplication on the other.
* `Aarhus.surgeryPairing_eq_thetaExp_mul_seriesPairing`: the integral as the pairing with the
  kernel.
-/

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts GradedCompletion

variable {C S : FullOpenSpace.Completed ℂ}

/-- An operator of wheels keeps strutless series strutless. -/
theorem completedDiffOp_mem_strutlessSeries (hC : C ∈ FullOpenSpace.strutlessSeries ℂ)
    (W : FullOpenSpace.strutlessSeries ℂ)
    (hW : ∀ m, component (FullOpenSpace.degreePart ℂ) m W.1 ∈ FullOpenSpace.wheelsPart ℂ m) :
    FullOpenSpace.completedDiffOp ℂ W C ∈ FullOpenSpace.strutlessSeries ℂ := fun d => by
  rw [FullOpenSpace.component_completedDiffOp_of_wheelsPart _ hW]
  exact Submodule.sum_mem _ fun m _ => FullOpenSpace.diffOp_mem_strutlessSpan (W.2 m) (hC d)

/-- **An operator of wheels on one side of a pairing with wheels and struts** is multiplication
by its series on the other, for every strutless series. -/
theorem seriesPairing_completedDiffOp_of_strutless (hC : C ∈ FullOpenSpace.strutlessSeries ℂ)
    (W : FullOpenSpace.strutlessSeries ℂ)
    (hW : ∀ m, component (FullOpenSpace.degreePart ℂ) m W.1 ∈ FullOpenSpace.wheelsPart ℂ m)
    (hS : ∀ i, component (FullOpenSpace.degreePart ℂ) i S ∈ FullOpenSpace.wheelsPart ℂ i) (c : ℂ) :
    seriesPairing (FullOpenSpace.completedDiffOp ℂ W C) (S * strutExponential c) =
      seriesPairing C (W.1 * S * strutExponential c) := by
  refine GradedCompletion.ext fun n => ?_
  set d := fun e => component (FullOpenSpace.degreePart ℂ) e C
  set w := fun m => component (FullOpenSpace.degreePart ℂ) m W.1
  set Y := fun f => component (FullOpenSpace.degreePart ℂ) f (S * strutExponential c)
  set T : ℕ → ℕ × ℕ → Space ℂ Empty := fun e z => Space.vertexProj ℂ Empty (2 * n)
    (FullOpenSpace.innerProduct ℂ (d e) (Y z.1 * w z.2)) with hTdef
  have hd : ∀ e, d e ∈ FullOpenSpace.strutlessDegreeSpan ℂ e := fun e =>
    FullOpenSpace.mem_strutlessDegreeSpan (hC e) (component_mem e C)
  have hw : ∀ m, w m ∈ FullOpenSpace.strutlessSpan ℂ := W.2
  have hT : ∀ e z, (4 * n < e ∨ 8 * n < z.1 + z.2) → T e z = 0 := by
    rintro e ⟨f, m⟩ h
    simp only [hTdef, Y, component_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [Finset.mem_antidiagonal] at hz
    simp only at h
    rw [component_strutExponential, mul_smul_comm, smul_mul_assoc, map_smul, map_smul,
      mul_right_comm, vertexProj_innerProduct_mul_right_eq_zero (hd e)
        (SetLike.GradedMul.mul_mem (hS z.1) (hW m)) (by omega), smul_zero]
  have hleft : ∀ e f, Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) e (FullOpenSpace.completedDiffOp ℂ W C)) (Y f)) =
      ∑ m ∈ Finset.range (4 * e + 1), T e (f, m) := fun e f => by
    rw [FullOpenSpace.component_completedDiffOp_of_wheelsPart _ hW, map_sum, LinearMap.sum_apply,
      map_sum]
    exact Finset.sum_congr rfl fun m _ =>
      congrArg _ (FullOpenSpace.innerProduct_diffOp_left (hw m) (hC e) _)
  have hbig : ∀ e f m, 4 * e < m → T e (f, m) = 0 := fun e f m h => by
    have h0 := FullOpenSpace.degreeTerm_diffOp_eq_zero (n := e) (hw m) (component_mem m W.1)
      (component_mem e C) (Or.inl h)
    rw [FullOpenSpace.degreeTerm_diffOp_of_mem_wheelsPart (hW m) (component_mem e C),
      if_pos rfl] at h0
    simp only [hTdef]
    rw [← FullOpenSpace.innerProduct_diffOp_left (hw m) (hC e), h0, map_zero,
      LinearMap.zero_apply, map_zero]
  have hright : ∀ e h, Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ (d e)
      (component (FullOpenSpace.degreePart ℂ) h (S * strutExponential c * W.1))) =
      ∑ z ∈ Finset.antidiagonal h, T e z := fun e h => by
    rw [component_mul, map_sum, map_sum]
  rw [show W.1 * S * strutExponential c = S * strutExponential c * W.1 by
      rw [mul_assoc, mul_comm],
    component_seriesPairing_eq_sum _ _ n (4 * n) (8 * n) fun e f h => (hleft e f).trans
      (Finset.sum_eq_zero fun m _ => hT e (f, m) (by simp only; omega)),
    component_seriesPairing_eq_sum _ _ n (4 * n) (8 * n) fun e f h => (hright e f).trans
      (Finset.sum_eq_zero fun z hz => hT e z (by
        rw [Finset.mem_antidiagonal] at hz
        omega))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl fun f _ => hright e f,
    GradedCompletion.sum_range_sum_antidiagonal_eq_sum_range_sum_range (8 * n) (T e)
      fun z hz => hT e z (Or.inr hz)]
  refine Finset.sum_congr rfl fun f _ => (hleft e f).trans ?_
  rcases le_total (4 * e) (8 * n) with h | h
  · exact Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => hbig e f m (by
      simp only [Finset.mem_range] at hm; omega)
  · exact (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => hT e (f, m) (by
      simp only [Finset.mem_range] at hm ⊢; omega)).symm

/-- **An operator of wheels inside the surgery integral** moves to the kernel, for every strutless
series. -/
theorem seriesPairing_completedDiffOp_mul_scaledWheels_of_strutless
    (hC : C ∈ FullOpenSpace.strutlessSeries ℂ) (W : FullOpenSpace.strutlessSeries ℂ)
    (hW : ∀ m, component (FullOpenSpace.degreePart ℂ) m W.1 ∈ FullOpenSpace.wheelsPart ℂ m)
    (p : ℕ) {q : ℤ} (hq : q ≠ 0) :
    seriesPairing (FullOpenSpace.completedDiffOp ℂ W C * scaledWheels q.natAbs)
        (strutExponential (-(q : ℂ) / (2 * p))) =
      thetaExp (-1 / (48 * p * q)) *
        seriesPairing C (W.1 * scaledWheels p * strutExponential (-(q : ℂ) / (2 * p))) := by
  rw [seriesPairing_mul_scaledWheels_of_strutless (completedDiffOp_mem_strutlessSeries hC W hW) hq,
    seriesPairing_completedDiffOp_of_strutless hC W hW fun i => by
      rw [component_scaledWheels]
      exact Submodule.smul_mem _ _ (FullOpenSpace.component_wheels_mem ℂ i)]

/-- **The surgery pairing is the printed pairing**, up to the exponential of `θ` that the source
writes apart: for every series `C` of open diagrams without struts and every coefficient `p / q`
with `q ≠ 0`, the integral of `Ω̂⁻¹ C ⊔ Ω_{x/q} ⊔ exp (p x² / 2q)` is `exp (-θ / 48pq)` times the
pairing of `C` with `Ω_x⁻¹ Ω_{x/p} exp (-q x² / 2p)`. -/
theorem surgeryPairing_eq_thetaExp_mul_seriesPairing (hC : C ∈ FullOpenSpace.strutlessSeries ℂ)
    (p : ℕ) {q : ℤ} (hq : q ≠ 0) :
    surgeryPairing C p q = thetaExp (-1 / (48 * p * q)) *
      seriesPairing C (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
        strutExponential (-(q : ℂ) / (2 * p))) :=
  seriesPairing_completedDiffOp_mul_scaledWheels_of_strutless hC
    ⟨_, FullOpenSpace.exp_neg_wheelSeries_mem_strutlessSeries ℂ⟩
    (FullOpenSpace.component_exp_neg_wheelSeries_mem ℂ) p hq

end Aarhus

end
