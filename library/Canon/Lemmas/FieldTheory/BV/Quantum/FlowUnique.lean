/-
The flows are determined by their starting values.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Extensionality
import Canon.Lemmas.FieldTheory.BV.Quantum.Rank
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniqueness of the flows

The right hand sides of the flow of interactions and of its linearisation see only coefficients
of lower rank, so the solutions are determined, rank by rank, by their starting values.  The
kernel enters linearly, so a flow along a multiple of a kernel is a reparametrised flow.

## Main results

* `BVTheory.seriesCross_congr₂`: cross terms of interactions see only lower weights.
* `BVTheory.interactionPath_unique`, `BVTheory.observablePath_unique`: uniqueness.
* `BVTheory.contract_smul_kernel`, `BVTheory.seriesCross_smul_kernel`: scaling of the kernel.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- Cross terms of two interactions see only coefficients of lower weight in either factor. -/
theorem seriesCross_congr₂ {K : Kernel E 2} {A A' B B' : Series E} (hA : IsInteraction A)
    (hA' : IsInteraction A') (hB' : IsInteraction B') {i m : ℕ}
    (hAA : ∀ j l, 2 * j + l < 2 * i + m → A j l = A' j l)
    (hBB : ∀ j l, 2 * j + l < 2 * i + m → B j l = B' j l) :
    seriesCross K A B i m = seriesCross K A' B' i m := by
  rw [seriesCross_congr hA hBB]
  simp only [seriesCross, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [jetCross]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := Finset.mem_antidiagonal.mp p.2
  rw [Finset.mem_antidiagonal] at hq
  rcases hB'.eq_zero_or_weight q.2 (1 + p.1.2) with h0 | hw
  · simp only [h0, crossContract_zero_right K (hA.isDistribution _ _),
      crossContract_zero_right K (hA'.isDistribution _ _)]
  · rw [hAA q.1 (1 + p.1.1) (by omega)]

/-- A functional commutes with scalars at every array. -/
theorem IsDistribution.map_smul_all {k : ℕ} {F : Functional E k} (hF : IsDistribution F) (c : ℝ)
    (s : Kernel E k) : F (c • s) = c * F s := by
  by_cases hs : IsAdmissible F s
  · exact hF.map_smul c s hs
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, hF.map_zero, zero_mul]
  · rw [hF.apply_of_not_isAdmissible s hs, mul_zero, hF.apply_of_not_isAdmissible]
    intro ha
    refine hs ⟨?_, ?_⟩
    · have := ha.1.const_smul c⁻¹
      rwa [inv_smul_smul₀ hc] at this
    · refine ha.2.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_distSupport F))
        (inter_subset_inter_left _ ?_)
      have := tsupport_smul_subset_right (fun _ => c⁻¹) (c • s)
      rwa [show (fun x => c⁻¹ • (c • s) x) = s from inv_smul_smul₀ hc s] at this

/-- The contraction is linear in the kernel under scalars. -/
theorem contract_smul_kernel (c : ℝ) (P : Kernel E 2) {m : ℕ} {F : Functional E (2 + m)}
    (hF : IsDistribution F) (w : Kernel E m) : contract (c • P) F w = c * contract P F w := by
  have e : insertKernel (c • P) w = c • insertKernel P w :=
    funext fun x => funext fun α => by simp [insertKernel, mul_assoc]
  rw [contract, contract, e, hF.map_smul_all]
  ring

/-- The cross terms are linear in the kernel under scalars. -/
theorem seriesCross_smul_kernel (c : ℝ) (P : Kernel E 2) {A B : Series E}
    (hA : ∀ i k, IsDistribution (A i k)) (hB : ∀ i k, IsDistribution (B i k)) (i m : ℕ)
    (w : Kernel E m) : seriesCross (c • P) A B i m w = c * seriesCross P A B i m w := by
  simp only [seriesCross, jetCross, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [castFunctional, crossContract, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← mul_left_comm]
  refine congrArg (1 / 2 * ·) ?_
  simp only [tensor]
  rw [← (hA q.1 (1 + p.1.1)).map_smul_all]
  refine congrArg _ (funext fun x => funext fun α => ?_)
  show _ = c * _
  rw [← (hB q.2 (1 + p.1.2)).map_smul_all]
  refine congrArg _ (funext fun y => funext fun β => ?_)
  simp only [reindex, castKernel, insertKernel, Pi.smul_apply, smul_eq_mul]
  ring

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- A difference with derivative zero everywhere is constant. -/
theorem eq_of_hasDerivAt_eq {f g : ℝ → ℝ} {f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : ∀ t, HasDerivAt g (f' t) t) (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  have hd : ∀ t, HasDerivAt (fun t => f t - g t) 0 t := fun t => by
    simpa [Pi.sub_def] using (hf t).sub (hg t)
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [h0, sub_self] at this
  linarith

/-- **The flow of interactions is unique.** -/
theorem interactionPath_unique {P : Kernel E 2} {γ γ' : ℝ → Series E}
    (hγ : ∀ t, IsInteraction (γ t)) (hγ' : ∀ t, IsInteraction (γ' t))
    (hd : ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (hd' : ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ' t i m w) (hbarShift (fun _ => contract P) (γ' t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ' t) (γ' t) i m w) t)
    (h0 : γ 0 = γ' 0) (t : ℝ) : γ t = γ' t := by
  suffices ∀ r i m, seriesRank (i, m) = r → ∀ t, γ t i m = γ' t i m from
    funext fun i => funext fun m => this _ i m rfl t
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro i m hr t
    have hlow : ∀ t j l, seriesRank (j, l) < seriesRank (i, m) → γ t j l = γ' t j l :=
      fun t j l hj => ih _ (hr ▸ hj) j l rfl t
    refine (hγ t).ext_of_testKernel (hγ' t) fun hm w hw =>
      eq_of_hasDerivAt_eq (g := fun t => γ' t i m w) (hd i m hm w hw) (fun s => ?_)
        (congrFun (congrFun (congrFun h0 i) m) w) t
    have e := hd' i m hm w hw s
    rwa [← hbarShift_congr (A := γ s) (hlow s), ← seriesCross_congr₂ (hγ s) (hγ' s) (hγ' s)
      (B := γ s) (fun j l hj => hlow s j l (seriesRank_lt_of_weight_lt hj))
      (fun j l hj => hlow s j l (seriesRank_lt_of_weight_lt hj))] at e

/-- The linearised flow is unique up to a rank below which both paths solve its equation. -/
theorem observablePath_unique_of_rank {P : Kernel E 2} {γ η η' : ℝ → Series E} {N : ℕ}
    (hγ : ∀ t, IsInteraction (γ t))
    (hη : ∀ t i k, IsDistribution (η t i k) ∧ HasCompactSupportIn (η t i k) univ)
    (hη' : ∀ t i k, IsDistribution (η' t i k) ∧ HasCompactSupportIn (η' t i k) univ)
    (hd : ∀ i m, seriesRank (i, m) < N → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t)
    (hd' : ∀ i m, seriesRank (i, m) < N → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η' t i m w)
        (hbarShift (fun _ => contract P) (η' t) i m w + seriesCross P (γ t) (η' t) i m w) t)
    (h0 : ∀ i m, seriesRank (i, m) < N → ∀ w, IsTestKernel w → η 0 i m w = η' 0 i m w)
    {i m : ℕ} (hN : seriesRank (i, m) < N) (t : ℝ) : η t i m = η' t i m := by
  suffices ∀ r, r < N → ∀ i m, seriesRank (i, m) = r → ∀ t, η t i m = η' t i m from
    this _ hN i m rfl t
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr' i m hr t
    have hlow : ∀ t j l, seriesRank (j, l) < seriesRank (i, m) → η t j l = η' t j l :=
      fun t j l hj => ih _ (hr ▸ hj) ((hr ▸ hj).trans hr') j l rfl t
    refine (hη t i m).1.ext_testKernel (hη' t i m).1 (hη t i m).2.isCompact_distSupport
      (hη' t i m).2.isCompact_distSupport fun w hw =>
        eq_of_hasDerivAt_eq (g := fun t => η' t i m w) (hd i m (hr ▸ hr') w hw) (fun s => ?_)
          (h0 i m (hr ▸ hr') w hw) t
    have e := hd' i m (hr ▸ hr') w hw s
    rwa [← hbarShift_congr (A := η s) (hlow s), ← seriesCross_congr (hγ s) (B := η s)
      fun j l hj => hlow s j l (seriesRank_lt_of_weight_lt hj)] at e

/-- **The linearised flow is unique**, coefficient by coefficient up to any rank. -/
theorem observablePath_unique {P : Kernel E 2} {γ η η' : ℝ → Series E} {N : ℕ}
    (hγ : ∀ t, IsInteraction (γ t))
    (hη : ∀ t i k, IsDistribution (η t i k) ∧ HasCompactSupportIn (η t i k) univ)
    (hη' : ∀ t i k, IsDistribution (η' t i k) ∧ HasCompactSupportIn (η' t i k) univ)
    (hd : ∀ i m, ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t)
    (hd' : ∀ i m, ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η' t i m w)
        (hbarShift (fun _ => contract P) (η' t) i m w + seriesCross P (γ t) (η' t) i m w) t)
    (h0 : ∀ i m, seriesRank (i, m) < N → ∀ w, IsTestKernel w → η 0 i m w = η' 0 i m w)
    {i m : ℕ} (hN : seriesRank (i, m) < N) (t : ℝ) : η t i m = η' t i m :=
  observablePath_unique_of_rank hγ hη hη' (fun i m _ => hd i m) (fun i m _ => hd' i m) h0 hN t

end BVTheory
