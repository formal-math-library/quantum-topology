/-
The coderivation of a proper map of fields of degree zero.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Leibniz

/-!
# Coderivations of maps of degree zero

A proper map of fields of degree zero in one place commutes with the permutations of the factors.
So the coderivation that it makes on the observables puts it in each of the arguments.

## Main results

* `BVTheory.IsProperFieldMap.applyAt_reindex`: permutations of the factors.
* `BVTheory.IsProperFieldMap.coderivation_linearInsertion`: the coderivation.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k m : ℕ} {f : ℤ} {U : Set M} {N : FieldOp E} {X : Jet E}

/-- The Koszul sign depends on the degrees of the letters only. -/
theorem koszulSign_congr (π : Equiv.Perm (Fin k)) {α β : Fin k → Fin E.size}
    (h : ∀ i, E.degree (α i) = E.degree (β i)) : koszulSign π α = koszulSign π β := by
  simp only [koszulSign, h]

namespace IsProperFieldMap

variable (hN : IsProperFieldMap N) (h0 : IsHomogeneousFieldMap 0 N)
include hN h0

/-- A map of degree zero in one place after a permutation of the factors. -/
theorem applyAt_reindex (π : Equiv.Perm (Fin k)) (i : Fin k) {s : Kernel E k}
    (hs : IsSmoothKernel s) :
    applyAt 0 N i (reindex π s) = reindex π (applyAt 0 N (π.symm i) s) := by
  funext x α
  have hf := hs.contMDiff_slotField (π.symm i) (x ∘ π) (α ∘ π)
  have hg := (hs.reindex π).contMDiff_slotField i x α
  have hc := (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := koszulSign π α)).smul hf
  have h := h0 _ (hg.sub hc) (α i) (x i) fun y c hc => by
    have e : ∀ j, E.degree (update α i c j) = E.degree (α j) := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self, ← hc, add_zero]
      · rw [update_of_ne hj]
    simp only [Pi.sub_apply, slotField, reindex, koszulSign_congr π e, update_comp_equiv]
    exact sub_self _
  have h1 := congrFun (congrFun (hN.map_sub hg hc) (x i)) (α i)
  refine (applyAt_eq N i _ x α).trans ?_
  rw [zero_mul, zpow_zero, one_mul]
  refine (sub_eq_zero.1 (h1.symm.trans h)).trans ?_
  have e := congrFun (congrFun (hN.map_smul (koszulSign π α) _ hf) (x i)) (α i)
  refine e.trans (congrArg (koszulSign π α * ·) ?_)
  rw [applyAt_eq, zero_mul, zpow_zero, one_mul, comp_apply, comp_apply, π.apply_symm_apply]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The coderivation of a map of degree zero** puts it in each of the arguments. -/
theorem coderivation_linearInsertion (hX : IsClassicalObservable U f X) {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    coderivation 0 (linearInsertion N) X m w = ∑ i, X m (applyAt 0 N i w) := by
  rcases m with _ | m
  · rw [coderivation_linearInsertion_zero hX hw, Finset.univ_eq_empty, Finset.sum_empty]
  obtain ⟨l, hl⟩ : ∃ l, m + 1 = 1 + l := ⟨m, Nat.add_comm m 1⟩
  revert w
  rw [hl]
  intro w hw
  rw [coderivation_linearInsertion_apply hX hw,
    ← sum_shuffles_symm_apply fun j => X (1 + l) (applyAt 0 N j w)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [show degreeTwist 0 w = w from funext fun x => funext fun α => by simp [degreeTwist],
    applyFirst_eq_applyAt, ← (hX.isSymmetric _).apply_reindex (hX.isDistribution _)
      (hX.hasCompactSupportIn _).isCompact_distSupport π (hN.isSmoothKernel_applyAt 0 _ hw),
    ← hN.applyAt_reindex h0 π _ hw]
  refine congrArg (X (1 + l)) (funext fun x => funext fun α => ?_)
  rw [applyAt_eq, applyAt_eq, Finset.filter_false_of_mem fun j _ => by simp [Fin.lt_def],
    Finset.sum_empty]
  rfl

end IsProperFieldMap

end BVTheory
