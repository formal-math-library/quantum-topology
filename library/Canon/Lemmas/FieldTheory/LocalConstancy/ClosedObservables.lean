/-
Closed observables that take values at given points.
-/
import Canon.Lemmas.FieldTheory.BV.SubstArray
import Canon.Lemmas.FieldTheory.LocalConstancy.ClosedFunctionals
import Canon.Lemmas.FieldTheory.LocalConstancy.PointValue
import Canon.Lemmas.FieldTheory.LocalConstancy.RadialHomotopy

/-!
# Closed observables with values at points

In a theory whose fields of degree `-1` are the constants of a de Rham complex, the value of a field
array at points of a ball, in letters that the linear operator does not take, begins a closed
observable on the ball as soon as it contains all the constants.

## Main results

* `BVTheory.LInfinityTheory.exists_closed_pointValue`: the closed observable.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {Q : FieldOp E}

section Points

variable {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin n)} {α : Fin k → Fin E.size}

/-- A value in letters that the operator does not take is closed. -/
theorem opDerivationSmooth_pointValue (hE : ∀ x, E.proj x = 1) (hQ : IsFieldOperator 1 Q)
    (h : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x i, Q u x (α i) = 0) :
    opDerivationSmooth Q (pointValue p α) = 0 := by
  funext w
  by_cases hw : IsSmoothKernel w
  · rw [opDerivationSmooth_apply _ _ hw]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pointValue, onSmooth_apply _ (hQ.isSmoothKernel_applyAt 1 i hw.parity),
      FieldBundle.projectKernel_eq_self hE, applyAt_eq,
      h _ (hw.parity.contMDiff_slotField i _ _), mul_zero]
  · exact if_neg hw

/-- The average of a value at points over the permutations. -/
theorem factorial_mul_symmetrise_pointValue (hE : ∀ x, E.proj x = 1) {w : Kernel E k}
    (hw : IsSmoothKernel w) :
    (k.factorial : ℝ) * symmetrise (pointValue p α) w = ∑ π, reindex π w p α := by
  simp only [symmetrise, Pi.smul_apply, Finset.sum_apply, permuteFunctional, if_pos hw, smul_eq_mul,
    pointValue, onSmooth_apply _ (hw.reindex _), FieldBundle.projectKernel_eq_self hE]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_mul]

end Points

/-- **A closed observable that takes values at points.**  In a theory with all fields of degree at
least `-1` whose operator sees all derivatives of those of degree `-1`, the sum over the
permutations of the values at points of a ball, in letters that the operator does not take, of
degree at least the number of letters of degree `-1`, is a coefficient of a closed observable on the
ball. -/
theorem LInfinityTheory.exists_closed_pointValue
    (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))) (hE : ∀ x, T.bundle.proj x = 1)
    (hlow : ∀ a, -1 ≤ T.bundle.degree a)
    {L : Fin T.bundle.size → Fin n → Fin T.bundle.size → ℝ}
    (hL0 : ∀ a i b, T.bundle.degree b ≠ 0 → L a i b = 0)
    (hL : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → ∀ a, T.bundle.degree a = -1 →
      ∀ i y, ∑ b, L a i b * (T.bracket 1).toFieldOp u y b =
        fderiv ℝ (fun z => u z a) y (EuclideanSpace.single i 1))
    {r : ℝ} {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin n)} (hp : ∀ i, p i ∈ Metric.ball 0 r)
    {α : Fin k → Fin T.bundle.size} {q : ℤ} (hq : T.bundle.wordDegree α + q = 0)
    (hcard : ((Finset.univ.filter fun a => T.bundle.degree a = -1).card : ℤ) ≤ q)
    (hα : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → ∀ x i,
      (T.bracket 1).toFieldOp u x (α i) = 0) :
    ∃ O, IsClassicalObservable (Metric.ball 0 r) q O ∧ T.ceDifferential O = 0 ∧
      ∀ w : Kernel T.bundle k, IsSmoothKernel w → O k w = ∑ π, reindex π w p α := by
  have hQ := T.isEllipticComplex.isFieldOperator
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  have hχ1 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by
      have := mem_ball_zero_iff.1 hx
      have := le_abs_self r
      rw [mem_closedBall_zero_iff]
      show ‖x‖ ≤ |r| + 1
      linarith)
  have hm := pointValue_mem hp hq
  obtain ⟨O, hO, hdO, hOk⟩ := T.exists_ceDifferential_eq_zero (U := Metric.ball 0 r) (q := q)
    (fun k F hF hQF => by
      obtain ⟨P, hP, e⟩ := exists_opDerivationSmooth_eq hQ T.isEllipticComplex.apply_apply
        (isProperFieldMap_radialHomotopy (L := L) hE χ.contDiff χ.hasCompactSupport)
        (isHomogeneousFieldMap_radialHomotopy hL0) Metric.isOpen_ball
        (keepsCompactsIn_radialHomotopy r) (fun u hu a ha x hx y hy => by
          rw [homotopyRemainder_radialHomotopy hE hQ hlow hL χ.contDiff χ.hasCompactSupport hu ha
            (hχ1 x hx), homotopyRemainder_radialHomotopy hE hQ hlow hL χ.contDiff
              χ.hasCompactSupport hu ha (hχ1 y hy)]) hlow (by omega) hF hQF
      exact ⟨P, by simpa using hP, e⟩)
    (Submodule.smul_mem _ (k.factorial : ℝ)
      (mem_observableTerms_of_slotTerms (symmetrise_mem hm) (isSymmetric_symmetrise _)))
    (by
      have h0 : symmetrise (0 : Functional T.bundle k) = 0 :=
        symmetrise_eq_self (U := Metric.ball 0 r) (q := q) (zero_mem _) fun _ _ _ => rfl
      rw [map_smul, opDerivationSmooth_symmetrise hQ, opDerivationSmooth_pointValue hE hQ hα, h0,
        smul_zero])
  exact ⟨O, hO, hdO, fun w hw => by
    rw [hOk, ← factorial_mul_symmetrise_pointValue hE hw]
    rfl⟩

end BVTheory
