import Canon.Lemmas.FundamentalGroup.FreeLoop
import Mathlib.Analysis.Complex.Circle

/-!
# Loops as maps of the circle

Every loop is the loop run once round some map of the circle.

## Main results

* `exists_circleLoop_eq`: this map.
-/

open Set Topology unitInterval

noncomputable section

namespace FiniteTypeFoundations.Regluing

/-- Every loop is run by a map of the circle. -/
theorem exists_circleLoop_eq {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x) :
    ∃ γ : C(Circle, X), γ 1 = x ∧ ∀ t, FundamentalGroup.circleLoop γ t = p t := by
  let q : C(I, Circle) := ⟨fun t => Circle.exp (2 * Real.pi * t), by fun_prop⟩
  have hq : Function.Surjective q := fun z => by
    let r : ℝ := Complex.arg (z : ℂ) / (2 * Real.pi)
    refine ⟨⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, ?_⟩
    show Circle.exp (2 * Real.pi * (r - ⌊r⌋)) = z
    rw [show 2 * Real.pi * (r - ⌊r⌋) = Complex.arg (z : ℂ) - (⌊r⌋ : ℤ) * (2 * Real.pi) by
      simp only [r]; field_simp, Circle.exp_sub, Circle.exp_arg,
      Circle.exp_int_mul_two_pi, div_one]
  have hquot : IsQuotientMap q :=
    (q.continuous.isClosedMap).isQuotientMap q.continuous hq
  have hfib : Function.FactorsThrough p.toContinuousMap q := fun s t hst => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
    have h : (s : ℝ) - t = m := by
      have hpi := Real.pi_ne_zero
      field_simp at hm
      linarith
    have h1 : -1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 1 :=
      ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
    have hm' : m = -1 ∨ m = 0 ∨ m = 1 := by
      have h2 : (-1 : ℤ) ≤ m ∧ m ≤ 1 := by exact_mod_cast h1
      omega
    rcases hm' with rfl | rfl | rfl
    · obtain rfl : s = 0 := Subtype.ext (by rw [Icc.coe_zero]; push_cast at h; linarith [s.2.1, t.2.2])
      obtain rfl : t = 1 := Subtype.ext (by push_cast at h; simp at h; simp [h])
      exact p.source.trans p.target.symm
    · obtain rfl : s = t := Subtype.ext (by push_cast at h; linarith)
      rfl
    · obtain rfl : s = 1 := Subtype.ext (by rw [Icc.coe_one]; push_cast at h; linarith [s.2.2, t.2.1])
      obtain rfl : t = 0 := Subtype.ext (by push_cast at h; simp at h; simp [h])
      exact p.target.trans p.source.symm
  refine ⟨hquot.lift p.toContinuousMap hfib, ?_, fun t => ?_⟩
  · rw [show (1 : Circle) = q 0 by simp [q]]
    exact (DFunLike.congr_fun (hquot.lift_comp p.toContinuousMap hfib) 0).trans p.source
  · exact DFunLike.congr_fun (hquot.lift_comp p.toContinuousMap hfib) t

end FiniteTypeFoundations.Regluing
