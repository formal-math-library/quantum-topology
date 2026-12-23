/-
Closed curves in the plane along which the angle about a point increases.
-/
import Canon.Diagram.ClosedBraidDiagram
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Curves with increasing angle

A closed curve whose angle about `O` increases is the graph of a radius over the angle, which
grows by `2πw`, `w ≥ 1`, over a period.  A continuous radius over an interval of `W ≥ 2` turns
which takes one value at both ends takes one value at two angles a turn apart, so a simple closed
curve of this kind turns once.

## Main results

* `Diagram.polarPoint_eq_iff`
* `Diagram.AngleIncreases.exists_radius`
* `Diagram.exists_add_two_pi_eq`
* `Diagram.PlaneDiagram.exists_forall_polarPoint_notMem_crossings`
-/

open Set

namespace Diagram

variable {O : EuclideanSpace ℝ (Fin 2)}

/-- The distance of the point with polar coordinates `(r, a)` about `O` from `O`. -/
theorem norm_polarPoint_sub (O : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    ‖polarPoint O r a - O‖ = r := by
  rw [polarPoint, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, EuclideanSpace.norm_eq,
    Fin.sum_univ_two]
  simp

/-- Two points are equal exactly when their radii are equal and their angles differ by whole
turns. -/
theorem polarPoint_eq_iff {r r' a a' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    polarPoint O r a = polarPoint O r' a' ↔ r = r' ∧ ∃ m : ℤ, a = a' + m * (2 * Real.pi) := by
  constructor
  · intro h
    obtain rfl : r = r' := by
      rw [← norm_polarPoint_sub O hr.le a, h, norm_polarPoint_sub O hr'.le]
    simp only [polarPoint, add_right_inj] at h
    have h' := smul_right_injective (EuclideanSpace ℝ (Fin 2)) hr.ne' h
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h')
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'))
    exact ⟨rfl, m, by linear_combination hm⟩
  · rintro ⟨rfl, m, rfl⟩
    simp [polarPoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Adding whole turns to the angle keeps the point. -/
theorem polarPoint_add_int_mul_two_pi (O : EuclideanSpace ℝ (Fin 2)) (r a : ℝ) (m : ℤ) :
    polarPoint O r (a + m * (2 * Real.pi)) = polarPoint O r a := by
  simp [polarPoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- A curve with increasing angle is a radius over the angle, which grows by `2πw`, `w ≥ 1`, over
a period. -/
theorem AngleIncreases.exists_radius {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : AngleIncreases γ O)
    (hc : Continuous γ) (hp : Function.Periodic γ (2 * Real.pi)) :
    ∃ (θ : ℝ ≃ₜ ℝ) (ψ : ℝ → ℝ) (w : ℕ), 0 < w ∧ StrictMono θ ∧
      (∀ t, θ (t + 2 * Real.pi) = θ t + w * (2 * Real.pi)) ∧ Continuous ψ ∧ (∀ a, 0 < ψ a) ∧
      ∀ t, γ t = polarPoint O (ψ (θ t)) (θ t) := by
  obtain ⟨ρ, θ, hθc, hθ, hγ⟩ := h
  have hdiff : ∀ t, ∃ m : ℤ, θ (t + 2 * Real.pi) = θ t + m * (2 * Real.pi) := fun t =>
    ((polarPoint_eq_iff (hγ _).1 (hγ t).1).1
      (by rw [← (hγ _).2, ← (hγ t).2, hp t])).2
  choose g hg using hdiff
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hgc : Continuous g := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    refine ((hθc.comp (by fun_prop : Continuous fun t : ℝ => t + 2 * Real.pi)).sub hθc).div_const
      (2 * Real.pi) |>.congr fun t => ?_
    simp [hg t]
  have hconst : ∀ t, g t = g 0 := fun t => PreconnectedSpace.constant inferInstance hgc
  have hpos : 0 < g 0 := by
    have h1 := hθ (show (0 : ℝ) < 0 + 2 * Real.pi by linarith)
    rw [hg 0] at h1
    exact_mod_cast (pos_of_mul_pos_left (by linarith : 0 < (g 0 : ℝ) * (2 * Real.pi)) hpi.le)
  obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le hpos.le
  have hstep : ∀ t, θ (t + 2 * Real.pi) = θ t + w * (2 * Real.pi) := fun t => by
    rw [hg t, hconst t, hw, Int.cast_natCast]
  have hiter : ∀ (t : ℝ) (m : ℕ), θ (t + m * (2 * Real.pi)) = θ t + m * (w * (2 * Real.pi)) := by
    intro t m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show t + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = t + m * (2 * Real.pi) + 2 * Real.pi by
        push_cast; ring, hstep, ih]
      push_cast; ring
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hsurj : Function.Surjective θ := fun a => by
    obtain ⟨m, hm⟩ := exists_nat_ge (|a - θ 0| / (2 * Real.pi))
    rw [div_le_iff₀ hpi] at hm
    have hm' : (m : ℝ) * (2 * Real.pi) ≤ m * (w * (2 * Real.pi)) := by
      have := mul_nonneg (mul_nonneg m.cast_nonneg (sub_nonneg.2 hw1)) hpi.le
      nlinarith
    have h1 : θ (-(m * (2 * Real.pi))) = θ 0 - m * (w * (2 * Real.pi)) := by
      have h2 := hiter (-(m * (2 * Real.pi))) m
      rw [neg_add_cancel] at h2
      linarith
    have h2 := hiter 0 m
    rw [zero_add] at h2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc
      (show -((m : ℝ) * (2 * Real.pi)) ≤ m * (2 * Real.pi) by nlinarith [m.cast_nonneg (α := ℝ)])
      hθc.continuousOn (show a ∈ Icc _ _ from
        ⟨by rw [h1]; linarith [neg_abs_le (a - θ 0)], by rw [h2]; linarith [le_abs_self (a - θ 0)]⟩)
    exact ⟨t, ht⟩
  let e : ℝ ≃ₜ ℝ := (hθ.orderIsoOfSurjective θ hsurj).toHomeomorph
  refine ⟨e, fun a => ‖γ (e.symm a) - O‖, w, by omega, hθ, hstep,
    ((hc.comp e.symm.continuous).sub continuous_const).norm, fun a => ?_, fun t => ?_⟩
  · dsimp only
    rw [(hγ _).2, norm_polarPoint_sub O (hγ _).1.le]
    exact (hγ _).1
  · dsimp only
    rw [e.symm_apply_apply]
    conv_rhs => rw [(hγ t).2, norm_polarPoint_sub O (hγ t).1.le]
    exact (hγ t).2

/-- A continuous function over at least two turns with equal values at the ends takes one value
at two angles a turn apart. -/
theorem exists_add_two_pi_eq {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} {W : ℕ} (hW : 1 ≤ W)
    (hper : f (a + W * (2 * Real.pi)) = f a) :
    ∃ x, a ≤ x ∧ x + 2 * Real.pi ≤ a + W * (2 * Real.pi) ∧ f (x + 2 * Real.pi) = f x := by
  set h : ℝ → ℝ := fun x => f (x + 2 * Real.pi) - f x with hh
  have hsum : ∑ m ∈ Finset.range W, h (a + m * (2 * Real.pi)) = 0 := by
    have := Finset.sum_range_sub (fun m : ℕ => f (a + m * (2 * Real.pi))) W
    simp only [hper, Nat.cast_zero, zero_mul, add_zero, sub_self] at this
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) this
    simp only [hh, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  obtain ⟨i, hi, hi'⟩ := Finset.exists_le_of_sum_le hne
    (f := fun m : ℕ => h (a + m * (2 * Real.pi))) (g := fun _ => (0 : ℝ)) (by simp [hsum])
  obtain ⟨j, hj, hj'⟩ := Finset.exists_le_of_sum_le hne
    (g := fun m : ℕ => h (a + m * (2 * Real.pi))) (f := fun _ => (0 : ℝ)) (by simp [hsum])
  have hcont : Continuous h := by fun_prop
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc (hcont.continuousOn
    (s := uIcc (a + i * (2 * Real.pi)) (a + j * (2 * Real.pi))))
    (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inl ⟨hi', hj'⟩))
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hsub : uIcc (a + i * (2 * Real.pi)) (a + j * (2 * Real.pi)) ⊆
      Icc a (a + (W - 1) * (2 * Real.pi)) := by
    have key : ∀ m ∈ Finset.range W,
        a + (m : ℝ) * (2 * Real.pi) ∈ Icc a (a + (W - 1) * (2 * Real.pi)) := fun m hm => by
      have hm' : (m : ℝ) + 1 ≤ W := by exact_mod_cast Finset.mem_range.1 hm
      exact ⟨by nlinarith [m.cast_nonneg (α := ℝ)], by nlinarith⟩
    exact uIcc_subset_Icc (key i hi) (key j hj)
  have hxI := hsub hx
  exact ⟨x, hxI.1, by linarith [hxI.2], sub_eq_zero.1 hx0⟩

/-- Some ray from every point passes through no crossing of a diagram. -/
theorem PlaneDiagram.exists_forall_polarPoint_notMem_crossings {k : ℕ} (D : PlaneDiagram k)
    (O : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : ℝ, ∀ r, 0 < r → polarPoint O r φ ∉ D.crossings := by
  have hbad : (⋃ p ∈ D.crossings,
      {φ : ℝ | φ ∈ Ico 0 (2 * Real.pi) ∧ ∃ r, 0 < r ∧ polarPoint O r φ = p}).Finite := by
    refine D.finite_crossings.biUnion fun p _ => Set.Subsingleton.finite ?_
    rintro a ⟨ha, r, hr, rfl⟩ b ⟨hb, r', hr', e⟩
    obtain ⟨-, m, hm⟩ := (polarPoint_eq_iff hr' hr).1 e
    have h1 : (m : ℝ) < 1 := by
      by_contra hc
      nlinarith [ha.1, hb.2, Real.pi_pos, not_lt.1 hc]
    have h2 : -1 < (m : ℝ) := by
      by_contra hc
      nlinarith [ha.2, hb.1, Real.pi_pos, not_lt.1 hc]
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    obtain rfl : m = 0 := by omega
    simpa using hm.symm
  obtain ⟨φ, hφ, hφb⟩ := (Ico_infinite Real.two_pi_pos).exists_notMem_finite hbad
  exact ⟨φ, fun r hr hc => hφb (mem_biUnion hc ⟨hφ, r, hr, rfl⟩)⟩

end Diagram
