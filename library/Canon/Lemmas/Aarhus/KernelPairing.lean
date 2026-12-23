/-
Low degrees of the pairing of the wheels element with the kernels of rational surgery.
-/
import Canon.Lemmas.Aarhus.SeriesPairingValues
import Canon.Lemmas.Aarhus.SurgeryPairing

/-!
# The pairing of `Ω` with wheels and a strut in low degrees

For the kernel `exp (t ∑ b_m ω_m) ⊔ Ω_{x/p} ⊔ exp (c x²)`, of which the kernel of rational
surgery is the case `t = -1`.

## Main results

* `Aarhus.component_zero_wheelsKernelPairing`, `Aarhus.component_one_wheelsKernelPairing`: the
  pairing begins with `1` and has `c / 24` times theta in degree one.
* `Aarhus.component_two_wheelsKernelPairing_ne`: degree two sees the exponent `t`.
-/

noncomputable section

namespace Aarhus

open Jacobi GradedCompletion

/-- The kernel with the exponent `t` has at least as many legs as vertices. -/
theorem component_wheelsKernel_mem (t : ℂ) (p : ℕ) (c : ℂ) (d : ℕ) :
    component (FullOpenSpace.degreePart ℂ) d
      (GradedCompletion.exp (t • FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
        strutExponential c) ∈ leggyPart d :=
  component_mul_mem_leggyPart (fun i => wheelsPart_le_leggyPart i (by
    simpa using component_seifertWheels_mem t ![p] i)) (component_strutExponential_mem c) d

/-- The first three terms of the kernel. -/
theorem component_wheelsKernel (t : ℂ) (p : ℕ) (c : ℂ) :
    component (FullOpenSpace.degreePart ℂ) 0
        (GradedCompletion.exp (t • FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
          strutExponential c) = 1 ∧
      component (FullOpenSpace.degreePart ℂ) 1
        (GradedCompletion.exp (t • FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
          strutExponential c) = c • FullOpenSpace.cls ℂ SmallDiagram.strut.graph ∧
      component (FullOpenSpace.degreePart ℂ) 2
        (GradedCompletion.exp (t • FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
          strutExponential c) = component (FullOpenSpace.degreePart ℂ) 2 (strutExponential c) +
            ((t + (p : ℂ)⁻¹ ^ 2) / 48) • FullOpenSpace.wheel ℂ 2 := by
  obtain ⟨g1, g2⟩ := component_two_seifertWheels t ![p]
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, Matrix.cons_val_fin_one] at g1 g2
  set X := GradedCompletion.exp (t • FullOpenSpace.wheelSeries ℂ) * scaledWheels p
  have g0 : component (FullOpenSpace.degreePart ℂ) 0 X = 1 := by
    rw [component_zero_mul, component_zero_exp, component_scaledWheels, pow_zero, one_smul,
      FullOpenSpace.component_zero_wheels, one_mul]
  have e0 : component (FullOpenSpace.degreePart ℂ) 0 (strutExponential c) = 1 := by
    rw [strutExponential, component_zero_exp]
  have e1 : component (FullOpenSpace.degreePart ℂ) 1 (strutExponential c) =
      c • FullOpenSpace.cls ℂ SmallDiagram.strut.graph := by
    rw [strutExponential, component_one_exp, component_ofHomogeneous_self]
  refine ⟨by rw [component_zero_mul, g0, e0, one_mul], ?_, ?_⟩
  · rw [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp only [zero_add, g0, g1, e0, e1, one_mul, zero_mul, add_zero]
  · rw [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [zero_add, Nat.reduceAdd, g0, g1, g2, e0, one_mul, zero_mul, mul_one]

/-- The pairing begins with `1`. -/
theorem component_zero_wheelsKernelPairing (t : ℂ) (p : ℕ) (c : ℂ) :
    component (Space.degreePart ℂ) 0 (seriesPairing (FullOpenSpace.wheels ℂ)
      (GradedCompletion.exp (t • FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
        strutExponential c)) = 1 := by
  rw [component_seriesPairing (FullOpenSpace.component_wheels_mem ℂ)
    (component_wheelsKernel_mem t p c), show 2 * 0 + 1 = 1 from rfl, Finset.sum_range_one,
    (component_wheelsKernel t p c).1, FullOpenSpace.component_zero_wheels, innerProduct_one_one]
  exact Space.vertexProj_of_mem ℂ 0 (Space.one_mem_trivalentPart ℂ)

/-- In degree one the strut glues the wheel with two spokes. -/
theorem component_one_wheelsKernelPairing (t : ℂ) (p : ℕ) (c : ℂ) :
    component (Space.degreePart ℂ) 1 (seriesPairing (FullOpenSpace.wheels ℂ)
      (GradedCompletion.exp (t • FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
        strutExponential c)) = (c / 24) • Diagram.theta.cls ℂ := by
  rw [component_seriesPairing (FullOpenSpace.component_wheels_mem ℂ)
    (component_wheelsKernel_mem t p c), (component_wheelsKernel t p c).2.1, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    FullOpenSpace.component_zero_wheels, FullOpenSpace.component_one_wheels,
    FullOpenSpace.component_two_wheels]
  simp only [map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply, zero_add,
    innerProduct_one_strut, innerProduct_wheel_two_strut, smul_zero, smul_smul]
  rw [Space.vertexProj_of_mem ℂ (2 * 1) (Space.cls_mem_trivalentPart ℂ Diagram.theta)]
  congr 1
  ring

/-- Degree two sees the exponent of the wheels element in the kernel. -/
theorem component_two_wheelsKernelPairing_ne {t u : ℂ} (htu : t ≠ u) (p : ℕ) (c : ℂ) :
    component (Space.degreePart ℂ) 2 (seriesPairing (FullOpenSpace.wheels ℂ)
        (GradedCompletion.exp (t • FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
          strutExponential c)) ≠
      component (Space.degreePart ℂ) 2 (seriesPairing (FullOpenSpace.wheels ℂ)
        (GradedCompletion.exp (u • FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
          strutExponential c)) := by
  intro h
  rw [component_seriesPairing (FullOpenSpace.component_wheels_mem ℂ)
      (component_wheelsKernel_mem t p c), component_seriesPairing
      (FullOpenSpace.component_wheels_mem ℂ) (component_wheelsKernel_mem u p c),
    (component_wheelsKernel t p c).2.2, (component_wheelsKernel u p c).2.2] at h
  have h0 : ∀ i, i ≠ 2 → FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) i (FullOpenSpace.wheels ℂ))
      (FullOpenSpace.wheel ℂ 2) = 0 := by
    intro i hi
    have := FullOpenSpace.component_wheels_mem ℂ i
    generalize component (FullOpenSpace.degreePart ℂ) i (FullOpenSpace.wheels ℂ) = y at this ⊢
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, -, rfl⟩ := hx
      rw [FullOpenSpace.wheel, ← FullOpenSpace.cls_fin, ← FullOpenSpace.cls_fin,
        innerProduct_cls_cls_eq_sum]
      refine Finset.sum_eq_zero fun φ _ => absurd (Fintype.card_congr φ) ?_
      simpa using hi
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => simp [ha]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  simp only [map_add, map_smul, add_sub_add_left_eq_sub, ← sub_smul] at h
  rw [Finset.sum_eq_single 2 (fun i _ hi => by rw [h0 i hi, map_zero, smul_zero])
      (fun hn => absurd (Finset.mem_range.2 (by norm_num)) hn),
    FullOpenSpace.component_two_wheels, map_smul, LinearMap.smul_apply,
    innerProduct_wheel_two_wheel_two, smul_smul, map_smul,
    Space.vertexProj_of_mem ℂ _ necklace_mem_trivalentPart, smul_smul] at h
  rcases smul_eq_zero.1 h with h' | h'
  · refine htu (sub_eq_zero.1 ?_)
    linear_combination (48 : ℂ) * 24 * h'
  · exact cls_necklace_ne_zero ℂ h'

end Aarhus

end
