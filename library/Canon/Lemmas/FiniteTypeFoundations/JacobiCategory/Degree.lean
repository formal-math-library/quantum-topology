import Canon.FiniteTypeFoundations.JacobiCategory.Parts

/-!
# Degrees of coloured diagrams and the exponential of an element of degree one

The parts of different degrees meet only in zero, and the exponential of an element `a` of degree
one has the term `a ^ d / d!` in degree `d`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C : Type}

namespace DiagramSpace

/-- The parts of two different degrees meet only in zero. -/
theorem eq_zero_of_mem_degreePart_of_ne {x : DiagramSpace k C} {d e : ℕ}
    (hd : x ∈ degreePart k C d) (he : x ∈ degreePart k C e) (h : d ≠ e) : x = 0 := by
  have key : ∀ {y : DiagramSpace k C} {m : ℕ}, y ∈ degreePart k C m → ∀ n : ℕ,
      degreeProj n y = if m = n then y else 0 := fun {y m} hy n => by
    refine degreePart_induction (P := fun y => degreeProj n y = if m = n then y else 0) hy
      (by simp) (fun j L _ _ G col hj => ?_) (fun u w hu hw => ?_) (fun r u hu => ?_)
    · rw [degreeProj_of]
      exact if_congr (by rw [Fintype.card_fin]; omega) rfl rfl
    · rw [map_add, hu, hw]
      split_ifs <;> simp
    · rw [map_smul, hu]
      split_ifs <;> simp
  exact ((key hd d).trans (if_pos rfl)).symm.trans ((key he d).trans (if_neg fun h' => h h'.symm))

end DiagramSpace

namespace JacobiSeries

variable [Algebra ℚ k]

/-- The term of degree `d` of the exponential of an element of degree one. -/
theorem component_exp_ofHomogeneous (a : DiagramSpace.degreePart k C 1) (d : ℕ) :
    GradedCompletion.component _ d
        (GradedCompletion.exp (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart k C) 1 a)) =
      algebraMap ℚ k ((d.factorial : ℚ)⁻¹) • (a : DiagramSpace k C) ^ d := by
  rw [GradedCompletion.component_apply]
  unfold GradedCompletion.exp
  simp only [PowerSeries.coeff_mk]
  have h : (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart k C) 1 a :
      PowerSeries (DiagramSpace k C)) = PowerSeries.monomial 1 (a : DiagramSpace k C) := rfl
  simp only [h, PowerSeries.monomial_pow, mul_one, PowerSeries.coeff_monomial]
  rw [Finset.sum_eq_single d]
  · simp
  · intro n _ hn
    simp [Ne.symm hn]
  · intro hd
    simp at hd

end JacobiSeries

end FiniteTypeFoundations

end
