import Canon.Lemmas.ComplementaryLemmas.GLTwo.BigCell
import Canon.Lemmas.ComplementaryLemmas.GLTwo.Balls

/-!
# Elements of the principal series on the big cell
-/

open ValuativeRel Matrix IsNonarchimedeanLocalField IsNonarchimedeanLocalField.GLTwo
open scoped NNReal

noncomputable section

namespace ComplementaryLemmas.GLTwo

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- `x ↦ n(x)` is continuous. -/
theorem continuous_unipotent : Continuous fun x : F => mirabolicMk F 1 x := by
  have h : ∀ x : F, (mirabolicMk F 1 x)⁻¹ = mirabolicMk F 1 (-x) := fun x =>
    inv_eq_of_mul_eq_one_right (by rw [unipotent_mul, add_neg_cancel, unipotent_zero])
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [coe_mirabolicMk] <;> fun_prop
  · simp only [h]
    fin_cases i <;> fin_cases j <;> simp [coe_mirabolicMk] <;> fun_prop

/-- The lower unipotent matrix depends continuously on its entry. -/
theorem continuous_lower : Continuous fun x : F => lowerMk x := by
  have h : ∀ x : F, (lowerMk x)⁻¹ = lowerMk (-x) := fun x =>
    inv_eq_of_mul_eq_one_right (by rw [lower_mul, add_neg_cancel, lower_zero])
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [coe_lowerMk] <;> fun_prop
  · simp only [h]
    fin_cases i <;> fin_cases j <;> simp [coe_lowerMk] <;> fun_prop

/-- The restriction `x ↦ f(w n(x))` of a function on `GL(2, F)` to the big cell. -/
def cell (f : GL (Fin 2) F → ℂ) (x : F) : ℂ := f (weylElement F * mirabolicMk F 1 x)

variable {μ₁ μ₂ : Fˣ →* ℂˣ} {f h : GL (Fin 2) F → ℂ}

/-- The transformation law of the elements of `B(μ₁, μ₂)`. -/
theorem apply_borel_mul (hf : f ∈ principalSeries F μ₁ μ₂) (a₁ a₂ : Fˣ) (x : F) (g : GL (Fin 2) F) :
    f (borelMk F a₁ a₂ x * g) = (μ₁ a₁ : ℂ) * μ₂ a₂ *
      ((NNReal.sqrt (normalizedAbsValue F ((a₁ / a₂ : Fˣ) : F)) : ℝ) : ℂ) * f g := hf.1 a₁ a₂ x g

/-- An element of the principal series is determined by its value at `1` and on the big cell. -/
theorem eq_of_cell_eq (hf : f ∈ principalSeries F μ₁ μ₂) (hh : h ∈ principalSeries F μ₁ μ₂)
    (h1 : f 1 = h 1) (hc : ∀ x, cell f x = cell h x) : f = h := by
  funext g
  rcases exists_eq_borelMk_or g with ⟨a₁, a₂, x, rfl⟩ | ⟨a₁, a₂, y, x, rfl⟩
  · rw [← mul_one (borelMk F a₁ a₂ x), apply_borel_mul hf, apply_borel_mul hh, h1]
  · rw [apply_borel_mul hf, apply_borel_mul hh]
    exact congrArg _ (hc x)

/-- `x ↦ f(w n(x))` is invariant under translation by a ball. -/
theorem exists_ball_invariant (hf : f ∈ principalSeries F μ₁ μ₂) :
    ∃ a : Fˣ, ∀ x, ∀ v ∈ ball a, cell f (x + v) = cell f x := by
  obtain ⟨-, U, hU, hfU⟩ := hf
  obtain ⟨a, ha⟩ := exists_ball_subset (continuous_unipotent.continuousAt.preimage_mem_nhds
    (hU.mem_nhds (by rw [unipotent_zero]; exact one_mem U)))
  refine ⟨a, fun x v hv => ?_⟩
  rw [cell, ← unipotent_mul, ← mul_assoc]
  exact hfU _ _ (ha hv)

/-- If `f(1) = 0`, then `x ↦ f(w n(x))` vanishes off a ball. -/
theorem exists_ball_support (hf : f ∈ principalSeries F μ₁ μ₂) (h1 : f 1 = 0) :
    ∃ b : Fˣ, ∀ x ∉ ball b, cell f x = 0 := by
  obtain ⟨U, hU, hfU⟩ := hf.2
  obtain ⟨a, ha⟩ := exists_ball_subset (continuous_lower.continuousAt.preimage_mem_nhds
    (hU.mem_nhds (by rw [lower_zero]; exact one_mem U)))
  refine ⟨a⁻¹, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem _)
  have hx' : x⁻¹ ∈ ball a := by
    rw [mem_ball, not_le, Units.val_inv_eq_inv_val, map_inv₀] at hx
    rw [mem_ball, map_inv₀]
    exact (inv_lt_of_inv_lt₀ (normalizedAbsValue_unit_pos a) hx).le
  have := weyl_mul_unipotent (Units.mk0 x hx0)
  rw [Units.val_mk0] at this
  rw [cell, this, apply_borel_mul hf, ← one_mul (lowerMk x⁻¹), hfU _ _ (ha hx'), h1, mul_zero]

/-- `n(y)` translates the restriction to the big cell by `y`. -/
theorem cell_rep_unipotent (f : principalSeries F μ₁ μ₂) (y x : F) :
    cell (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 y) f : GL (Fin 2) F → ℂ) x =
      cell (f : GL (Fin 2) F → ℂ) (x + y) := by
  change (f : GL (Fin 2) F → ℂ) (weylElement F * mirabolicMk F 1 x * mirabolicMk F 1 y) = _
  rw [mul_assoc, unipotent_mul]
  rfl

/-- `diag(a₁, a₂)` scales the restriction to the big cell. -/
theorem cell_rep_torus (f : principalSeries F μ₁ μ₂) (a₁ a₂ : Fˣ) (x : F) :
    cell (principalSeriesRep F μ₁ μ₂ (borelMk F a₁ a₂ 0) f : GL (Fin 2) F → ℂ) x =
      (μ₁ a₂ : ℂ) * μ₂ a₁ * ((NNReal.sqrt (normalizedAbsValue F ((a₂ / a₁ : Fˣ) : F)) : ℝ) : ℂ) *
        cell (f : GL (Fin 2) F → ℂ) ((a₁ : F)⁻¹ * a₂ * x) := by
  change (f : GL (Fin 2) F → ℂ) (weylElement F * mirabolicMk F 1 x * borelMk F a₁ a₂ 0) = _
  rw [cell_mul_torus, apply_borel_mul f.2]
  rfl

/-- The value of `ρ(g) f` at `1` is `f(g)`. -/
theorem rep_apply_one (f : principalSeries F μ₁ μ₂) (g : GL (Fin 2) F) :
    (principalSeriesRep F μ₁ μ₂ g f : GL (Fin 2) F → ℂ) 1 = (f : GL (Fin 2) F → ℂ) g := by
  change (f : GL (Fin 2) F → ℂ) (1 * g) = _
  rw [one_mul]

/-- The values of an element of `B(μ₁, μ₂)` on upper triangular matrices. -/
theorem apply_borel (f : principalSeries F μ₁ μ₂) (a₁ a₂ : Fˣ) (x : F) :
    (f : GL (Fin 2) F → ℂ) (borelMk F a₁ a₂ x) = (μ₁ a₁ : ℂ) * μ₂ a₂ *
      ((NNReal.sqrt (normalizedAbsValue F ((a₁ / a₂ : Fˣ) : F)) : ℝ) : ℂ) *
        (f : GL (Fin 2) F → ℂ) 1 := by
  rw [← apply_borel_mul f.2, mul_one]

/-- `f(n(x)) = f(1)`. -/
theorem apply_unipotent (f : principalSeries F μ₁ μ₂) (x : F) :
    (f : GL (Fin 2) F → ℂ) (mirabolicMk F 1 x) = (f : GL (Fin 2) F → ℂ) 1 := by
  rw [← borelMk_one_one, apply_borel]
  simp

end ComplementaryLemmas.GLTwo
