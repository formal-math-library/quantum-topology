/-
Linear combinations of solutions of linearised equations.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Basic

/-!
# Solutions of linearised equations

The solutions of the linearised equation along a path depend linearly on the right side.  If the
kernel has dimension one, then one linear condition makes them unique.

## Main results

* `SemilinearFlow.isLinearSolution_smul_add_smul`: linear combinations of solutions.
* `SemilinearFlow.existsUnique_isLinearSolution`,
  `SemilinearFlow.existsUnique_isLinearSolution_of_dependent`: conditions which make them unique.
-/

open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace SemilinearFlow

variable {H ι V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {y : ℝ → H}

/-- **Linear combinations of solutions.** -/
theorem isLinearSolution_smul_add_smul {g g' g'' : ℝ → H} {v v' : ℝ →ᵇ H}
    (h : IsLinearSolution b lam J N y g v) (h' : IsLinearSolution b lam J N y g' v') {r r' : ℝ}
    (hg : ∀ t, r • g t + r' • g' t = g'' t) :
    IsLinearSolution b lam J N y g'' ⇑(r • v + r' • v') := by
  intro k t
  simp only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul, Pi.add_apply,
    inner_add_right, real_inner_smul_right, inner_sub_right, map_add, map_smul, ← hg]
  refine (((h k t).const_mul r).add ((h' k t).const_mul r')).congr_deriv ?_
  simp only [inner_sub_right]
  ring

/-- An equation which is onto has exactly one solution with a given value of a linear map at time
zero, if this map is bijective on the kernel. -/
theorem existsUnique_isLinearSolution {L : H →L[ℝ] V}
    (hon : ∀ g : ℝ →ᵇ H, ∃ w : ℝ →ᵇ H, IsLinearSolution b lam J N y g w)
    (hL : ∀ c, ∃ w : ℝ →ᵇ H, IsLinearSolution b lam J N y (fun _ => 0) w ∧ L (w 0) = c)
    (h0 : ∀ {w : ℝ →ᵇ H}, IsLinearSolution b lam J N y (fun _ => 0) w → L (w 0) = 0 → w = 0)
    (g : ℝ →ᵇ H) (c : V) : ∃! w : ℝ →ᵇ H, IsLinearSolution b lam J N y g w ∧ L (w 0) = c := by
  obtain ⟨w₁, hw₁⟩ := hon g
  obtain ⟨w₂, hw₂, hLw₂⟩ := hL (c - L (w₁ 0))
  have h1 := isLinearSolution_smul_add_smul (g'' := g) hw₁ hw₂ (r := 1) (r' := 1) fun _ => by simp
  rw [one_smul, one_smul] at h1
  refine ⟨w₁ + w₂, ⟨h1, ?_⟩, fun w hw => sub_eq_zero.1 (h0 ?_ ?_)⟩
  · rw [BoundedContinuousFunction.add_apply, map_add, hLw₂, add_sub_cancel]
  · have h2 := isLinearSolution_smul_add_smul (g'' := fun _ => 0) hw.1 h1 (r := 1) (r' := -1)
      fun _ => by simp
    rwa [one_smul, neg_one_smul, ← sub_eq_add_neg] at h2
  · rw [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.add_apply, map_sub, map_add,
      hLw₂, hw.2, add_sub_cancel, sub_self]

/-- An equation which is onto, with a kernel of dimension one, has exactly one solution with a given
value of a function that does not vanish on the kernel. -/
theorem existsUnique_isLinearSolution_of_dependent {κ : H →L[ℝ] ℝ} {w₀ : ℝ →ᵇ H}
    (hw₀ : IsLinearSolution b lam J N y (fun _ => 0) w₀) (hκ : κ (w₀ 0) ≠ 0)
    (hon : ∀ g : ℝ →ᵇ H, ∃ w : ℝ →ᵇ H, IsLinearSolution b lam J N y g w)
    (hker : ∀ {w w' : ℝ →ᵇ H}, IsLinearSolution b lam J N y (fun _ => 0) w →
      IsLinearSolution b lam J N y (fun _ => 0) w' →
        ∃ r r' : ℝ, (r ≠ 0 ∨ r' ≠ 0) ∧ r • w + r' • w' = 0) (g : ℝ →ᵇ H) (c : ℝ) :
    ∃! w : ℝ →ᵇ H, IsLinearSolution b lam J N y g w ∧ κ (w 0) = c := by
  refine existsUnique_isLinearSolution hon (fun c => ⟨(c / κ (w₀ 0)) • w₀, ?_, ?_⟩)
    (fun {w} hw h0 => ?_) g c
  · have h1 := isLinearSolution_smul_add_smul (g'' := fun _ => 0) hw₀ hw₀ (r := c / κ (w₀ 0))
      (r' := 0) fun _ => by simp
    rwa [zero_smul, add_zero] at h1
  · rw [BoundedContinuousFunction.smul_apply, map_smul, smul_eq_mul, div_mul_cancel₀ _ hκ]
  · obtain ⟨r, r', hrr, h1⟩ := hker hw hw₀
    have h2 := congrArg (fun w : ℝ →ᵇ H => κ (w 0)) h1
    simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply, map_add,
      map_smul, h0, smul_zero, zero_add, BoundedContinuousFunction.coe_zero, Pi.zero_apply,
      map_zero] at h2
    have hr' := (smul_eq_zero.1 h2).resolve_right hκ
    rw [hr', zero_smul, add_zero] at h1
    exact (smul_eq_zero.1 h1).resolve_left (hrr.resolve_right fun h => h hr')

end SemilinearFlow
