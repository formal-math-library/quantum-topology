/-
The derivative of a map of the plane through its two partial derivatives, and the smooth
dependence of a chosen root of a real equation on parameters.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Partial derivatives of maps of the plane, and roots depending on parameters

For a differentiable map `h` of the plane `ℝ × ℝ`, the derivative in the directions `(1, 0)` and
`(0, 1)` is computed by differentiating in one variable.  For a map of the plane to itself this
gives a criterion for the derivative to be injective: the two partial derivatives have nonzero
determinant.

Let `f (x, y)` be a smooth real function of a parameter `x` in a Banach space and of a real
unknown `y`, and let `ψ x` be a root of `f (x, ·)` chosen for every `x`.  If near the point
`(x₀, ψ x₀)` the equation `f = 0` has no solutions other than those given by `ψ`, and the
derivative of `f` in the direction of `y` does not vanish there, then `ψ` is smooth at `x₀`:
it agrees near `x₀` with the implicit function.

## Main results

* `fderiv_apply_one_zero`, `fderiv_apply_zero_one`: the derivative in the coordinate directions.
* `injective_fderiv_of_partials`: the determinant criterion.
* `injective_fderiv_of_comp`: if `P ∘ b` has injective derivative at a point, so has `b`.
* `contDiffAt_of_eventually_root`: a chosen root depends smoothly on the parameters.
-/

section Partials

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a differentiable map of the plane in the direction `(1, 0)` is its
derivative in the first variable. -/
theorem fderiv_apply_one_zero {h : ℝ × ℝ → F} {τ s : ℝ} {A : F}
    (hh : DifferentiableAt ℝ h (τ, s)) (hA : HasDerivAt (fun t => h (t, s)) A τ) :
    fderiv ℝ h (τ, s) (1, 0) = A := by
  have hγ : HasDerivAt (fun t : ℝ => (t, s)) ((1 : ℝ), (0 : ℝ)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ s)
  have hc := hh.hasFDerivAt.comp_hasDerivAt τ hγ
  exact hc.unique hA

/-- The derivative of a differentiable map of the plane in the direction `(0, 1)` is its
derivative in the second variable. -/
theorem fderiv_apply_zero_one {h : ℝ × ℝ → F} {τ s : ℝ} {B : F}
    (hh : DifferentiableAt ℝ h (τ, s)) (hB : HasDerivAt (fun t => h (τ, t)) B s) :
    fderiv ℝ h (τ, s) (0, 1) = B := by
  have hγ : HasDerivAt (fun t : ℝ => (τ, t)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s τ).prodMk (hasDerivAt_id s)
  have hc := hh.hasFDerivAt.comp_hasDerivAt s hγ
  exact hc.unique hB

/-- A differentiable map of the plane to itself whose two partial derivatives at a point have
nonzero determinant has injective derivative at this point. -/
theorem injective_fderiv_of_partials {h : ℝ × ℝ → ℝ × ℝ} {τ s : ℝ} {A B : ℝ × ℝ}
    (hh : DifferentiableAt ℝ h (τ, s)) (hA : HasDerivAt (fun t => h (t, s)) A τ)
    (hB : HasDerivAt (fun t => h (τ, t)) B s) (hdet : A.1 * B.2 - A.2 * B.1 ≠ 0) :
    Function.Injective (fderiv ℝ h (τ, s)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨α, β⟩ hv
  have e : ((α, β) : ℝ × ℝ) = α • ((1 : ℝ), (0 : ℝ)) + β • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, fderiv_apply_one_zero hh hA,
    fderiv_apply_zero_one hh hB] at hv
  have h1 : α * A.1 + β * B.1 = 0 := by simpa using congrArg Prod.fst hv
  have h2 : α * A.2 + β * B.2 = 0 := by simpa using congrArg Prod.snd hv
  have hα : α * (A.1 * B.2 - A.2 * B.1) = 0 := by linear_combination B.2 * h1 - B.1 * h2
  have hβ : β * (A.1 * B.2 - A.2 * B.1) = 0 := by linear_combination A.1 * h2 - A.2 * h1
  rcases mul_eq_zero.1 hα with h | h
  · rcases mul_eq_zero.1 hβ with h' | h'
    · rw [h, h']; rfl
    · exact absurd h' hdet
  · exact absurd h hdet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If a composite `P ∘ b` of differentiable maps has injective derivative at a point, so has
`b`. -/
theorem injective_fderiv_of_comp {b : E → F} {P : F → G} {x : E}
    (hP : DifferentiableAt ℝ P (b x)) (hb : DifferentiableAt ℝ b x)
    (h : Function.Injective (fderiv ℝ (P ∘ b) x)) : Function.Injective (fderiv ℝ b x) := by
  rw [fderiv_comp x hP hb] at h
  intro v w hvw
  exact h (by simp [hvw])

end Partials

section ImplicitRoot

open scoped Topology ContDiff
open Filter

/-- A root of an equation `f (x, y) = 0` in the real unknown `y`, chosen for every value of the
parameter `x` as a function `ψ`, depends smoothly on `x` near `x₀` as soon as `f` is smooth at
`(x₀, ψ x₀)`, its derivative in the direction of `y` does not vanish there, and near this point
the equation has no solution other than those given by `ψ`. -/
theorem contDiffAt_of_eventually_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E × ℝ → ℝ} {ψ : E → ℝ} {x₀ : E} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hf : ContDiffAt ℝ n f (x₀, ψ x₀)) (hd : fderiv ℝ f (x₀, ψ x₀) (0, 1) ≠ 0)
    (h0 : f (x₀, ψ x₀) = 0) (hu : ∀ᶠ p in 𝓝 (x₀, ψ x₀), f p = 0 → p.2 = ψ p.1) :
    ContDiffAt ℝ n ψ x₀ := by
  have if₂ : (fderiv ℝ f (x₀, ψ x₀) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp
  have hφ0 : hf.implicitFunction hn if₂ x₀ = ψ x₀ := hf.implicitFunction_apply_self hn if₂
  have hφc : ContDiffAt ℝ n (hf.implicitFunction hn if₂) x₀ :=
    hf.contDiffAt_implicitFunction hn if₂
  have hφe : ∀ᶠ x in 𝓝 x₀, f (x, hf.implicitFunction hn if₂ x) = f (x₀, ψ x₀) :=
    hf.eventually_apply_implicitFunction hn if₂
  have htend : Tendsto (fun x => (x, hf.implicitFunction hn if₂ x)) (𝓝 x₀) (𝓝 (x₀, ψ x₀)) := by
    have h := (continuousAt_id (x := x₀)).prodMk hφc.continuousAt
    have h' : Tendsto (fun x => (x, hf.implicitFunction hn if₂ x)) (𝓝 x₀)
        (𝓝 (x₀, hf.implicitFunction hn if₂ x₀)) := h
    rwa [hφ0] at h'
  have hev := htend.eventually hu
  refine hφc.congr_of_eventuallyEq ?_
  filter_upwards [hφe, hev] with x hx1 hx2
  exact (hx2 (hx1.trans h0)).symm

end ImplicitRoot
