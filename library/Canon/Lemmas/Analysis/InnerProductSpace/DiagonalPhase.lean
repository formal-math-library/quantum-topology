/-
Multiplication of square summable sequences by phases.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Diagonal unitaries of `ℓ²(ℕ)`

## Main results

* `DiagonalPhase.continuous_diagIso_prod`: phases that vary continuously act jointly continuously.
-/

open Filter Topology

noncomputable section

namespace DiagonalPhase

/-- The Hilbert space `ℓ²(ℕ)`. -/
abbrev EllTwo : Type := lp (fun _ : ℕ => ℂ) 2

/-- Multiplication by a sequence of phases on `ℓ²(ℕ)`. -/
def diagFun (u : ℕ → Circle) (f : EllTwo) : EllTwo :=
  ⟨fun n => (u n : ℂ) * f n, (lp.memℓp f).mono' fun n => by
    rw [norm_mul, Circle.norm_coe, one_mul]⟩

@[simp] theorem diagFun_apply (u : ℕ → Circle) (f : EllTwo) (n : ℕ) :
    diagFun u f n = u n * f n := rfl

/-- Multiplication by phases preserves the norm. -/
theorem norm_diagFun (u : ℕ → Circle) (f : EllTwo) : ‖diagFun u f‖ = ‖f‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp f, lp.norm_eq_tsum_rpow hp (diagFun u f)]
  simp only [diagFun_apply, norm_mul, Circle.norm_coe, one_mul]

/-- Multiplication by a sequence of phases, as a unitary of `ℓ²(ℕ)`. -/
def diagIso (u : ℕ → Circle) : EllTwo ≃ₗᵢ[ℂ] EllTwo where
  toFun := diagFun u
  invFun := diagFun u⁻¹
  map_add' f g := lp.ext <| funext fun n => by simp [mul_add]
  map_smul' c f := lp.ext <| funext fun n => by simp; ring
  left_inv f := by
    refine lp.ext (funext fun k => ?_)
    simp
  right_inv f := by
    refine lp.ext (funext fun k => ?_)
    simp
  norm_map' := norm_diagFun u

@[simp] theorem diagIso_apply (u : ℕ → Circle) (f : EllTwo) (n : ℕ) :
    diagIso u f n = u n * f n := rfl

/-- `u ↦ diag(u)` as a group homomorphism. -/
def diagHom : (ℕ → Circle) →* (EllTwo ≃ₗᵢ[ℂ] EllTwo) where
  toFun := diagIso
  map_one' := LinearIsometryEquiv.ext fun f => lp.ext <| funext fun n => by simp
  map_mul' u v := LinearIsometryEquiv.ext fun f => lp.ext <| funext fun n => by
    simp [mul_assoc]

/-- Multiplication by continuously varying phases is strongly continuous. -/
theorem continuous_diagIso {X : Type*} [TopologicalSpace X] {u : X → ℕ → Circle}
    (hu : ∀ n, Continuous fun x => u x n) (f : EllTwo) :
    Continuous fun x => diagIso (u x) f := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hsum : Summable fun n => 4 * ‖f n‖ ^ 2 := by
    have := (lp.memℓp f).summable hp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    exact this.mul_left 4
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have key : Tendsto (fun y => ∑' n, ‖((u y n : ℂ) - u x n) * f n‖ ^ 2) (𝓝 x) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 x)
      (f := fun y n => ‖((u y n : ℂ) - u x n) * f n‖ ^ 2) (g := fun _ => (0 : ℝ)) hsum
      (fun n => by
        have hc : Continuous fun y => ‖((u y n : ℂ) - u x n) * f n‖ ^ 2 := by
          have := (hu n)
          fun_prop
        simpa using hc.tendsto x)
      (Filter.Eventually.of_forall fun y n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul]
        have h2 : ‖(u y n : ℂ) - u x n‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          simp only [Circle.norm_coe]; norm_num
        calc (‖(u y n : ℂ) - u x n‖ * ‖f n‖) ^ 2 ≤ (2 * ‖f n‖) ^ 2 := by gcongr
          _ = 4 * ‖f n‖ ^ 2 := by ring)
    simpa using h
  have h2 := key.rpow_const (p := 1 / 2) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at h2
  refine h2.congr fun y => ?_
  rw [lp.norm_eq_tsum_rpow hp]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply,
    diagIso_apply, sub_mul, one_div]

/-- A strongly continuous family of isometries is jointly continuous. -/
theorem continuous_diagIso_prod {X : Type*} [TopologicalSpace X] {u : X → ℕ → Circle}
    (hu : ∀ n, Continuous fun x => u x n) :
    Continuous fun p : X × EllTwo => diagIso (u p.1) p.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1 (fun x => (diagIso (u x)).lipschitz)
    (continuous_diagIso hu)

end DiagonalPhase
