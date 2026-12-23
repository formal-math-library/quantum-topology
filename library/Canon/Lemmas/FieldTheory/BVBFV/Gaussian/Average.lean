/-
The average of the exponents of the fibre integrals over two Lagrangians.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Comparison

/-!
# The average over two Lagrangians

The average of the exponents of two fibre integrals of a quadratic solution differs from each of
them by an exact change.  So it is a solution, its state is cohomologous to that of either, and it
has the period vectors which they have in common: the one coming from a period vector of the
solution does not depend on the Lagrangian.

## Main results

* `BVBFV.IsSolution.average_fibreExponent`, `BVBFV.IsSolution.areCohomologous_average`
* `BVBFV.IsPeriodVector.exists_average`
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {n : ℕ} {P : PolarisedManifold n}
  {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L L' : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
  {m m' : ℕ} {u u' : GradedBasis V₀} {e f : Fin m → Σ g, V g} {e' f' : Fin m' → Σ g, V g}
  {v v' : GradedBasis V}
  (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
  (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
  (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g)))
  (hL' : IsLagrangianIn b L' (orthogonal b fun g => LinearMap.range (Φ g))) (hħ : ħ ≠ 0)
  (h : IsSolution b ħ S)
  (hres : ∀ g k (x : V g) (y : V k),
    S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) y] =
      Complex.I / ħ * (Q g k x y : ℂ))
  (hker : ∀ g k (z : V₀ g) (y : V k),
    S [leftPoint (boundaryFields P) (Φ g z), leftPoint (boundaryFields P) y] = 0)
  (had : IsAdapted b Φ L u e f v) (had' : IsAdapted b Φ L' u' e' f' v')
  {q : Matrix (Fin m) (Fin m) ℝ} (hdet : q.det ≠ 0)
  (hq : ∀ r s, q r s = Q (e r).1 (e s).1 (e r).2 (e s).2)
  {q' : Matrix (Fin m') (Fin m') ℝ} (hdet' : q'.det ≠ 0)
  (hq' : ∀ r s, q' r s = Q (e' r).1 (e' s).1 (e' r).2 (e' s).2)

include hb hb₀ hΦ hL hL' hħ h hres hker had had' hdet hq hdet' hq' in
/-- **The average of two fibre exponents solves the master equation.** -/
theorem IsSolution.average_fibreExponent :
    IsSolution b₀ ħ
      ((1 / 2 : ℂ) • (BVBFV.fibreExponent S Φ e q ħ + BVBFV.fibreExponent S Φ e' q' ħ)) := by
  rw [show (1 / 2 : ℂ) • (BVBFV.fibreExponent S Φ e q ħ + BVBFV.fibreExponent S Φ e' q' ħ) =
    BVBFV.fibreExponent S Φ e q ħ + (1 / 2 : ℂ) •
      (BVBFV.fibreExponent S Φ e' q' ħ - BVBFV.fibreExponent S Φ e q ħ) by module]
  exact (h.fibreExponent hb hb₀ hΦ hL hħ had hdet fun r s => by rw [hq, hres]).add hb₀
    (h.isExactChange_smul_fibreExponent_sub hb hb₀ hΦ hL' hL hħ hres hker had' had hdet' hq'
      hdet hq _).1

include hb hb₀ hΦ hL hL' hħ h hres hker had had' hdet hq hdet' hq' in
/-- **The average of two fibre exponents gives a cohomologous state.** -/
theorem IsSolution.areCohomologous_average {T : GradedBasis V₀ → ℂ} (hT : IsHalfDensity T) :
    AreCohomologous b₀ ħ
      (fun a => T a •
        exp ((1 / 2 : ℂ) • (BVBFV.fibreExponent S Φ e q ħ + BVBFV.fibreExponent S Φ e' q' ħ)))
      (fun a => T a • exp (BVBFV.fibreExponent S Φ e q ħ)) := by
  have hU := fun c : ℂ => h.isExactChange_smul_fibreExponent_sub hb hb₀ hΦ hL' hL hħ hres hker
    had' had hdet' hq' hdet hq c
  have hx := ((hU (-(1 / 2))).shift (hU (1 / 2)).1).areCohomologous hb₀ hT
  rw [show BVBFV.fibreExponent S Φ e q ħ + (1 / 2 : ℂ) •
      (BVBFV.fibreExponent S Φ e' q' ħ - BVBFV.fibreExponent S Φ e q ħ) + -(1 / 2 : ℂ) •
      (BVBFV.fibreExponent S Φ e' q' ħ - BVBFV.fibreExponent S Φ e q ħ) =
        BVBFV.fibreExponent S Φ e q ħ by module,
    show BVBFV.fibreExponent S Φ e q ħ + (1 / 2 : ℂ) •
      (BVBFV.fibreExponent S Φ e' q' ħ - BVBFV.fibreExponent S Φ e q ħ) =
        (1 / 2 : ℂ) • (BVBFV.fibreExponent S Φ e q ħ + BVBFV.fibreExponent S Φ e' q' ħ) by
      module] at hx
  exact hx

include hb hb₀ hΦ hL hL' hħ h hres hker had had' hdet hq hdet' hq' in
/-- Either exponent gives a state cohomologous to that of the average. -/
theorem IsSolution.areCohomologous_fibreExponent_average {T : GradedBasis V₀ → ℂ}
    (hT : IsHalfDensity T) :
    AreCohomologous b₀ ħ (fun a => T a • exp (BVBFV.fibreExponent S Φ e q ħ))
      (fun a => T a •
        exp ((1 / 2 : ℂ) • (BVBFV.fibreExponent S Φ e q ħ + BVBFV.fibreExponent S Φ e' q' ħ))) := by
  have hx := (h.isExactChange_smul_fibreExponent_sub hb hb₀ hΦ hL' hL hħ hres hker had' had hdet'
    hq' hdet hq (1 / 2 : ℂ)).areCohomologous hb₀ hT
  rwa [show BVBFV.fibreExponent S Φ e q ħ + (1 / 2 : ℂ) •
      (BVBFV.fibreExponent S Φ e' q' ħ - BVBFV.fibreExponent S Φ e q ħ) =
        (1 / 2 : ℂ) • (BVBFV.fibreExponent S Φ e q ħ + BVBFV.fibreExponent S Φ e' q' ħ) by
      module] at hx

include hb hb₀ hΦ hL hL' hħ h hres hker had had' hdet hq hdet' hq' in
/-- **The average keeps period vectors**: the new vector has the pairings of the old one on the
image. -/
theorem IsPeriodVector.exists_average {d : ℕ} {φ : formsOn P P.aPart d}
    {ξ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin d]→L[ℝ] ℝ} {w : V (1 - (d : ℤ))}
    (hw : IsPeriodVector ħ S φ ξ w) :
    ∃ w₀ : V₀ (1 - (d : ℤ)), IsPeriodVector ħ
      ((1 / 2 : ℂ) • (BVBFV.fibreExponent S Φ e q ħ + BVBFV.fibreExponent S Φ e' q' ħ))
      φ ξ w₀ ∧
      ∀ (g : ℤ) (y : V₀ g), b₀ g (1 - (d : ℤ)) y w₀ = b g (1 - (d : ℤ)) (Φ g y) w := by
  obtain ⟨w₀, h₀, hp⟩ := hw.exists_fibreExponent hb hL hħ h had hres hdet hq
  obtain ⟨w₁, h₁, hp'⟩ := hw.exists_fibreExponent hb hL' hħ h had' hres hdet' hq'
  obtain rfl : w₁ = w₀ := sub_eq_zero.1 (hb₀.2.2.2.2 _ _ fun g y => by
    rw [hb₀.2.2.2.1, map_sub, ← hΦ, ← hΦ, ← hp g y (fun k z => hker g k y z),
      ← hp' g y (fun k z => hker g k y z), sub_self])
  refine ⟨w₁, ⟨fun g z => ?_, fun p hpd ψ hψ => ?_⟩, fun g y => by
    rw [hp' g y fun k z => hker g k y z, hΦ]⟩
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * h₀.1 g z + (1 / 2 : ℂ) * h₁.1 g z
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * h₀.2 p hpd ψ hψ + (1 / 2 : ℂ) * h₁.2 p hpd ψ hψ

end BVBFV
