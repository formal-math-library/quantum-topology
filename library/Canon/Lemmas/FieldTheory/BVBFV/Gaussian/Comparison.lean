/-
Fibre integrals of a quadratic solution over two Lagrangians.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibrePeriods
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.LagrangianChange

/-!
# Comparison of fibre integrals

Let `S` be a quadratic solution with residual part `i Q / ħ`, nondegenerate on a Lagrangian of the
orthogonal of the image of `Φ`.  The exponent of the fibre integral is again a solution and has
the period vectors of `S`.  If the image lies in the kernel of `Q`, the exponents of two such
Lagrangians give cohomologous states.

## Main results

* `BVBFV.IsSolution.fibreExponent_of_nondegenerate`
* `BVBFV.IsPeriodVector.exists_fibreExponent_of_nondegenerate`
* `BVBFV.IsSolution.areCohomologous_fibreExponent`
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {n : ℕ} {P : PolarisedManifold n}

variable {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L L' : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
  {m m' : ℕ} {u u' : GradedBasis V₀} {e f : Fin m → Σ g, V g} {e' f' : Fin m' → Σ g, V g}
  {v v' : GradedBasis V}
  (hb : IsOddSymplectic b)
  (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g))) (hħ : ħ ≠ 0)
  (h : IsSolution b ħ S)
  (hres : ∀ g k (x : V g) (y : V k),
    S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) y] =
      Complex.I / ħ * (Q g k x y : ℂ))
  (had : IsAdapted b Φ L u e f v)
  (hnd : ∀ g, ∀ x ∈ L g, (∀ k, ∀ y ∈ L k, Q g k x y = 0) → x = 0)

include hħ h hres had hnd in
/-- The matrix of the residual part on the Lagrangian is invertible. -/
theorem IsSolution.det_fibreMatrix_ne_zero :
    (Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).det ≠ 0 :=
  had.det_ne_zero (Q := fun g k x y => Q g k x y) hħ h.mem h.degree
    (fun g k x _ y _ => hres g k x y) hnd fun _ _ => rfl

include hb hL hħ h hres had hnd in
/-- **The exponent of the fibre integral solves the master equation.** -/
theorem IsSolution.fibreExponent_of_nondegenerate (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y) :
    IsSolution b₀ ħ (BVBFV.fibreExponent S Φ e
      (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ) :=
  h.fibreExponent hb hb₀ hΦ hL hħ had (h.det_fibreMatrix_ne_zero hħ hres had hnd)
    fun _ _ => hres _ _ _ _

include hb hL hħ h hres had hnd in
/-- **The fibre integral keeps period vectors**, for every Lagrangian. -/
theorem IsPeriodVector.exists_fibreExponent_of_nondegenerate {d : ℕ} {φ : formsOn P P.aPart d}
    {ξ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin d]→L[ℝ] ℝ} {w : V (1 - (d : ℤ))}
    (hw : IsPeriodVector ħ S φ ξ w) :
    ∃ w₀ : V₀ (1 - (d : ℤ)), IsPeriodVector ħ
      (BVBFV.fibreExponent S Φ e (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ) φ ξ w₀ :=
  (hw.exists_fibreExponent hb hL hħ h had hres (h.det_fibreMatrix_ne_zero hħ hres had hnd)
    fun _ _ => rfl).imp fun _ => And.left

include hb hL hħ h hres had hnd in
/-- **The fibre integrals over two Lagrangians are cohomologous states.** -/
theorem IsSolution.areCohomologous_fibreExponent (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hker : ∀ g k (z : V₀ g) (y : V k),
      S [leftPoint (boundaryFields P) (Φ g z), leftPoint (boundaryFields P) y] = 0)
    (hL' : IsLagrangianIn b L' (orthogonal b fun g => LinearMap.range (Φ g)))
    (had' : IsAdapted b Φ L' u' e' f' v')
    (hnd' : ∀ g, ∀ x ∈ L' g, (∀ k, ∀ y ∈ L' k, Q g k x y = 0) → x = 0)
    {T : GradedBasis V₀ → ℂ} (hT : IsHalfDensity T) :
    AreCohomologous b₀ ħ
      (fun a => T a • exp (BVBFV.fibreExponent S Φ e
        (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ))
      (fun a => T a • exp (BVBFV.fibreExponent S Φ e'
        (fun r s => Q (e' r).1 (e' s).1 (e' r).2 (e' s).2) ħ)) := by
  have hx := (h.isExactChange_smul_fibreExponent_sub hb hb₀ hΦ hL' hL hħ hres hker had' had
    (h.det_fibreMatrix_ne_zero hħ hres had' hnd') (fun _ _ => rfl)
    (h.det_fibreMatrix_ne_zero hħ hres had hnd) (fun _ _ => rfl) 1).areCohomologous hb₀ hT
  rwa [one_smul, add_sub_cancel] at hx

end BVBFV
