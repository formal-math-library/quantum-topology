/-
The pairing through a kernel that is smooth on all pairs of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.FixedForms
import Canon.Lemmas.Supplements.BVBFV.BulkPairIntegral

/-!
# Pairing through a smooth kernel

The pairing of two forms through a kernel only sees the kernel at the pairs of distinct interior
points where both forms are not zero.  If the kernel is smooth on all pairs of points, the pairing
is the integral of a product over the product of the manifold with itself.

## Main results

* `BVBFV.kernelPairing_congr_kernel`: where the pairing sees the kernel.
* `BVBFV.kernelPairing_eq_pairing`: the pairing through a smooth kernel.
* `BVBFV.differentialPairing_eq_pairing`: the pairing with a smooth derivative of a kernel.
-/

open Function
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {p q : ℕ} {b : P.PointForm q} {a : P.PointForm p}

/-- The pairing through a kernel only sees it at pairs of distinct interior points where both forms
are not zero. -/
theorem kernelPairing_congr_kernel {η η' : P.PairForm n}
    (h : ∀ x y, (𝓡∂ (n + 1)).IsInteriorPoint x → (𝓡∂ (n + 1)).IsInteriorPoint y → x ≠ y →
      b x ≠ 0 → a y ≠ 0 → η (x, y) = η' (x, y)) :
    kernelPairing P η b a = kernelPairing P η' b a := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  refine (configurationIntegral_congr fun x y hx _ hi w => ?_).2
  let F (β : E [⋀^Fin q]→L[ℝ] ℝ) (ε : (E × E) [⋀^Fin n]→L[ℝ] ℝ) (α : E [⋀^Fin p]→L[ℝ] ℝ) : ℝ :=
    wedgeValue (valueList (kernelData P fun _ => ε) (kernelFactors P (fun _ => β) fun _ => α) x y) w
  refine congrArg (fun r : ℝ => (r : ℂ))
    (show F (b (x 0)) (η (x 0, x 1)) (a (x 1)) = F (b (x 0)) (η' (x 0, x 1)) (a (x 1)) from ?_)
  by_cases hb : b (x 0) = 0
  · have h0 (ε α) : F 0 ε α = 0 := wedgeValue_eq_zero_of_mem (q := q) List.mem_cons_self w
    rw [hb]
    exact (h0 _ _).trans (h0 _ _).symm
  by_cases ha : a (x 1) = 0
  · have h0 (β ε) : F β ε 0 = 0 := wedgeValue_eq_zero_of_mem (q := p)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) w
    rw [ha]
    exact (h0 _ _).trans (h0 _ _).symm
  · rw [h _ _ (hi 0) (hi 1) (hx.ne (by simp)) hb ha]

/-- **The pairing through a kernel that is smooth on all pairs of points** is the integral of a
product over the product of the manifold with itself. -/
theorem kernelPairing_eq_pairing {κ : P.PairForm n}
    (hκ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) κ) (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) :
    kernelPairing P κ b a = (-1) ^ (q * n) *
      (pairing (P.orientation.prod P.orientation) κ (externalWedge b a) : ℂ) := by
  rw [← Supplements.configurationIntegral_edgeFactors hκ hb ha (kernelData P κ),
    ← configurationIntegral_mul_left]
  refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
  refine (congrArg (fun r : ℝ => (r : ℂ)) (wedgeValue_swap _ _ _ w)).trans ?_
  push_cast
  rfl

/-- **The pairing with the derivative of a kernel**, if the derivative is smooth on all pairs of
points. -/
theorem differentialPairing_eq_pairing {η : P.PairForm n} {X : P.PairForm (n + 1)}
    (hX : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) X)
    (hdη : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = X z)
    (hb : IsSmoothForm (𝓡∂ (n + 1)) b) (ha : IsSmoothForm (𝓡∂ (n + 1)) a) :
    differentialPairing η b a = (-1) ^ (q * (n + 1)) *
      (pairing (P.orientation.prod P.orientation) X (externalWedge b a) : ℂ) := by
  rw [← Supplements.configurationIntegral_edgeFactors hX hb ha (kernelData P η),
    ← configurationIntegral_mul_left]
  refine (configurationIntegral_congr fun x y hx _ _ w => ?_).2
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let value (s : PointFactor n 2 0 P.M P.N) := s.value (kernelData P η) x y
  have hvalue : value (.pair (Sum.inl 0) (Sum.inl 1) (n + 1)
      (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η)) =
        value (.pair (Sum.inl 0) (Sum.inl 1) (n + 1) X) :=
    congrArg (fun ε : (E × E) [⋀^Fin (n + 1)]→L[ℝ] ℝ => ε.compContinuousLinearMap _)
      (hdη (x 0, x 1) (hx.ne (by simp)))
  have h : wedgeValue (valueList (kernelData P η) (differentialFactors η b a) x y) w =
      (-1) ^ (q * (n + 1)) * wedgeValue (valueList (kernelData P η)
        (Supplements.edgeFactors X b a) x y) w :=
    (congrArg (fun Θ : ConfigurationVector n 2 0 [⋀^Fin (n + 1)]→L[ℝ] ℝ =>
      wedgeValue [⟨q, value (.point (Sum.inl 0) q b)⟩, ⟨n + 1, Θ⟩,
        ⟨p, value (.point (Sum.inl 1) p a)⟩] w) hvalue).trans (wedgeValue_swap _ _ _ w)
  rw [h]
  push_cast
  rfl

end BVBFV
