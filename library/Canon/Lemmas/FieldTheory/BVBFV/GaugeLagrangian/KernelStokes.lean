/-
Stokes' theorem for the pairing of two forms through a kernel.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.KernelPairing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# Stokes' theorem for the pairing through a kernel

The integrals of `π₁*db ∧ η ∧ π₂*a`, `π₁*b ∧ dη ∧ π₂*a` and `π₁*b ∧ η ∧ π₂*da` over the pairs of
distinct points add up, with signs, to the integrals over the faces of the two-point space.

## Main definitions and results

* `BVBFV.differentialPairing η b a`: the integral of `π₁*b ∧ dη ∧ π₂*a`.
* `BVBFV.kernelPairing_stokes`: **Stokes' theorem.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {p q : ℕ}
  {b : P.PointForm q} {a : P.PointForm p}

/-- The factors are regular for smooth forms. -/
theorem isRegular_kernelFactors (hb : Manifold.IsSmoothForm (𝓡∂ (n + 1)) b)
    (ha : Manifold.IsSmoothForm (𝓡∂ (n + 1)) a) : ∀ j ∈ kernelFactors P b a, j.IsRegular := by
  simp only [kernelFactors, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨hb, by simp [PointFactor.IsRegular], ha⟩

/-- The factors of `π₁*b ∧ dη ∧ π₂*a`. -/
def differentialFactors (η : P.PairForm n) (b : P.PointForm q) (a : P.PointForm p) :
    List (PointFactor n 2 0 P.M P.N) :=
  [.point (Sum.inl 0) q b, .pair (Sum.inl 0) (Sum.inl 1) (n + 1)
    (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η), .point (Sum.inl 1) p a]

/-- The integral of `π₁*b ∧ dη ∧ π₂*a` over the pairs of distinct points. -/
def differentialPairing (η : P.PairForm n) (b : P.PointForm q) (a : P.PointForm p) : ℂ :=
  configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
    (wedgeValue (valueList (kernelData P η) (differentialFactors η b a) x y) w : ℂ)

/-- **Stokes' theorem** for the product of two forms and a kernel. -/
theorem kernelPairing_stokes (hη : IsSmoothOnTwoPoints P η)
    (hb : Manifold.IsSmoothForm (𝓡∂ (n + 1)) b) (ha : Manifold.IsSmoothForm (𝓡∂ (n + 1)) a)
    (hpq : p + q = n + 1) :
    kernelPairing P η (Manifold.extDeriv (𝓡∂ (n + 1)) b) a +
        (-1) ^ q * differentialPairing η b a +
        (-1) ^ (q + n) * kernelPairing P η b (Manifold.extDeriv (𝓡∂ (n + 1)) a) =
      ∑ T : Stratum 2 0, stratumFace (kernelData P η) (kernelFactors P b a) T fun _ => 1 := by
  have hS := isRegular_kernelFactors hb ha
  have hdeg : ((kernelFactors P b a).map PointFactor.degree).sum + 1 = 2 * (n + 1) + 0 * n := by
    simp [kernelFactors, PointFactor.degree]
    omega
  choose Q hQ hQ0 hlim using
    fun T => exists_stratumWeight (G := kernelData P η) rfl hη hS hdeg T
  rw [← configurationIntegral_differentialProduct_eq_sum_stratumFace (G := kernelData P η) rfl hη
    hS hdeg (fun _ _ _ b => b.elim0) hQ hQ0 hlim fun T => isStratumFaceIntegrable rfl hη hS T]
  have hsum := (configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation)
    (Finset.univ : Finset (Fin (kernelFactors P b a).length)) (fun i x y w =>
      (-1 : ℂ) ^ (((kernelFactors P b a).take i).map PointFactor.degree).sum *
        (wedgeValue (((kernelFactors P b a).set i (PointFactor.differential (kernelData P η)
          ((kernelFactors P b a).get i))).map fun j => (⟨j.degree, j.value (kernelData P η) x y⟩ :
            HomForm (ConfigurationVector n 2 0))) w : ℂ)) fun i _ =>
    isConfigurationIntegrable_regular (G := kernelData P η) rfl hη _ (fun j hj => by
      rcases List.mem_or_eq_of_mem_set hj with h | h
      · exact hS j h
      · exact h ▸ (hS _ (List.get_mem _ _)).differential hη) _).2
  refine Eq.trans ?_ hsum.symm
  simp only [configurationIntegral_mul_left]
  refine Eq.trans ?_ (Fin.sum_univ_three (M := ℂ) _).symm
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact (one_mul _).symm
  · rfl
  · rfl

end BVBFV
