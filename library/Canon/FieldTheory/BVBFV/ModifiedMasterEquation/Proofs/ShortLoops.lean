/-
The graphs with a short loop in the master equation.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.MasterFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.ShortLoops.Remainder

/-!
# Short loops and the master equation

The graphs with a short loop are the remainder that the Laplacian leaves on the state.  It is zero
where short loops contribute zero, so the master equation holds once the faces cancel.

## Main results

* `BVBFV.satisfiesModifiedQME_of_shortLoops`: the master equation from the faces.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}

open Classical in
/-- **The master equation from the short loops and the faces.** -/
theorem satisfiesModifiedQME_of_shortLoops (hG : IsStokesGaugeData P G)
    (hloop : ShortLoopsContributeZero V G)
    (hclosed : ∀ (l : List (G.variables ι).Point) (a : Fin l.length),
      Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) = 0)
    (hstokes : ∀ (K : ℕ) (l : List (G.variables ι).Point) (τ : Fin K → V.Monomial)
      (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length), IsGraph V G τ l Γ →
      slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 = K * (n + 1) + boundaryCount G l * n →
      configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
        ∑ T : Stratum K (boundaryCount G l), graphFaceValue Γ T)
    (hboundary : ∀ (K : ℕ) (l : List (G.variables ι).Point), boundaryFaceSum V K l =
      -PowerSeries.coeff K (perturbativeBoundaryOperator V G P.boundaryOrientation
        (feynmanState V G P.orientation P.boundaryOrientation) l))
    (hinterior : ∀ (K : ℕ) (l : List (G.variables ι).Point), interiorFaceSum V K l = 0) :
    SatisfiesModifiedQME V G P.boundaryOrientation
      (feynmanState V G P.orientation P.boundaryOrientation) := by
  refine funext fun l => PowerSeries.ext fun K => ?_
  have hsq : ∀ c : ℂ, hbarMonomial c 2 = hbarMonomial 1 2 * hbarMonomial c 0 := fun c => by
    rw [hbarMonomial_mul, one_mul, add_zero]
  rw [coeff_masterOperator_feynmanState hG K l (hclosed l) (hstokes K l), hboundary, hinterior,
    Finset.sum_congr rfl fun r _ => by rw [hsq, mul_assoc],
    ← Finset.mul_sum, QuantisationTheory.BVBFV.sum_laplacianSign_loopRemainder_eq_zero ?_ hG.deg_le
      (hG.feynmanStateConverges _) K 0, mul_zero, smul_zero, add_zero, add_zero,
    neg_add_cancel]
  · simp
  · intro w x u
    simpa [shortLoopDifferential, Subsingleton.elim (fun i : Fin 0 => (i.elim0 :
      EuclideanSpace ℝ (Fin (n + 1)))) ![]] using hloop w x u

end BVBFV
