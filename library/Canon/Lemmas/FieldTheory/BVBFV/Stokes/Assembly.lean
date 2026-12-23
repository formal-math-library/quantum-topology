/-
The modified master equation from Stokes' formula and the cancellation of the faces.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.MasterFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Loop

/-!
# The assembly of the modified master equation

For a unimodular interaction and closed residual representatives the state satisfies the modified
master equation once the faces at the boundary give minus the perturbative boundary operator and
those in the interior cancel.

* `BVBFV.satisfiesModifiedQME_of_faceSums`: the assembly.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}

open Classical in
/-- **The master equation from the faces.** -/
theorem satisfiesModifiedQME_of_faceSums (hG : IsStokesGaugeData P G) (hV : V.IsUnimodular)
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
  rw [coeff_masterOperator_feynmanState hG K l (hclosed l) (hstokes K l), hboundary, hinterior,
    Finset.sum_eq_zero fun r _ => by
      rw [loopRemainder_eq_zero hV hG.deg_le (hG.feynmanStateConverges V), mul_zero],
    smul_zero, add_zero, add_zero, neg_add_cancel]
  simp

end BVBFV
