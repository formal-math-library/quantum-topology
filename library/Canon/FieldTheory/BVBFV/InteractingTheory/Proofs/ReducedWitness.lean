/-
A witness up to exact terms as the sum over graphs of the gauge fixing of a reduced space.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.NegligibleShift
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Representation
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Average
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricSum

/-!
# The gauge fixing of a witness

A functional that differs by exact terms of the propagator of a larger space from a constant times
the state of a reduced space differs by an exact term of the gauge fixing of the reduced space from
the constant times the sum over graphs of that gauge fixing, in the transported bases.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_reducedFixing`
* `QuantisationTheory.BVBFV.isSymmetricUpToSmooth_reducedFixing`
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {U : ResidualSpace P} {gf : GaugeFixing P}
  {c : ResidualBases gf} {M : Bool → c.gaugeData.Res → U.Res → ℝ} {K : U.Res → U.Res → ℝ}
  (hM : IsResidualReduction U (ResidualSpace.ofBases c) M)
  (hK : IsReducedKernel U (ResidualSpace.ofBases c) M K)

/-- The operator of the master equation is additive. -/
theorem masterOperator_gaugeData_add {ι : Type} [Fintype ι] (V : Interaction n P.M ι) (hn : n ≠ 0)
    (η : P.PairForm n) (F F' : List (c.gaugeData.variables ι).Point → StateRing) :
    masterOperator V { c.gaugeData with eta := η } P.boundaryOrientation (F + F') =
      masterOperator V { c.gaugeData with eta := η } P.boundaryOrientation F +
        masterOperator V { c.gaugeData with eta := η } P.boundaryOrientation F' := by
  funext l
  have hΩ : boundaryOperator V { c.gaugeData with eta := η } P.boundaryOrientation (F + F') l =
      boundaryOperator V { c.gaugeData with eta := η } P.boundaryOrientation F l +
        boundaryOperator V { c.gaugeData with eta := η } P.boundaryOrientation F' l := by
    refine PowerSeries.ext fun J => ?_
    let T := truncatedLinear V P.boundaryOrientation J { c.gaugeData with eta := η }
      P.isClopen_aPart
    have hT : ∀ X, PowerSeries.coeff J
        (boundaryOperator V { c.gaugeData with eta := η } P.boundaryOrientation X l) =
        PowerSeries.coeff J (T X l) := fun X =>
      agreeUpTo_boundaryOperator { c.gaugeData with eta := η } P.isClopen_aPart V hn _ J X l J
        le_rfl
    rw [map_add, hT, hT, hT, map_add, Pi.add_apply, map_add]
  simp only [masterOperator, Pi.add_apply, residualLaplacian_add, mul_add, hΩ]
  ring

/-- The gauge fixing of a reduced space is symmetric up to smooth where the propagator of the
larger space is. -/
theorem isSymmetricUpToSmooth_reducedFixing (h : IsSymmetricUpToSmooth U.propagator) :
    IsSymmetricUpToSmooth (GluedState.reducedFixing hM hK).propagator :=
  isSymmetricUpToSmooth_add h (isSmoothForm_kernelShift U K)

variable {ι : Type} [Fintype ι] {V : Interaction n P.M ι}

/-- **Exact terms and the state of the reduced space give the gauge fixing of a witness.** -/
theorem exists_primitive_reducedFixing (hn : n ≠ 0)
    {Ψ₀ X : List (c.gaugeData.variables ι).Point → StateRing} {z : StateRing}
    {ξ₁ ξ₂ : List (c.gaugeData.variables ι).Point → StateRing}
    (hξ₁ : ξ₁ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    (hw₁ : IsWordSymmetric c.gaugeData ξ₁) (hd₁ : HasDegree (-1) ξ₁)
    (hξ₂ : ξ₂ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    (hw₂ : IsWordSymmetric c.gaugeData ξ₂) (hd₂ : HasDegree (-1) ξ₂)
    (h₁ : masterOperator V { c.gaugeData with eta := U.propagator } P.boundaryOrientation ξ₁ =
      Ψ₀ - X)
    (h₂ : ∀ l, masterOperator V { c.gaugeData with eta := U.propagator } P.boundaryOrientation ξ₂
        l = X l - z * feynmanState V (reducedSpace hM hK).gaugeData P.orientation
          P.boundaryOrientation l) :
    ∃ ξ : List (c.gaugeData.variables ι).Point → StateRing,
      ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing ∧
      IsWordSymmetric c.gaugeData ξ ∧ HasDegree (-1) ξ ∧
      masterOperator V { c.gaugeData with eta := (GluedState.reducedFixing hM hK).propagator }
          P.boundaryOrientation ξ =
        HSub.hSub (α := List (c.gaugeData.variables ι).Point → StateRing)
          (β := List (c.gaugeData.variables ι).Point → StateRing) Ψ₀
          (z • feynmanState V (transportedBases c (GluedState.reducedFixing hM hK)).gaugeData
            P.orientation P.boundaryOrientation) := by
  classical
  refine ⟨ξ₁ + ξ₂, add_mem hξ₁ hξ₂, fun pre post inA v w x y q α => ?_,
    fun l hl => by simp [hd₁ l hl, hd₂ l hl], ?_⟩
  · simp only [Pi.add_apply, hw₁ pre post inA v w x y q α, hw₂ pre post inA v w x y q α, mul_add]
  have hη : masterOperator V { c.gaugeData with eta := U.propagator + kernelShift U K }
      P.boundaryOrientation (ξ₁ + ξ₂) =
        masterOperator V { c.gaugeData with eta := U.propagator } P.boundaryOrientation
          (ξ₁ + ξ₂) :=
    masterOperator_withEta_of_negligible (G := c.gaugeData) rfl U.smooth_propagator
      (reducedSpace hM hK).smooth_propagator
      (fun y => (add_sub_cancel_left U.propagator (kernelShift U K)).symm ▸
        isNegligibleAt_of_boundaryConditions (isSmoothForm_kernelShift U K) (kernelShift_aPart U K)
          (kernelShift_bPart U K) y)
      P.boundaryOrientation (ξ₁ + ξ₂)
  have hb : transportedBases c (GluedState.reducedFixing hM hK) = GluedState.reducedBases hM hK :=
    rfl
  rw [show (GluedState.reducedFixing hM hK).propagator = U.propagator + kernelShift U K from rfl,
    hη, masterOperator_gaugeData_add V hn, h₁]
  funext l
  have hg : (transportedBases c (GluedState.reducedFixing hM hK)).gaugeData =
      (reducedSpace hM hK).gaugeData :=
    (congrArg ResidualBases.gaugeData hb).trans (GluedState.reducedBases_gaugeData hM hK)
  have hh := GluedState.feynmanState_congr (ι := ι) V hg
  have hT := congrFun (eq_of_heq hh) l
  show Ψ₀ l - X l + masterOperator V { c.gaugeData with eta := U.propagator }
    P.boundaryOrientation ξ₂ l = Ψ₀ l - z * feynmanState V
      (transportedBases c (GluedState.reducedFixing hM hK)).gaugeData P.orientation
        P.boundaryOrientation l
  rw [h₂, hT]
  ring

end QuantisationTheory.BVBFV

end
