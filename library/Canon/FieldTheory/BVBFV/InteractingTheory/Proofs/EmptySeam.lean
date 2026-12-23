/-
The witness of gluing of BF and split Chern–Simons theory along an empty seam.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SeamModels
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.EmptySeam
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SplitModels
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces

/-!
# The witness of gluing along an empty seam

Where the seam is empty the joined forms of any gauge fixings of the pieces are the families on
the glued manifold and their own limits, so they give the witness of gluing on the complex of a
space with these forms; in split Chern–Simons theory with a symmetric space where the gauge
fixings of the pieces are symmetric.

## Main results

* `QuantisationTheory.BVBFV.exists_witness_bf_of_isEmpty`
* `QuantisationTheory.BVBFV.exists_witness_splitChernSimons_of_isEmpty`
-/

open Set Filter
open scoped Manifold ContDiff Topology Classical
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {ι : Type} [Fintype ι] [Nonempty ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **The witness of gluing in BF theory along an empty seam**, with the constant one, by a gauge
fixing of a reduced space. -/
theorem exists_witness_bf_of_isEmpty {m : ℕ} {A B C : PolarisedManifold (m + 1)}
    (G : BoundaryGluing A B C) [IsEmpty G.S] {g₁ : GaugeFixing A} {g₂ : GaugeFixing B}
    {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂} {g : GaugeFixing C} {c : ResidualBases g}
    {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : C.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
    {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : C.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
    {eta : C.PairForm (m + 1)} (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (b : Module.Basis ι ℝ 𝔤) (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hpair : IsCompositeSeamPairing G
      (feynmanState (Interaction.bf (m + 1) A.M b) c₁.gaugeData A.orientation
        A.boundaryOrientation)
      (feynmanState (Interaction.bf (m + 1) B.M b) c₂.gaugeData B.orientation
        B.boundaryOrientation) F)
    (hΨ : IsResidualPushforward G c₁ c₂ c F Ψ₀) {S : Set (GaugeFixing C)}
    (hS : ∀ (U : ResidualSpace C) chi0 chiDual0, IsComplexForms U eta chi0 chiDual0 →
      ∀ (M : Bool → c.gaugeData.Res → U.Res → ℝ) (K : U.Res → U.Res → ℝ)
      (hM : IsResidualReduction U (ResidualSpace.ofBases c) M)
      (hK : IsReducedKernel U (ResidualSpace.ofBases c) M K),
      GluedState.reducedFixing hM hK ∈ S) :
    ∃ g' ∈ S, ∃ (z : StateRing)
      (ξ : List (c.gaugeData.variables ι).Point → StateRing),
      PowerSeries.constantCoeff z = 1 ∧ (∀ a ∈ ({1} : Set StateRing), z * a ∈ ({1} : Set _)) ∧
      ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing ∧
      IsWordSymmetric c.gaugeData ξ ∧ HasDegree (-1) ξ ∧
      masterOperator (Interaction.bf (m + 1) C.M b) { c.gaugeData with eta := g'.propagator }
          C.boundaryOrientation ξ =
        HSub.hSub (α := List (c.gaugeData.variables ι).Point → StateRing)
          (β := List (c.gaugeData.variables ι).Point → StateRing) Ψ₀
          (z • feynmanState (Interaction.bf (m + 1) C.M b) (transportedBases c g').gaugeData
            C.orientation C.boundaryOrientation) := by
  obtain ⟨χ, ψ, hF, h, hχ, hψ⟩ := hJ.exists_isPropagatedComplex_of_isEmpty
  obtain rfl : chi = fun r => (χ r).1 := funext fun r => (hχ r).symm
  obtain rfl : chiDual = fun r => (ψ r).1 := funext fun r => (hψ r).symm
  obtain ⟨Vg⟩ := nonempty_gluedInteraction_bf G b
  have hU := h.isComplexForms
  refine (exists_fixing_of_restrictingFamilies (z := 1) h m.succ_ne_zero
    (isUnimodular_bf b htr) Vg hJ hF
    (feynmanMaster_joined_eq_zero_of_complexForms (U := h.shearedSpace) (σ := Equiv.refl _)
      (hσ := fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (satisfiesCME_bf b)
      (isUnimodular_bf b htr) hU (hiddenFacesVanish_bf hU.smooth_eta b))
    (hS h.shearedSpace _ _ hU) (fun M K hM hK μ θ θ' hθ hθ' hμ => ?_) hpair hΨ).imp
      fun g' ⟨hg', ξ, hξ⟩ => ⟨hg', 1, ξ, map_one _, fun a ha => by rwa [one_mul], hξ⟩
  exact exists_primitive_reduced_of_complexForms (U := h.shearedSpace) (c := c) hM hK
    (satisfiesCME_bf b) (isUnimodular_bf b htr)
    (fun ν χ₁ χ₂ hν => hiddenFacesVanish_bf (isSmoothOnTwoPointsIn_univ_iff.1
      ((isSmoothOnTwoPointsIn_univ_iff.2 (reducedSpace hM hK).smooth_propagator).add
        (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hν)))) b)
    hU (hJ.hasClassesOf_shearedSpace_of_isEmpty (fun _ => rfl) (fun _ => rfl) hF h) hμ hθ hθ'

/-- **The witness of gluing in split Chern–Simons theory along an empty seam**, with the constant
one, by a gauge fixing of a symmetric reduced space. -/
theorem exists_witness_splitChernSimons_of_isEmpty {A B' C : PolarisedManifold (1 + 1)}
    (G : BoundaryGluing A B' C) [IsEmpty G.S] {g₁ : GaugeFixing A} {g₂ : GaugeFixing B'}
    {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂} {g : GaugeFixing C} {c : ResidualBases g}
    {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : C.M) →
      TangentSpace (𝓡∂ (1 + 1 + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
    {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : C.M) →
      TangentSpace (𝓡∂ (1 + 1 + 1)) x [⋀^Fin (1 + 1 + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
    {eta : C.PairForm (1 + 1)} (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (h₁ : IsSymmetricUpToSmooth g₁.propagator) (h₂ : IsSymmetricUpToSmooth g₂.propagator)
    (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hcme : (Interaction.splitChernSimons C.M B e).SatisfiesCME)
    (hU : (Interaction.splitChernSimons C.M B e).IsUnimodular)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hpair : IsCompositeSeamPairing G
      (feynmanState (Interaction.splitChernSimons A.M B e) c₁.gaugeData A.orientation
        A.boundaryOrientation)
      (feynmanState (Interaction.splitChernSimons B'.M B e) c₂.gaugeData B'.orientation
        B'.boundaryOrientation) F)
    (hΨ : IsResidualPushforward G c₁ c₂ c F Ψ₀) {S : Set (GaugeFixing C)}
    (hS : ∀ (U : ResidualSpace C) chi0 chiDual0, IsComplexForms U eta chi0 chiDual0 →
      IsSymmetricUpToSmooth U.propagator →
      ∀ (M : Bool → c.gaugeData.Res → U.Res → ℝ) (K : U.Res → U.Res → ℝ)
      (hM : IsResidualReduction U (ResidualSpace.ofBases c) M)
      (hK : IsReducedKernel U (ResidualSpace.ofBases c) M K),
      GluedState.reducedFixing hM hK ∈ S) :
    ∃ g' ∈ S, ∃ ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing,
      IsWordSymmetric c.gaugeData ξ ∧ HasDegree (-1) ξ ∧
      masterOperator (Interaction.splitChernSimons C.M B e)
          { c.gaugeData with eta := g'.propagator } C.boundaryOrientation ξ =
        HSub.hSub (α := List (c.gaugeData.variables ι).Point → StateRing)
          (β := List (c.gaugeData.variables ι).Point → StateRing) Ψ₀
          ((1 : StateRing) • feynmanState (Interaction.splitChernSimons C.M B e)
            (transportedBases c g').gaugeData C.orientation C.boundaryOrientation) := by
  obtain ⟨χ, ψ, hF, h, hχ, hψ⟩ := hJ.exists_isPropagatedComplex_of_isEmpty
  obtain rfl : chi = fun r => (χ r).1 := funext fun r => (hχ r).symm
  obtain rfl : chiDual = fun r => (ψ r).1 := funext fun r => (hψ r).symm
  obtain ⟨Vg⟩ := nonempty_gluedInteraction_splitChernSimons G B e
  have hη := hJ.isSymmetricUpToSmooth_of_isEmpty h₁ h₂
  have hs := isSymmetricUpToSmooth_shearedSpace h hη
  have hC := h.isComplexForms
  exact exists_fixing_of_restrictingFamilies (z := 1) h two_ne_zero hU Vg hJ hF
    (feynmanMaster_joined_eq_zero_of_complexForms (U := h.shearedSpace) (σ := Equiv.refl _)
      (hσ := fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hcme hU hC
      (hiddenFacesVanish_of_symmetric even_two two_ne_zero rfl hC.smooth_eta hη (fun _ _ => rfl)
        hcme hU))
    (hS h.shearedSpace _ _ hC hs)
    (fun M K hM hK μ θ θ' hθ hθ' hμ => exists_primitive_reduced_of_complexForms
      (U := h.shearedSpace) (c := c) hM hK hcme hU
      (fun ν χ₁ χ₂ hν => hiddenFacesVanish_of_symmetric even_two two_ne_zero rfl
        (isSmoothOnTwoPointsIn_univ_iff.1
          ((isSmoothOnTwoPointsIn_univ_iff.2 (reducedSpace hM hK).smooth_propagator).add
            (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hν))))
        (isSymmetricUpToSmooth_add (isSymmetricUpToSmooth_add hs (isSmoothForm_kernelShift _ K))
          hν) (fun _ _ => rfl) hcme hU)
      hC (hJ.hasClassesOf_shearedSpace_of_isEmpty (fun _ => rfl) (fun _ => rfl) hF h) hμ hθ hθ')
    hpair hΨ

end QuantisationTheory.BVBFV

end
