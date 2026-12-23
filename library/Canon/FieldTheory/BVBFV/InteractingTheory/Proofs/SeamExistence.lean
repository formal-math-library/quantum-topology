/-
The witness of gluing of BF and split Chern–Simons theory from forms with a width at the seam.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.EmptySeam
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SeamModels
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.OffDiagonal
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedConverges
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamWitness
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SplitModels
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.Proofs.SeamSettingMatching
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricRepresentatives

/-!
# The witness of gluing in the two models

Joined forms whose propagator agrees off the diagonal with a limit, off the seam, of forms with
a width on the complex of restricting families give the witness of gluing: in BF theory with the
constant one, in split Chern–Simons theory with a gauge fixing symmetric up to smooth forms where
the propagator of the families is.

## Main results

* `QuantisationTheory.BVBFV.exists_witness_bf`
* `QuantisationTheory.BVBFV.exists_witness_splitChernSimons`
* `QuantisationTheory.BVBFV.exists_isSymmetricUpToSmooth_hasBoundaryValuesOf`
-/

open Set Filter
open scoped Manifold ContDiff Topology Classical
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open ClusterLimit SeamRegularisation

variable {ι : Type} [Fintype ι] [Nonempty ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {m : ℕ} {A B C : PolarisedManifold (m + 1)} {G : BoundaryGluing A B C}
  {g₁ : GaugeFixing A} {g₂ : GaugeFixing B} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
  {χ : ∀ R, Manifold.relativeForms (𝓡∂ (m + 1 + 1)) C.M (𝓡 (m + 1)) C.incl C.aPart
    (joinedDegree c₁ c₂ R)}
  {ψ : ∀ R, Manifold.relativeForms (𝓡∂ (m + 1 + 1)) C.M (𝓡 (m + 1)) C.incl C.bPart
    (m + 1 + 1 - joinedDegree c₁ c₂ R)}
  {η : C.PairForm (m + 1)} (h : IsPropagatedComplex χ ψ (chiDifferential G c₁ c₂) η)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : C.M) →
    TangentSpace (𝓡∂ (m + 2)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : C.M) →
    TangentSpace (𝓡∂ (m + 2)) x [⋀^Fin (m + 1 + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta eta' : C.PairForm (m + 1)} {g : GaugeFixing C} {c : ResidualBases g}
  {N : ℕ} {A' : AngularForm.Data (𝓡∂ (m + 2)) C.M N} {seam W : Set C.M} {t : C.M → ℝ}
  {es : C.M → ClusterLimit.Coord N} {ν : ClusterLimit.Coord N}

/-- **The witness of gluing in BF theory**, with the constant one, by a gauge fixing of a reduced
space. -/
theorem exists_witness_bf (b : Module.Basis ι ℝ 𝔤)
    (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0)
    {k₁ : GaugeFixing A} {k₂ : GaugeFixing B}
    (hF : IsRestrictingFamilies G (transportedBases c₁ k₁) (transportedBases c₂ k₂) χ ψ)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hW : IsSeamHeight C seam W t) (hfr : IsSeamFrame A' es t ν W)
    (heW : ∀ x ∈ W, A'.e x = es x + t x • ν)
    (heta : ∀ z : C.M × C.M, z.1 ≠ z.2 → eta' z = eta z)
    (D : GaugeWidth (h.shearedSpace.gaugeData.withForms eta' chi chiDual))
    (hlimit : D.IsLimit seam) (hfam : D.HasWidthFamilies seam W t es ν)
    (hD : ∀ᶠ a in 𝓝[>] (0 : ℝ), IsComplexForms h.shearedSpace (D.eta a) (D.chi a) (D.chiDual a) ∧
      HasClassesOf h.shearedSpace (D.chi a) (D.chiDual a))
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hpair : IsCompositeSeamPairing G
      (feynmanState (Interaction.bf (m + 1) A.M b) c₁.gaugeData A.orientation
        A.boundaryOrientation)
      (feynmanState (Interaction.bf (m + 1) B.M b) c₂.gaugeData B.orientation
        B.boundaryOrientation) F)
    (hΨ : IsResidualPushforward G c₁ c₂ c F Ψ₀) {S : Set (GaugeFixing C)}
    (hS : ∀ (M : Bool → c.gaugeData.Res → h.shearedSpace.Res → ℝ)
      (K : h.shearedSpace.Res → h.shearedSpace.Res → ℝ)
      (hM : IsResidualReduction h.shearedSpace (ResidualSpace.ofBases c) M)
      (hK : IsReducedKernel h.shearedSpace (ResidualSpace.ofBases c) M K),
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
  obtain ⟨Vg⟩ := nonempty_gluedInteraction_bf G b
  have hB : ∀ t, ∀ a a' : Fin ((Interaction.bf (m + 1) C.M b).arity t),
      ((Interaction.bf (m + 1) C.M b).field t a).isRight = true →
      ((Interaction.bf (m + 1) C.M b).field t a').isRight = true → a = a' := by
    intro t a a'
    fin_cases a <;> fin_cases a' <;> simp [Interaction.bf]
  have hint₀ := feynmanStateConverges_congr_offDiagonal
    (G := h.shearedSpace.gaugeData.withForms eta chi chiDual) rfl eta' heta
    ((comap_pairCoordinates_feynmanState (U := h.shearedSpace) (σ := Equiv.refl _)
      (hσ := fun _ => rfl) (V := Interaction.bf (m + 1) C.M b)
      (chi := chi) (chiDual := chiDual) (eta := eta) (fun _ _ _ => rfl) (fun _ _ _ => rfl)).2
    (feynmanStateConverges_joinedData G c₁ c₂ (Nat.le_add_left 1 m) Vg hJ))
  have hmaster := feynmanMaster_joined_eq_zero_of_single_target (U := h.shearedSpace)
    (σ := Equiv.refl _) (hσ := fun _ => rfl) (V := Interaction.bf (m + 1) C.M b) (G := G)
    (c₁ := c₁) (c₂ := c₂) (chi := chi) (chiDual := chiDual) (η := eta') hW hfr heW hB
    (satisfiesCME_bf b) (isUnimodular_bf b htr) (fun _ _ _ => rfl) (fun _ _ _ => rfl) D hlimit hfam
    (hD.mono fun a ha => ⟨ha.1, hiddenFacesVanish_bf ha.1.smooth_eta b⟩)
  rw [show feynmanState (Interaction.bf (m + 1) C.M b) (joinedData c₁ c₂ G chi chiDual eta')
      C.orientation C.boundaryOrientation =
    feynmanState (Interaction.bf (m + 1) C.M b) (joinedData c₁ c₂ G chi chiDual eta)
      C.orientation C.boundaryOrientation from
    funext (feynmanState_congr_offDiagonal (G := joinedData c₁ c₂ G chi chiDual eta) rfl eta'
      heta)] at hmaster
  refine (exists_fixing_of_restrictingFamilies (z := 1) h m.succ_ne_zero (isUnimodular_bf b htr) Vg
    hJ hF hmaster hS (fun M K hM hK μ θ θ' hθ hθ' hμ => ?_) hpair hΨ).imp fun g' ⟨hg', ξ, hξ⟩ =>
      ⟨hg', 1, ξ, map_one _, fun a ha => by rwa [one_mul], hξ⟩
  have hh : ∀ (ν : C.PairForm (m + 1)) χ₁ χ₂,
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν →
        HiddenFacesVanish (Interaction.bf (m + 1) C.M b) ((reducedSpace hM hK).gaugeData.withForms
          ((reducedSpace hM hK).propagator + ν) χ₁ χ₂) :=
    fun ν χ₁ χ₂ hν => hiddenFacesVanish_bf (isSmoothOnTwoPointsIn_univ_iff.1
        ((isSmoothOnTwoPointsIn_univ_iff.2 (reducedSpace hM hK).smooth_propagator).add
          (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hν)))) b
  obtain ⟨ξ, hξ, hw, hd, he⟩ := exists_primitive_reduced_of_single_target
    (U := h.shearedSpace) (c := c) hM hK hW hfr heW hB (satisfiesCME_bf b) (isUnimodular_bf b htr)
    hh D hlimit hfam hD hint₀ hμ hθ hθ'
  refine ⟨ξ, hξ, hw, hd, fun l => (he l).trans ?_⟩
  rw [feynmanState_withForms_offDiagonal (G := (ResidualSpace.ofBases c).gaugeData) rfl (eta' + μ)
    (eta + μ) θ θ' (fun x hx => congrArg (· + μ x) (heta x hx)) l]

/-- **The witness of gluing in split Chern–Simons theory** by a gauge fixing of a reduced space: the
constant is any generalised limit of the quotients of the vacuum series. -/
theorem exists_witness_splitChernSimons {A B' C : PolarisedManifold 2} {G : BoundaryGluing A B' C}
    {g₁ : GaugeFixing A} {g₂ : GaugeFixing B'} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
    {χ : ∀ R, Manifold.relativeForms (𝓡∂ 3) C.M (𝓡 2) C.incl C.aPart (joinedDegree c₁ c₂ R)}
    {ψ : ∀ R, Manifold.relativeForms (𝓡∂ 3) C.M (𝓡 2) C.incl C.bPart
      (2 + 1 - joinedDegree c₁ c₂ R)}
    {η : C.PairForm 2} (h : IsPropagatedComplex χ ψ (chiDifferential G c₁ c₂) η)
    {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : C.M) →
      TangentSpace (𝓡∂ 3) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
    {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : C.M) →
      TangentSpace (𝓡∂ 3) x [⋀^Fin (2 + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
    {eta eta' : C.PairForm 2} {g : GaugeFixing C} {c : ResidualBases g}
    {N : ℕ} {A' : AngularForm.Data (𝓡∂ 3) C.M N} {seam W : Set C.M} {t : C.M → ℝ}
    {es : C.M → ClusterLimit.Coord N} {ν : ClusterLimit.Coord N}
    (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hcme : (Interaction.splitChernSimons C.M B e).SatisfiesCME)
    (hU : (Interaction.splitChernSimons C.M B e).IsUnimodular)
    (hη : IsSymmetricUpToSmooth η) {k₁ : GaugeFixing A} {k₂ : GaugeFixing B'}
    (hF : IsRestrictingFamilies G (transportedBases c₁ k₁) (transportedBases c₂ k₂) χ ψ)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hW : IsSeamHeight (n := 1) C seam W t) (hfr : IsSeamFrame A' es t ν W)
    (heW : ∀ x ∈ W, A'.e x = es x + t x • ν)
    (heta : ∀ z : C.M × C.M, z.1 ≠ z.2 → eta' z = eta z)
    (D : GaugeWidth (n := 1) (h.shearedSpace.gaugeData.withForms eta' chi chiDual))
    (hlimit : D.IsLimit seam) (hfam : D.HasWidthFamilies seam W t es ν)
    (hD : ∀ᶠ a in 𝓝[>] (0 : ℝ), IsComplexForms h.shearedSpace (D.eta a) (D.chi a) (D.chiDual a) ∧
      HasClassesOf h.shearedSpace (D.chi a) (D.chiDual a))
    {z : StateRing} (hz : FeynmanStateConverges (Interaction.splitChernSimons C.M B e)
        (h.shearedSpace.gaugeData.withForms eta' chi chiDual) C.orientation C.boundaryOrientation →
      IsQuotientLimit (𝓝[>] 0)
        (fun a => feynmanState (Interaction.splitChernSimons C.M B e) (D.data a) C.orientation
          C.boundaryOrientation [])
        (feynmanState (Interaction.splitChernSimons C.M B e)
          (h.shearedSpace.gaugeData.withForms eta' chi chiDual) C.orientation
          C.boundaryOrientation []) z)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hpair : IsCompositeSeamPairing G
      (feynmanState (Interaction.splitChernSimons A.M B e) c₁.gaugeData A.orientation
        A.boundaryOrientation)
      (feynmanState (Interaction.splitChernSimons B'.M B e) c₂.gaugeData B'.orientation
        B'.boundaryOrientation) F)
    (hΨ : IsResidualPushforward G c₁ c₂ c F Ψ₀) {S : Set (GaugeFixing C)}
    (hS : ∀ (M : Bool → c.gaugeData.Res → h.shearedSpace.Res → ℝ)
      (K : h.shearedSpace.Res → h.shearedSpace.Res → ℝ)
      (hM : IsResidualReduction h.shearedSpace (ResidualSpace.ofBases c) M)
      (hK : IsReducedKernel h.shearedSpace (ResidualSpace.ofBases c) M K),
      GluedState.reducedFixing hM hK ∈ S) :
    ∃ g' ∈ S, ∃ ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing,
      IsWordSymmetric c.gaugeData ξ ∧ HasDegree (-1) ξ ∧
      masterOperator (Interaction.splitChernSimons C.M B e)
          { c.gaugeData with eta := g'.propagator } C.boundaryOrientation ξ =
        HSub.hSub (α := List (c.gaugeData.variables ι).Point → StateRing)
          (β := List (c.gaugeData.variables ι).Point → StateRing) Ψ₀
          (z • feynmanState (Interaction.splitChernSimons C.M B e)
            (transportedBases c g').gaugeData C.orientation C.boundaryOrientation) := by
  obtain ⟨Vg⟩ := nonempty_gluedInteraction_splitChernSimons G B e
  have hs := isSymmetricUpToSmooth_shearedSpace h hη
  have hhidden : ∀ (μ : C.PairForm 2) χ₁ χ₂, IsSmoothOnTwoPoints C μ → IsSymmetricUpToSmooth μ →
      HiddenFacesVanish (Interaction.splitChernSimons C.M B e)
        (h.shearedSpace.gaugeData.withForms μ χ₁ χ₂) := fun μ _ _ hμ hsym =>
    hiddenFacesVanish_of_symmetric even_two two_ne_zero rfl hμ hsym (fun _ _ => rfl) hcme hU
  have hint₀ := feynmanStateConverges_congr_offDiagonal
    (G := h.shearedSpace.gaugeData.withForms eta chi chiDual) rfl eta' heta
    ((comap_pairCoordinates_feynmanState (U := h.shearedSpace) (σ := Equiv.refl _)
      (hσ := fun _ => rfl) (V := Interaction.splitChernSimons C.M B e)
      (chi := chi) (chiDual := chiDual) (eta := eta) (fun _ _ _ => rfl) (fun _ _ _ => rfl)).2
    (feynmanStateConverges_joinedData G c₁ c₂ one_le_two Vg hJ))
  have hstate := funext (feynmanState_congr_offDiagonal (ι := ι)
    (V := Interaction.splitChernSimons C.M B e)
    (G := joinedData c₁ c₂ G chi chiDual eta) rfl eta' heta)
  exact exists_fixing_of_restrictingFamilies h two_ne_zero hU Vg hJ hF
    (Eq.trans (congrArg (fun F => feynmanMaster (Interaction.splitChernSimons C.M B e)
        h.shearedSpace (comap (pairCoordinates G c₁ c₂ h.shearedSpace (Equiv.refl _) fun _ => rfl)
          F)) hstate).symm
      (feynmanMaster_joined_eq_zero_of_openGraphs (m := 1) (hσ := fun _ => rfl) hW hfr heW rfl
      (fun _ => rfl) hcme hU (fun _ _ _ => rfl) (fun _ _ _ => rfl) D hlimit hfam
      (hD.mono fun a ha => ⟨ha.1, hhidden _ _ _ ha.1.smooth_eta
        (by simpa using isSymmetricUpToSmooth_add hs ha.1.isRegular_sub.smooth.isSmoothForm)⟩)
      hint₀))
    hS
    (fun M K hM hK μ θ θ' hθ hθ' hμ => by
      obtain ⟨ξ, hξ, hw, hd, he⟩ := exists_primitive_reduced_of_openGraphs (m := 1) hM hK
        hW hfr heW rfl (fun _ => rfl) hcme hU
        (fun ν χ₁ χ₂ hν => hiddenFacesVanish_of_symmetric even_two two_ne_zero rfl
          (isSmoothOnTwoPointsIn_univ_iff.1
            ((isSmoothOnTwoPointsIn_univ_iff.2 (reducedSpace hM hK).smooth_propagator).add
              (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hν))))
          (isSymmetricUpToSmooth_add (isSymmetricUpToSmooth_add hs (isSmoothForm_kernelShift _ K))
            hν) (fun _ _ => rfl) hcme hU)
        D hlimit hfam hD hint₀ (hz hint₀) hμ hθ hθ'
      refine ⟨ξ, hξ, hw, hd, fun l => (he l).trans ?_⟩
      rw [feynmanState_withForms_offDiagonal (G := (ResidualSpace.ofBases c).gaugeData) rfl
        (eta' + μ) (eta + μ) θ θ' (fun x hx => congrArg (· + μ x) (heta x hx)) l])
    hpair hΨ

/-- **Symmetric gauge fixings with given values on the boundary.** -/
theorem exists_isSymmetricUpToSmooth_hasBoundaryValuesOf {P : PolarisedManifold (m + 1)}
    (g : GaugeFixing P) :
    ∃ k : GaugeFixing P, IsSymmetricUpToSmooth k.propagator ∧ HasBoundaryValuesOf k g := by
  obtain ⟨c, U, hU, hbU, hc, hcb, hfix⟩ := exists_boundaryRetraction P
  choose repA hA hA0 hAc using fun p =>
    exists_collarRepresentatives hU hbU hc hcb hfix P.isClopen_aPart p
  choose repB hB hB0 hBc using fun p =>
    exists_collarRepresentatives hU hbU hc hcb hfix P.isClopen_aPart.compl p
  obtain ⟨η, hη, hs⟩ := exists_isPropagator_isSymmetricUpToSmooth P hA hB hA0 hB0
  obtain ⟨k, ν, ⟨hν, -⟩, hk, hkA, hkB, hkη⟩ := exists_gaugeFixing_boundaryMatching hU hbU hc hcb
    hfix ⟨repA, hA, repB, hB, η, hη⟩ g (fun p x => ⟨hA0 p x, hAc p x⟩)
    fun p x => ⟨hB0 p x, fun z hz => hBc p x z (by rwa [compl_compl])⟩
  exact ⟨k, hk ▸ isSymmetricUpToSmooth_add hs hν, fun q x => (hkA q x).value,
    fun q x => (hkB q x).value, hkη⟩

end QuantisationTheory.BVBFV

end
