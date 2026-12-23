/-
The witness of gluing for gauge fixings whose propagators have image charges at the seam.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SeamExistence
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.Proofs.RegularSymmetry
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.Proofs.SeamSettingMatching
import Canon.Lemmas.StatementNotions.BVBFV.JoinedSingularity
import Canon.Lemmas.StatementNotions.BVBFV.Regularisation
import Canon.Lemmas.StatementNotions.BVBFV.RegularWidths
import Canon.Lemmas.StatementNotions.BVBFV.SeamFactor

/-!
# The witness of gluing from image charges at the seam

Gauge fixings of the pieces whose propagators have image charges at a nonempty seam have, in all
bases, joined forms that are limits of forms with a width there on a complex of the glued manifold.
So the pushforward of the pairing of the sums over graphs of the pieces is that of a gauge fixing of
the glued manifold, up to an exact term.  In split Chern–Simons theory there is a constant, too: one
for each geometry of the seam.

## Main definitions

* `StatementNotions.BVBFV.SeamGeometry`: the geometries of a seam.
* `StatementNotions.BVBFV.HasJoinedWidths`: joined forms with widths on a complex.

## Main results

* `StatementNotions.BVBFV.HasSeamPropagators.hasJoinedWidths`
* `StatementNotions.BVBFV.HasJoinedWidths.exists_witness_bf`
* `StatementNotions.BVBFV.SeamGeometry.exists_witness_splitChernSimons`
-/

open Set Filter
open scoped Manifold ContDiff Topology Classical
open BVBFV FieldTheoryResults.BVBFV Manifold.LocalCohomology
open QuantisationTheory.BVBFV QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- **A geometry of the seam** of a gluing: an angular form, a height, a reflection and a retraction
near it. -/
structure SeamGeometry {m : ℕ} {A B C : PolarisedManifold (m + 1)} (G : BoundaryGluing A B C) where
  /-- The dimension of the space of the immersion. -/
  N : ℕ
  /-- The angular form. -/
  angular : AngularForm.Data (𝓡∂ (m + 2)) C.M N
  /-- The horizontal part of the immersion. -/
  horizontal : C.M → EuclideanSpace ℝ (Fin N)
  /-- The height. -/
  height : C.M → ℝ
  /-- The normal vector. -/
  normal : EuclideanSpace ℝ (Fin N)
  /-- The reflection. -/
  reflection : C.M → C.M
  /-- The neighbourhood of the seam. -/
  collar : Set C.M
  /-- The retraction to the seam. -/
  retraction : C.M → G.S
  /-- They fit together. -/
  isSeamGeometry : IsSeamGeometry G angular horizontal height normal reflection collar retraction

/-- The singularity of propagators at the seam. -/
def SeamGeometry.singularity {m : ℕ} {A B C : PolarisedManifold (m + 1)} {G : BoundaryGluing A B C}
    (K : SeamGeometry G) : C.PairForm (m + 1) :=
  meanPullback K.angular K.angular.e K.angular.e

/-- **Joined forms with widths**: off the seam limits of forms with a width on the complex of
families restricting to representatives of the pieces, up to the values of their propagator on the
diagonal, which are regularised at the seam.  For symmetric gauge fixings the propagator of the
families is symmetric up to smooth forms; that of the sheared space has the joined singularity. -/
def HasJoinedWidths {m : ℕ} {A B C : PolarisedManifold (m + 1)} {G : BoundaryGluing A B C}
    (K : SeamGeometry G) {g₁ : GaugeFixing A} {g₂ : GaugeFixing B} (c₁ : ResidualBases g₁)
    (c₂ : ResidualBases g₂) : Prop :=
  ∃ (k₁ : GaugeFixing A) (k₂ : GaugeFixing B)
    (χ : ∀ R, Manifold.relativeForms (𝓡∂ (m + 1 + 1)) C.M (𝓡 (m + 1)) C.incl C.aPart
      (joinedDegree c₁ c₂ R))
    (ψ : ∀ R, Manifold.relativeForms (𝓡∂ (m + 1 + 1)) C.M (𝓡 (m + 1)) C.incl C.bPart
      (m + 1 + 1 - joinedDegree c₁ c₂ R))
    (η : C.PairForm (m + 1)) (h : IsPropagatedComplex χ ψ (chiDifferential G c₁ c₂) η)
    (chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : C.M) →
      TangentSpace (𝓡∂ (m + 2)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ)
    (chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : C.M) →
      TangentSpace (𝓡∂ (m + 2)) x [⋀^Fin (m + 1 + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ)
    (eta eta' : C.PairForm (m + 1)) (W : Set C.M)
    (D : GaugeWidth (h.shearedSpace.gaugeData.withForms eta' chi chiDual)),
    (IsSymmetricUpToSmooth g₁.propagator → IsSymmetricUpToSmooth g₂.propagator →
      IsSymmetricUpToSmooth η) ∧
    HasJoinedSingularity G K.singularity g₁.propagator g₂.propagator h.shearedSpace.propagator ∧
    (∀ z : C.M × C.M, z.1 ≠ z.2 → eta' z = eta z) ∧
    IsRestrictingFamilies G (transportedBases c₁ k₁) (transportedBases c₂ k₂) χ ψ ∧
    IsJoinedForms G c₁ c₂ chi chiDual eta ∧ W ⊆ K.collar ∧
    IsSeamHeight C (range G.seam) W K.height ∧
    IsSeamFrame K.angular K.horizontal K.height K.normal W ∧ D.IsLimit (range G.seam) ∧
    D.HasWidthFamilies (range G.seam) W K.height K.horizontal K.normal ∧
    IsRegularisedFamily K.angular K.horizontal K.height K.normal G.seam K.retraction W D.eta ∧
    ∀ᶠ a in 𝓝[>] (0 : ℝ), IsComplexForms h.shearedSpace (D.eta a) (D.chi a) (D.chiDual a) ∧
      HasClassesOf h.shearedSpace (D.chi a) (D.chiDual a)

/-- **Gauge fixings whose propagators have image charges at the seam have joined forms with
widths** in all bases. -/
theorem HasSeamPropagators.hasJoinedWidths {n : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)}
    {G : BoundaryGluing P₁ P₂ P} [Nonempty G.S] {K : SeamGeometry G} {g₁ : GaugeFixing P₁}
    {g₂ : GaugeFixing P₂} (hg : HasSeamPropagators G K.angular K.reflection g₁ g₂)
    (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂) : HasJoinedWidths K c₁ c₂ := by
  have hS := K.isSeamGeometry
  obtain ⟨V, B, δ, δ', chi, chiDual, eta, χ, ψ, U, R, E, Ψ, T, hVW, hJ, hval, ⟨hA, hB⟩,
    ⟨hhA, hhB⟩, h, hR, hE, hχψ, hhalf, hΨ, hcol⟩ := hg.exists_joinedRegularisation hS c₁ c₂
  obtain ⟨k₁, k₂, hk, -, -⟩ := hS.exists_hasSeamGerms_matching g₁ g₂
  obtain ⟨ε₁, -, g₁', g₂', χ₁, ψ₁, hF, h₁, hev⟩ := exists_isComplexForms_regularWidths hJ hval
    (hk.representatives (transportedBases c₁ k₁) (transportedBases c₂ k₂)) hA hB h
  let eta' : P.PairForm (n + 1) := fun x =>
    if x.1 = x.2 ∧ x.1 ∉ range G.seam then
      R x - imageLimit K.angular K.horizontal K.height K.normal χ x else eta x
  have heta : ∀ z : P.M × P.M, z.1 ≠ z.2 → eta' z = eta z := fun z hz =>
    if_neg fun hh => hz hh.1
  obtain ⟨D, hDe, hDc, hDd, hlimit, hfam, hreg⟩ := h.exists_gaugeWidth
    (fun x hx => hS.immersion_eq x (hVW hx)) hS.shift hS.radial
    (fun x hx => hS.horizontal_eq x (hVW hx)) (fun s => (hχψ s).mono fun _ h => h.2) hR hE hhalf
    hΨ hcol (G := h₁.shearedSpace.gaugeData.withForms eta' chi chiDual)
    (fun x _ hx => heta x hx) (fun x hx => if_pos ⟨rfl, hx⟩)
    (fun K => ⟨hhA K, hJ.isSmoothFormOn_chi K⟩) (fun K => ⟨hhB K, hJ.isSmoothFormOn_chiDual K⟩)
  -- one small width carries the singularity to the space
  obtain ⟨ε, hc, hε⟩ := (hev.and (Ioo_mem_nhdsGT
    (show (0 : ℝ) < δ' / 32 by linarith [h.height_mem.1]))).exists
  have hspace := hc.1.isRegular_sub.smooth.isSmoothForm.const_smul (-1)
  refine ⟨g₁', g₂', χ₁, ψ₁, _, h₁, chi, chiDual, eta, eta', V, D, fun hs₁ hs₂ => ?_,
    (hasJoinedSingularity_regularPropagator hJ h hE hR hχψ hε).of_agreeNear
      (agreeNear_of_isSmoothForm hspace fun q _ => ?_), heta, hF, hJ, hVW, h.collar.isSeamHeight,
    h.frame, hlimit, hfam, hreg, hev.mono fun ε hε => ?_⟩
  · -- and the symmetry to it and from it to the first width
    have hU := isSymmetricUpToSmooth_add
      (isSymmetricUpToSmooth_regularPropagator hJ hs₁ hs₂ h hE hR hχψ hε) hspace
    rw [neg_one_smul, neg_sub, add_sub_cancel] at hU
    have h' := isSymmetricUpToSmooth_add hU h₁.isComplexForms.isRegular_sub.smooth.isSmoothForm
    rwa [add_sub_cancel] at h'
  · rw [Pi.smul_apply, neg_one_smul, Pi.sub_apply, neg_sub, add_sub_cancel]
  · rw [hDe ε, funext (hDc ε), funext (hDd ε)]
    exact hε

variable {ι : Type} [Fintype ι] [Nonempty ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **The witness of gluing of BF theory** from joined forms with widths. -/
theorem HasJoinedWidths.exists_witness_bf {m : ℕ} {A B C : PolarisedManifold (m + 1)}
    {G : BoundaryGluing A B C} {g₁ : GaugeFixing A} {g₂ : GaugeFixing B} {c₁ : ResidualBases g₁}
    {c₂ : ResidualBases g₂} {K : SeamGeometry G} (hw : HasJoinedWidths K c₁ c₂)
    (b : Module.Basis ι ℝ 𝔤)
    (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) {g : GaugeFixing C}
    {c : ResidualBases g} {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hpair : IsCompositeSeamPairing G
      (feynmanState (Interaction.bf (m + 1) A.M b) c₁.gaugeData A.orientation A.boundaryOrientation)
      (feynmanState (Interaction.bf (m + 1) B.M b) c₂.gaugeData B.orientation B.boundaryOrientation)
      F)
    (hΨ : IsResidualPushforward G c₁ c₂ c F Ψ₀) :
    ∃ g' ∈ (univ : Set (GaugeFixing C)), ∃ (z : StateRing)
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
  obtain ⟨k₁, k₂, χ, ψ, η, h, chi, chiDual, eta, eta', W, D, -, -, heta, hF, hJ, hWK, hW, hfr,
    hlimit, hfam, -, hD⟩ := hw
  exact QuantisationTheory.BVBFV.exists_witness_bf h b htr hF hJ hW hfr
    (fun x hx => K.isSeamGeometry.immersion_eq x (hWK hx)) heta D hlimit hfam hD hpair hΨ
    fun _ _ _ _ => mem_univ _

variable (ι) in
/-- **A witness of gluing**: up to an exact term the functional is a constant times the sum over
graphs of a gauge fixing of the given kind. -/
def HasWitness {n : ℕ} {C : PolarisedManifold n} (V : Interaction n C.M ι)
    (S : Set (GaugeFixing C)) (z : StateRing) {g : GaugeFixing C} (c : ResidualBases g)
    (Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∃ g' ∈ S, ∃ ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing,
    IsWordSymmetric c.gaugeData ξ ∧ HasDegree (-1) ξ ∧
    masterOperator V { c.gaugeData with eta := g'.propagator } C.boundaryOrientation ξ =
      HSub.hSub (α := List (c.gaugeData.variables ι).Point → StateRing)
        (β := List (c.gaugeData.variables ι).Point → StateRing) Ψ₀
        (z • feynmanState V (transportedBases c g').gaugeData C.orientation C.boundaryOrientation)

/-- **The witness of gluing of split Chern–Simons theory**, for symmetric gauge fixings with joined
forms with widths: one constant serves all of them at a geometry of the seam. -/
theorem SeamGeometry.exists_witness_splitChernSimons {A B' C : PolarisedManifold (1 + 1)}
    {G : BoundaryGluing A B' C} (K : SeamGeometry (m := 1) G) (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hcme : (Interaction.splitChernSimons C.M B e).SatisfiesCME)
    (hU : (Interaction.splitChernSimons C.M B e).IsUnimodular) :
    ∃ z : StateRing, PowerSeries.constantCoeff z = 1 ∧ HasOrderBound 0 z ∧
      ∀ {g₁ : GaugeFixing A} {g₂ : GaugeFixing B'} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂},
        HasJoinedWidths (m := 1) K c₁ c₂ → IsSymmetricUpToSmooth g₁.propagator →
        IsSymmetricUpToSmooth g₂.propagator → ∀ {g : GaugeFixing C} {c : ResidualBases g}
          {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
          {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}, IsCompositeSeamPairing G
            (feynmanState (Interaction.splitChernSimons A.M B e) c₁.gaugeData A.orientation
              A.boundaryOrientation)
            (feynmanState (Interaction.splitChernSimons B'.M B e) c₂.gaugeData B'.orientation
              B'.boundaryOrientation) F →
          IsResidualPushforward G c₁ c₂ c F Ψ₀ →
            HasWitness ι (Interaction.splitChernSimons C.M B e)
              {g' | IsSymmetricUpToSmooth g'.propagator ∧ HasJoinedSingularity G K.singularity
                g₁.propagator g₂.propagator g'.propagator} z c Ψ₀ := by
  have hS := K.isSeamGeometry
  obtain ⟨z, h1, hb, hz⟩ := exists_seamFactor (V := Interaction.splitChernSimons C.M B e)
    (seam := G.seam) (p := K.retraction) hS.frame (fun x hx => (hS.height_eq_zero x hx).1)
    hS.immersion_eq hS.shift hS.radial G.isCutAlong.2.1.1 hS.contMDiffOn_retraction
    hS.horizontal_eq rfl fun _ => rfl
  refine ⟨z, h1, hb, fun {g₁ g₂ c₁ c₂} hw hs₁ hs₂ {g c F Ψ₀} hpair hΨ => ?_⟩
  obtain ⟨k₁, k₂, χ, ψ, η, h, chi, chiDual, eta, eta', W, D, hη, hsing, heta, hF, hJ, hWK, hW, hfr,
    hlimit, hfam, hreg, hD⟩ := hw
  exact QuantisationTheory.BVBFV.exists_witness_splitChernSimons h B e hcme hU (hη hs₁ hs₂) hF hJ hW
    hfr (fun x hx => hS.immersion_eq x (hWK hx)) heta D hlimit hfam hD
    (fun hconv => hz D rfl hconv hlimit hWK hW hreg (hD.mono fun a ha => ha.1.smooth_eta)) hpair hΨ
    fun M L hM hL => ⟨isSymmetricUpToSmooth_reducedFixing hM hL
      (isSymmetricUpToSmooth_shearedSpace h (hη hs₁ hs₂)), hsing.of_agreeNear
        (agreeNear_of_isSmoothForm (isSmoothForm_kernelShift _ L) fun _ _ => rfl)⟩

end StatementNotions.BVBFV

end
