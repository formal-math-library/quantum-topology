/-
Gluing of the states of gauge fixings with image charges at the seam.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SeamWitness
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Proofs.Admissible
import Canon.Lemmas.StatementNotions.BVBFV.DiagonalValues

/-!
# Gluing for gauge fixings with image charges at the seam

The propagators of the two pieces may be, near the seam and up to smooth forms, one angular form
less its image under a reflection.  The class of such pairs of gauge fixings is not empty, also for
given values on the boundary, and with a pair it contains all whose propagators differ from its own
by smooth forms near the seam.  In BF and in split Chern–Simons theory the sums over graphs of all
of them glue to that of a gauge fixing of the whole, up to a constant and an exact term.

## Main definitions

* `StatementNotions.BVBFV.HasImageCharges`: the class.

## Main results

* `StatementNotions.BVBFV.exists_hasImageCharges`: such gauge fixings exist.
* `StatementNotions.BVBFV.HasImageCharges.of_smooth`: smooth changes near the seam.
* `StatementNotions.BVBFV.exists_witness_bf_of_imageCharges`,
  `StatementNotions.BVBFV.exists_witness_splitChernSimons_of_imageCharges`: gluing.
-/

open Set Filter
open scoped Manifold ContDiff Topology Classical
open BVBFV FieldTheoryResults.BVBFV Manifold.LocalCohomology QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {m : ℕ} {A B C : PolarisedManifold (m + 1)} {G : BoundaryGluing A B C}
  {g₁ k₁ : GaugeFixing A} {g₂ k₂ : GaugeFixing B}

variable (g₁ g₂) in
/-- **Gauge fixings with image charges at the seam** for a geometry there: the propagators, with
suitable values at pairs of equal points, are near it the mean of the angular form less its image,
up to smooth forms. -/
def SeamGeometry.HasImageCharges (K : SeamGeometry G) : Prop :=
  ∃ (η₁ : A.PairForm (m + 1)) (h₁ : ∀ q : A.M × A.M, q.1 ≠ q.2 → η₁ q = g₁.propagator q)
    (η₂ : B.PairForm (m + 1)) (h₂ : ∀ q : B.M × B.M, q.1 ≠ q.2 → η₂ q = g₂.propagator q),
    HasSeamPropagators G K.angular K.reflection (changeDiagonal g₁ η₁ h₁) (changeDiagonal g₂ η₂ h₂)

variable (G g₁ g₂) in
/-- **Gauge fixings with image charges at the seam** for some geometry there. -/
def HasImageCharges : Prop :=
  ∃ K : SeamGeometry G, K.HasImageCharges g₁ g₂

/-- **Gauge fixings with image charges exist**, symmetric up to smooth forms and with given values
on the boundary. -/
theorem exists_hasImageCharges [Nonempty G.S] (k₁ : GaugeFixing A) (k₂ : GaugeFixing B) :
    ∃ (g₁ : GaugeFixing A) (g₂ : GaugeFixing B), HasImageCharges G g₁ g₂ ∧
      (IsSymmetricUpToSmooth g₁.propagator ∧ IsSymmetricUpToSmooth g₂.propagator) ∧
      HasBoundaryValuesOf g₁ k₁ ∧ HasBoundaryValuesOf g₂ k₂ := by
  obtain ⟨N, A', es, t, ν, r, W, p, hS⟩ := exists_isSeamGeometry G
  obtain ⟨g₁, g₂, hg, hm₁, hm₂⟩ := hS.exists_hasSeamGerms_matching k₁ k₂
  exact ⟨g₁, g₂, ⟨⟨N, A', es, t, ν, r, W, p, hS⟩, g₁.propagator, fun _ _ => rfl, g₂.propagator,
    fun _ _ => rfl, hg.hasSeamPropagators⟩, ⟨hg.symmetric_fst, hg.symmetric_snd⟩, hm₁, hm₂⟩

/-- **Smooth changes near the seam keep image charges.** -/
theorem HasImageCharges.of_smooth (h : HasImageCharges G k₁ k₂)
    (h₁ : ∀ s, ∃ (O : Set (A.M × A.M)) (γ : A.PairForm (m + 1)), IsOpen O ∧
      (seamPointFst G s, seamPointFst G s) ∈ O ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) O γ ∧
      ∀ q ∈ O, q.1 ≠ q.2 → g₁.propagator q - k₁.propagator q = γ q)
    (h₂ : ∀ s, ∃ (O : Set (B.M × B.M)) (γ : B.PairForm (m + 1)), IsOpen O ∧
      (seamPointSnd G s, seamPointSnd G s) ∈ O ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) O γ ∧
      ∀ q ∈ O, q.1 ≠ q.2 → g₂.propagator q - k₂.propagator q = γ q) :
    HasImageCharges G g₁ g₂ := by
  obtain ⟨K, θ₁, hθ₁, θ₂, hθ₂, ⟨γ₁, hγ₁, e₁⟩, γ₂, hγ₂, e₂⟩ := h
  have key : ∀ {Q : PolarisedManifold (m + 1)} {j : G.S → Q.M} (hj : Continuous j)
      {g k : GaugeFixing Q} {θ η₀ γ' : Q.PairForm (m + 1)}
      (_ : ∀ q : Q.M × Q.M, q.1 ≠ q.2 → θ q = k.propagator q)
      (_ : Manifold.IsSmoothForm ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) γ')
      (_ : ∀ s, ∀ᶠ q in 𝓝 (j s, j s), θ q = η₀ q - γ' q)
      (_ : ∀ s, ∃ (O : Set (Q.M × Q.M)) (γ : Q.PairForm (m + 1)), IsOpen O ∧ (j s, j s) ∈ O ∧
        Manifold.IsSmoothFormOn ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) O γ ∧
        ∀ q ∈ O, q.1 ≠ q.2 → g.propagator q - k.propagator q = γ q),
      ∃ η : Q.PairForm (m + 1), (∀ q : Q.M × Q.M, q.1 ≠ q.2 → η q = g.propagator q) ∧
        ∃ γ : Q.PairForm (m + 1),
          Manifold.IsSmoothForm ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) γ ∧
          ∀ s, ∀ᶠ q in 𝓝 (j s, j s), η q = η₀ q - γ q := by
    intro Q j hj g k θ η₀ γ' hθ hγ' he h
    refine exists_changeDiagonal_germ hj fun s => ?_
    obtain ⟨O, γ, hO, hs, hγ, hOγ⟩ := h s
    refine ⟨O ∩ interior {q | θ q = η₀ q - γ' q}, γ' - γ, hO.inter isOpen_interior,
      ⟨hs, mem_interior_iff_mem_nhds.2 (he s)⟩,
      ((hγ'.isSmoothFormOn _).sub hγ).mono inter_subset_left, fun q hq hne => ?_⟩
    have h2 : q ∈ {q | θ q = η₀ q - γ' q} := interior_subset hq.2
    rw [Pi.sub_apply, ← hOγ q hq.1 hne, ← hθ q hne, show θ q = _ from h2]
    abel
  obtain ⟨η₁, hη₁, γ₁', hγ₁', e₁'⟩ := key (contMDiff_seamPointFst G).continuous hθ₁ hγ₁ e₁ h₁
  obtain ⟨η₂, hη₂, γ₂', hγ₂', e₂'⟩ := key (contMDiff_seamPointSnd G).continuous hθ₂ hγ₂ e₂ h₂
  exact ⟨K, η₁, hη₁, η₂, hη₂, ⟨γ₁', hγ₁', e₁'⟩, γ₂', hγ₂', e₂'⟩

variable {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **The witness of gluing of BF theory** for gauge fixings that have image charges at a seam with
points. -/
theorem exists_witness_bf_of_imageCharges [Nonempty ι]
    (h : Nonempty G.S → HasImageCharges G g₁ g₂) (b : Module.Basis ι ℝ 𝔤)
    (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) {c₁ : ResidualBases g₁}
    {c₂ : ResidualBases g₂} {g : GaugeFixing C} {c : ResidualBases g}
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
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
  rcases isEmpty_or_nonempty G.S with hne | hne
  · obtain ⟨chi, chiDual, eta, hJ⟩ := exists_isJoinedForms G c₁ c₂
    exact exists_witness_bf_of_isEmpty G hJ b htr hpair hΨ fun _ _ _ _ _ _ _ _ => mem_univ _
  obtain ⟨K, η₁, h₁, η₂, h₂, hg⟩ := h hne
  rw [← feynmanState_changeDiagonal h₁, ← feynmanState_changeDiagonal h₂] at hpair
  have hpair' := isCompositeSeamPairing_transportedBases (c₁ := c₁) (c₂ := c₂)
    (changeDiagonal g₁ η₁ h₁) (changeDiagonal g₂ η₂ h₂) hpair
  exact (hg.hasJoinedWidths (transportedBases c₁ _) (transportedBases c₂ _)).exists_witness_bf b
    htr hpair' (isResidualPushforward_transportedBases _ _ hΨ)

/-- **The witness of gluing of split Chern–Simons theory**, for symmetric gauge fixings that have
image charges for one geometry of a seam with points: one constant serves all of them, with gauge
fixings of the whole whose singularities are given by theirs. -/
theorem exists_witness_splitChernSimons_of_imageCharges [Nonempty ι]
    {A B' C : PolarisedManifold 2} {G : BoundaryGluing A B' C}
    {R : GaugeFixing A → GaugeFixing B' → Prop} (h : Nonempty G.S → ∃ K : SeamGeometry (m := 1) G,
      ∀ g₁ g₂, R g₁ g₂ → K.HasImageCharges (m := 1) g₁ g₂)
    (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hcme : (Interaction.splitChernSimons C.M B e).SatisfiesCME)
    (hU : (Interaction.splitChernSimons C.M B e).IsUnimodular) :
    ∃ (z : StateRing) (θ : C.PairForm 2), PowerSeries.constantCoeff z = 1 ∧ HasOrderBound 0 z ∧
      ∀ {g₁ : GaugeFixing A} {g₂ : GaugeFixing B'}, R g₁ g₂ → IsSymmetricUpToSmooth g₁.propagator →
        IsSymmetricUpToSmooth g₂.propagator → ∀ {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
          {g : GaugeFixing C} {c : ResidualBases g}
          {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
          {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}, IsCompositeSeamPairing G
            (feynmanState (Interaction.splitChernSimons A.M B e) c₁.gaugeData A.orientation
              A.boundaryOrientation)
            (feynmanState (Interaction.splitChernSimons B'.M B e) c₂.gaugeData B'.orientation
              B'.boundaryOrientation) F →
          IsResidualPushforward G c₁ c₂ c F Ψ₀ →
            HasWitness ι (Interaction.splitChernSimons C.M B e)
              {g' | IsSymmetricUpToSmooth g'.propagator ∧
                HasJoinedSingularity G θ g₁.propagator g₂.propagator g'.propagator} z c Ψ₀ := by
  rcases isEmpty_or_nonempty G.S with hne | hne
  · refine ⟨1, 0, map_one _, by simpa using hasOrderBound_algebraMap 1,
      fun {g₁ g₂} _ hs₁ hs₂ {c₁ c₂ g c F Ψ₀} hpair hΨ => ?_⟩
    obtain ⟨chi, chiDual, eta, hJ⟩ := exists_isJoinedForms G c₁ c₂
    refine exists_witness_splitChernSimons_of_isEmpty G hJ hs₁ hs₂ B e hcme hU hpair hΨ
      fun U _ _ hC hs M K hM hK => ⟨isSymmetricUpToSmooth_reducedFixing hM hK hs, ?_⟩
    refine ((hasJoinedSingularity_of_isEmpty hJ).of_agreeNear (agreeNear_of_isSmoothForm
      (hC.isRegular_sub.smooth.isSmoothForm.const_smul (-1)) fun q _ => ?_)).of_agreeNear
        (agreeNear_of_isSmoothForm (isSmoothForm_kernelShift _ K) fun _ _ => rfl)
    rw [Pi.smul_apply, neg_one_smul, Pi.sub_apply, neg_sub, add_sub_cancel]
  obtain ⟨K, hK⟩ := h hne
  obtain ⟨z, h1, hb, hz⟩ :=
    K.exists_witness_splitChernSimons (A := A) (B' := B') B e hcme hU
  refine ⟨z, K.singularity, h1, hb, fun {g₁ g₂} hR hs₁ hs₂ {c₁ c₂ g c F Ψ₀} hpair hΨ => ?_⟩
  obtain ⟨η₁, h₁, η₂, h₂, hg⟩ := hK g₁ g₂ hR
  rw [← feynmanState_changeDiagonal h₁, ← feynmanState_changeDiagonal h₂] at hpair
  have hpair' := isCompositeSeamPairing_transportedBases (c₁ := c₁) (c₂ := c₂)
    (changeDiagonal g₁ η₁ h₁) (changeDiagonal g₂ η₂ h₂) hpair
  refine (hz (hg.hasJoinedWidths (transportedBases c₁ _) (transportedBases c₂ _))
    (isSymmetricUpToSmooth_congr hs₁ h₁) (isSymmetricUpToSmooth_congr hs₂ h₂) hpair'
    (isResidualPushforward_transportedBases _ _ hΨ)).imp fun g' ⟨⟨hs, hj⟩, he⟩ => ⟨⟨hs, hj.congr
      (agreeNear_of_isSmoothForm Manifold.isSmoothForm_zero fun q hq => ?_)
      (agreeNear_of_isSmoothForm Manifold.isSmoothForm_zero fun q hq => ?_)⟩, he⟩
  · exact (h₁ q hq).trans (add_zero _).symm
  · exact (h₂ q hq).trans (add_zero _).symm

end StatementNotions.BVBFV

end
