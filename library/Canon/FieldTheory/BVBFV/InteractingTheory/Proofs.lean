/-
Proof that BF and Chern-Simons theories are perturbative BV-BFV theories.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ChangeOfData
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.MasterEquationPart
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ReflectedGaugeFixings
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SingularGaugeChange
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.States
import Canon.FieldTheory.BVBFV.InteractingTheory.Statements
import Canon.Lemmas.FurtherNotions.BVBFV.ShortLoopKernel
import Canon.Lemmas.StatementNotions.BVBFV.SymmetricGerm
import Canon.Lemmas.FieldTheoryResults.BVBFV.BFVOperator
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedSeries
import Canon.FieldTheoryResults.BVBFV.Proofs.SeamMatching

/-!
# Proof that BF and Chern-Simons theories are perturbative BV-BFV theories

## Main results

* `BVBFV.bf_splitChernSimons_isPerturbativeBVBFVTheory_proved`
-/

open scoped Manifold ContDiff Topology
open Module QuantisationTheory.BVBFV StatementNotions.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

open Manifold Supplements in
/-- The zero form, as a change of gauge fixing that leaves the propagator as it is. -/
private theorem exists_trivialChange {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι]
    [DecidableEq ι] {V : Interaction (m + 1) P.M ι} {g : GaugeFixing P}
    (h : ∀ c : ResidualBases g, HiddenFacesVanish V c.gaugeData) :
    ∃ θ : P.PairForm m, IsSmoothOnTwoPoints P θ ∧
      (g.propagator = g.propagator +
        Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ) ∧
      ∀ f : P.M → ℝ, (g.propagator = g.propagator +
        Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) fun x => f x.1 • θ x) := by
  obtain ⟨θ, hθ, -⟩ := isFreeChange_refl h
  have h0 : Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (0 : P.PairForm m) = 0 :=
    map_zero (extDerivLinear ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (P.M × P.M) m)
  have e : (fun x : P.M × P.M => (0 : ℝ) • θ x) = (0 : P.PairForm m) :=
    funext fun x => zero_smul ℝ (θ x)
  have hs : ∀ f : P.M → ℝ,
      (fun x : P.M × P.M => f x.1 • (0 : P.PairForm m) x) = (0 : P.PairForm m) :=
    fun f => funext fun x => smul_zero (f x.1)
  have hsmooth := isSmoothOnTwoPointsIn_univ_iff.1
    ((isSmoothOnTwoPointsIn_univ_iff.2 hθ).fun_smul (contMDiff_const (c := (0 : ℝ))))
  exact ⟨0, (congrArg (fun θ : P.PairForm m => IsSmoothOnTwoPoints P θ) e).mp hsmooth,
    (add_zero _).symm.trans (congrArg (g.propagator + ·) h0.symm),
    fun f => (add_zero _).symm.trans (congrArg (g.propagator + ·) (h0.symm.trans
      (congrArg (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))) (hs f).symm)))⟩

/-- **BF and Chern-Simons theories are perturbative BV-BFV theories.**  The claims on Chern-Simons
theory are not empty: gauge fixings symmetric up to smooth forms are free of anomalies
(`isFreeChange_of_isSymmetricUpToSmooth`), and all are where none has hidden faces
(`isFreeChange_of_forall`).

Route: Stokes on compactified configuration spaces, which gives the modified quantum master
equation, is `FieldTheoryResults.BVBFV.masterEquationPart`, and `Ω` is a coboundary operator by
`ResidualSpace.isBFVOperator_boundaryOperator`.  The vanishing theorems for hidden faces are
`hiddenFacesVanish_bf_gaugeData` and `hiddenFacesVanishBeyondTwo_of_isSymmetricUpToSmooth`, and the
framing dependent term of Chern-Simons theory is `exists_framingFunction`.  The change of data is
`exists_areEquivalentThrough_bf` and `haveEquivalentStates_splitChernSimons`, one for each two
singularities by `exists_conjugationFunction`, and for other representatives of the residual fields
`exists_isPushforward_ofBases`.  States are glued by
`exists_isGluedSeries`, their torsion factors by `exists_pushforward_of_fibreIntegral` from the
gluing of torsions, which the source takes from Milnor
(`IsGluingSequence.torsionHalfDensity_glue`), and the result is that of the whole by
`exists_hasWitness_bf` and `exists_hasWitness_splitChernSimons`.
Departure: the glued propagator is singular at the seam, so it is not a propagator of the whole.
Instead the gauge fixings of the pieces have image charges at the seam
(`exists_reflected_gaugeFixings`).  Then the joined forms are limits of propagators of the whole,
and the master equation and the equivalence pass to the limit (`exists_witness_bf_of_imageCharges`,
`exists_witness_splitChernSimons_of_imageCharges`). -/
theorem bf_splitChernSimons_isPerturbativeBVBFVTheory_proved (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {ι : Type} [Fintype ι] [DecidableEq ι] :
    let Claims := fun (m : ℕ)
        (V : ∀ M : PolarisedManifold (m + 1), BFLikeTheory (m + 1) M.M (1 : ι → ℤ)) (CS : Prop) =>
      let n := m + 1
      let Mfd := PolarisedManifold n
      let J := 𝓡∂ (n + 1)
      let I := J.prod J
      let Series := PowerSeries (LaurentPolynomial ℂ)
      let Functional := fun (M : Mfd) {ρ : Type} (deg : ρ → ℕ) =>
        List (compositeSpace n M.N ι ρ M.aPart deg).Point → Series
      let Form := fun (k : ℕ) (M : Mfd) => (x : M.M × M.M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
      let η : ∀ {M : Mfd}, GaugeFixing M → Form n M := fun g => g.propagator
      let Agree := fun {M : Mfd} (s : Set M.M) (θ κ : Form n M) =>
        ∃ U ∈ 𝓝ˢ s, ∃ γ : Form n M, Manifold.IsSmoothForm I γ ∧
          ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → θ x = κ x + γ x
      let 𝓥 := fun {M : Mfd} {g : GaugeFixing M} (c : ResidualBases g) =>
        (ResidualSpace.ofBases c : ResidualSpace M)
      let States := fun {M : Mfd} {g : GaugeFixing M} (c : ResidualBases g) =>
        {Ψ : Functional M (𝓥 c).deg | (𝓥 c).IsState (V M) Ψ}
      let NoHiddenFaces := fun {M : Mfd} (g : GaugeFixing M) =>
        ∀ (c : ResidualBases g) (j e : ℕ) w x q (v : Fin q → _), 0 < j →
          ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (j + 2) × Fin (j + 2))) e, ∑ place,
            (𝓥 c).bulkFace (V M) (fun a b => E (a, b)) w place x v = 0
      let S := fun M : Mfd => {g : GaugeFixing M | CS → ∃ k : Form n M, AreTSymmetric (η g) k ∧
        ∀ x, J.IsInteriorPoint x → Agree {x} (η g) k}
      let K := fun M : Mfd => {g : GaugeFixing M | ∃ g' ∈ S M, ∃ θ : Form m M,
        IsSmoothOnTwoPoints M θ ∧ Agree Set.univ (η g') (η g + Manifold.extDeriv I θ) ∧
          ∀ f : M.M → ℝ, ContMDiff J 𝓘(ℝ) ∞ f → ∃ U : GaugeFixing M,
            η U = (η g + Manifold.extDeriv I fun x => f x.1 • θ x) ∧ NoHiddenFaces U}
      let 𝔸 := fun M : Mfd => {f : Functional M Empty.elim |
        ∀ l, f l ≠ 0 → ∀ x ∈ l, ∃ a, x.1 = Sum.inr (true, a)}
      let IsFraming := fun z : Series => z.constantCoeff = 1 ∧ (CS ∨ z = 1)
      ∃ (F : ∀ M : Mfd, GaugeFixing M → Series) (u : ∀ M : Mfd, GaugeFixing M → GaugeFixing M →
          Functional M Empty.elim → Functional M Empty.elim),
        let Equivalent := fun {M : Mfd} (g g' : GaugeFixing M) =>
          ∀ (c : ResidualBases g) (c' : ResidualBases g'), ∀ Ψ ∈ States c, ∀ Ψ' ∈ States c',
            ∃ R, ∃ Φ : Functional M (𝓥 c').deg, (𝓥 c).IsPushforward (𝓥 c') R ⊥ Ψ Φ ∧
              (𝓥 c).IsChangeOfData (V M) (𝓥 c') (u M g g') (F M g • Φ) (F M g' • Ψ')
        (∀ M (g g' k k' : GaugeFixing M), IsFraming (F M g) ∧
          (Agree Set.univ (η g) (η k) → F M g = F M k ∧ u M g k = id ∧
            (Agree Set.univ (η g') (η k') → u M g g' = u M k k')) ∧
          (IsEmpty M.N → u M g g' = id) ∧
          (CS ∨ ∀ f ∈ 𝔸 M, u M g g' f ∈ 𝔸 M ∧ u M g g' f [] = f [])) ∧
        (∀ M (g : GaugeFixing M) (c : ResidualBases g), NoHiddenFaces g →
          (∃ Ω : Functional M Empty.elim → Functional M Empty.elim,
            (𝓥 c).IsBFVOperator (V M) Ω) ∧ (States c).Nonempty ∧
          ∀ Ψ ∈ States c, @Eq (Functional M _) ((𝓥 c).masterOperator (V M) Ψ) 0) ∧
        (∀ M, (IsLieAbelian 𝔤 → CS ∨ ∀ g : GaugeFixing M, NoHiddenFaces g) ∧
          ((∀ g : GaugeFixing M, NoHiddenFaces g) → ∀ g, g ∈ K M) ∧
          ∀ g ∈ K M, ∀ g' ∈ K M, Equivalent g g') ∧
        ∀ (M₁ M₂ M : Mfd) (G : BoundaryGluing M₂ M₁ M),
          let σ := Set.range G.seam
          let f₁ := G.fold ∘ Sum.inr
          let f₂ := G.fold ∘ Sum.inl
          ∃ k ∈ S M, ∃ (r : M.M → M.M) (E : GaugeFixing M₁ → GaugeFixing M₂ → Series),
            let Pull := fun {P : Mfd} (p q : P.M → M.M) => (fun x =>
              (η k (Prod.map p q x)).compContinuousLinearMap (mfderiv I I (Prod.map p q) x) :
                Form n P)
            let K₁ := {g ∈ S M₁ ∩ K M₁ | Agree (f₁ ⁻¹' σ) (η g) (Pull f₁ f₁ - Pull (r ∘ f₁) f₁)}
            let K₂ := {g ∈ S M₂ ∩ K M₂ | Agree (f₂ ⁻¹' σ) (η g) (Pull f₂ f₂ - Pull f₂ (r ∘ f₂))}
            (∀ᶠ x in 𝓝ˢ σ, ContMDiffAt J J ∞ r x ∧ r (r x) = x ∧ (r x = x ↔ x ∈ σ)) ∧
            (∀ g₁ k₁ g₂ k₂, IsFraming (E g₁ g₂) ∧ (Agree Set.univ (η g₁) (η k₁) →
              Agree Set.univ (η g₂) (η k₂) → E g₁ g₂ = E k₁ k₂)) ∧
            (∀ g ∈ K M₁, ∃ g₁ ∈ K₁, Equivalent g g₁) ∧
            (∀ g ∈ K M₂, ∃ g₂ ∈ K₂, Equivalent g g₂) ∧
            ∀ g₁ ∈ K₁, ∀ g₂ ∈ K₂, ∀ g ∈ K M, ∀ (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂)
              (c : ResidualBases g), ∀ Ψ₁ ∈ States c₁, ∀ Ψ₂ ∈ States c₂, ∀ Ψ ∈ States c,
                (∃ Φ : Functional M (𝓥 c).deg, IsGluedSeries G c₂ c₁ c Ψ₂ Ψ₁ Φ) ∧
                ∀ Φ : Functional M (𝓥 c).deg, IsGluedSeries G c₂ c₁ c Ψ₂ Ψ₁ Φ →
                  ∃ g' ∈ K M, ∃ c' : ResidualBases g',
                    (𝓥 c').IsChangeOfData (V M) (𝓥 c) (u M g' g) Φ ((E g₁ g₂ * F M g) • Ψ)
    (∀ (m : ℕ) (b : Basis ι ℝ 𝔤), (∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) →
      Claims m (fun M => BFLikeTheory.bf (m + 1) M.M b) False) ∧
    ∀ (B : LinearMap.BilinForm ℝ 𝔤) (e : Basis (ι ⊕ ι) ℝ 𝔤) (hB : B.lieInvariant 𝔤)
      (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0),
      (∀ (M : PolarisedManifold 2) (g : GaugeFixing M) (c : ResidualBases g) w x,
        (BFLikeTheory.splitChernSimons M.M B e hB he).loopCoefficient w x ![] •
          (ResidualSpace.ofBases c).shortLoopDifferential x = 0) →
      Claims 1 (fun M => BFLikeTheory.splitChernSimons M.M B e hB he) True := by
  intro Claims
  have key : ∀ (m : ℕ)
      (V : ∀ M : PolarisedManifold (m + 1), BFLikeTheory (m + 1) M.M (1 : ι → ℤ)) (CS : Prop),
      let V' := fun M : PolarisedManifold (m + 1) => (V M).toInteraction
      let S := fun M : PolarisedManifold (m + 1) =>
        {g : GaugeFixing M | CS → IsSymmetricUpToSmooth g.propagator}
      let Free := fun M : PolarisedManifold (m + 1) => {g : GaugeFixing M |
        ∀ c : ResidualBases g, HiddenFacesVanish (V' M) c.gaugeData}
      let K := fun M : PolarisedManifold (m + 1) =>
        {g : GaugeFixing M | ∃ g' ∈ S M, IsFreeChange (V' M) g g'}
      let A := fun M : PolarisedManifold (m + 1) =>
        {f : List (compositeSpace (m + 1) M.N ι Empty M.aPart Empty.elim).Point → StateRing |
          ∀ l, f l ≠ 0 → ∀ x ∈ l, ∃ a, x.1 = Sum.inr (true, a)}
      let Q := fun M : PolarisedManifold (m + 1) => {u : FunctionalMap M ι |
        (IsEmpty M.N → u = id) ∧ (CS ∨ ∀ f ∈ A M, u f ∈ A M ∧ u f [] = f [])}
      (∀ M, (V' M).IsUnimodular) → (∀ M, ∀ g ∈ Free M, HasSmoothShifts (V' M) g) →
      (∀ M, S M ⊆ Free M) →
      (∃ F : ∀ M : PolarisedManifold (m + 1), GaugeFixing M → StateRing,
        (∀ M g, (F M g).constantCoeff = 1 ∧ (CS ∨ F M g = 1)) ∧
        (∀ M g g', HaveEqualSingularities g g' → F M g = F M g') ∧
        (∀ M, ∀ g ∈ K M, ∀ g' ∈ K M, ∃ u ∈ Q M, ∀ c : ResidualBases g,
          AreEquivalentThrough c g' (V' M) u (F M g • sumOverGraphs (V' M) c g)
            (F M g' • sumOverGraphs (V' M) c g')) ∧
        ∀ A B M (G : BoundaryGluing A B M), ∀ k ∈ S M,
          ∀ R : GaugeFixing A → GaugeFixing B → Prop, (Nonempty G.S → ∃ K : SeamGeometry G,
            ∀ g₁ g₂, R g₁ g₂ → K.HasImageCharges g₁ g₂) →
          ∃ E : GaugeFixing A → GaugeFixing B → StateRing,
            (∀ g₁ g₂, (E g₁ g₂).constantCoeff = 1 ∧ (CS ∨ E g₁ g₂ = 1)) ∧
            (∀ g₁ k₁ g₂ k₂, HaveEqualSingularities g₁ k₁ → HaveEqualSingularities g₂ k₂ →
              E g₁ g₂ = E k₁ k₂) ∧
            ∀ g₁ ∈ S A, ∀ g₂ ∈ S B, R g₁ g₂ → ∀ (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂)
              (g : GaugeFixing M) (c : ResidualBases g) F₀ Ψ₀, IsCompositeSeamPairing G
                (feynmanState (V' A) c₁.gaugeData A.orientation A.boundaryOrientation)
                (feynmanState (V' B) c₂.gaugeData B.orientation B.boundaryOrientation) F₀ →
              IsResidualPushforward G c₁ c₂ c F₀ Ψ₀ →
                ∃ g' ∈ S M, HasWitness ι (V' M) {g'} (E g₁ g₂ * F M g') c Ψ₀) →
      Claims m V CS := by
    intro m V CS V' S₀ Free K₀ A₀ Q hU hshift hfree ⟨F, hF, hF', hstates, hglue⟩
    unfold Claims
    intro n Mfd J I Series Functional Form η Agree 𝓥 States NoHiddenFaces S K 𝔸 IsFraming
    have hshift' : ∀ M, ∀ g ∈ K₀ M, HasSmoothShifts (V' M) g := fun M g ⟨_, _, h⟩ =>
      h.hasSmoothShifts (hshift M)
    choose u hu hid hu' hthrough using fun M : Mfd => exists_conjugationFunction
      (V M).satisfiesCME_toInteraction (hU M) (hshift' M) (hF' M) (Q := Q M)
        ⟨fun _ => rfl, Or.inr fun f hf => ⟨hf, rfl⟩⟩ (hstates M)
    have hS : ∀ {M : Mfd} {g : GaugeFixing M}, g ∈ S M ↔ g ∈ S₀ M := fun {M g} =>
      forall_congr' fun _ => (StatementNotions.isSymmetricUpToSmooth_iff g.isPropagator.1).symm
    have hsing : ∀ {M : Mfd} {g g' : GaugeFixing M},
        Agree Set.univ (η g) (η g') → HaveEqualSingularities g g' := by
      rintro M g g' ⟨U, hU, γ, hγ, he⟩
      obtain rfl := Set.univ_subset_iff.1 (subset_of_mem_nhdsSet hU)
      exact HaveEqualSingularities.symm ⟨γ, hγ, fun z hz => he z ⟨trivial, trivial⟩ hz⟩
    have hface : ∀ {M : Mfd} {g : GaugeFixing M}, NoHiddenFaces g ↔ g ∈ Free M := fun {M g} =>
      forall_congr' fun c => (hiddenFacesVanish_iff_sum_bulkFace c (V M) (hU M)).symm
    have hK : ∀ {M : Mfd} {g : GaugeFixing M}, g ∈ K M ↔ g ∈ K₀ M := fun {M g} => by
      constructor
      · rintro ⟨g', hg', θ, hθ, ⟨U, hU, γ, hγ, he⟩, hf⟩
        obtain rfl := Set.univ_subset_iff.1 (subset_of_mem_nhdsSet hU)
        exact ⟨g', hS.1 hg', θ, hθ, ⟨γ, hγ, fun x hx => he x ⟨trivial, trivial⟩ hx⟩, fun f h =>
          (hf f h).imp fun U hU => ⟨hU.1, hface.1 hU.2⟩⟩
      · rintro ⟨g', hg', θ, hθ, ⟨γ, hγ, he⟩, hf⟩
        exact ⟨g', hS.2 hg', θ, hθ, ⟨Set.univ, Filter.univ_mem, γ, hγ, fun x _ hx => he x hx⟩,
          fun f h => (hf f h).imp fun U hU => ⟨hU.1, hface.2 hU.2⟩⟩
    have hSK : ∀ {M : Mfd} {g : GaugeFixing M}, g ∈ S M → g ∈ K M := fun {M g} hg =>
      hK.2 ⟨g, hS.1 hg, isFreeChange_refl (hfree M (hS.1 hg))⟩
    have hzero : ∀ {M : Mfd} {g : GaugeFixing M}, HasSmoothShifts (V' M) g →
        ∀ c : ResidualBases g, HiddenFacesVanish (V' M) c.gaugeData := fun {M g} h c =>
      (congrArg (fun η => HiddenFacesVanish (V' M) (c.gaugeData.withForms η _ _))
        (add_zero g.propagator)).mp (h c 0 _ _ Manifold.isSmoothForm_zero)
    have hcomm : ∀ {X : Type} (a b : StateRing) (Ψ : X → StateRing), a • b • Ψ = b • a • Ψ :=
      fun a b Ψ => smul_comm a b Ψ
    refine ⟨F, u, ?_⟩
    intro Equivalent
    have hequiv : ∀ {M : Mfd} {g g' : GaugeFixing M}, g ∈ K M → g' ∈ K M →
        Equivalent g g' := fun {M g g'} hg hg' c c' Ψ hΨ Ψ' hΨ' => by
      obtain ⟨z, e, ht, rfl⟩ := isState_ofBases_iff.1 hΨ
      obtain ⟨z', e', ht', rfl⟩ := isState_ofBases_iff.1 hΨ'
      obtain ⟨R, hR⟩ := exists_isPushforward_ofBases (V := V M) ht ht'
      have h := hthrough M g (hK.1 hg) g' (hK.1 hg') (transportedBases c' g)
      have hs := (isSymmetricFunctional_sumOverGraphs (V := V' M) (transportedBases c' g) g).smul
        (F M g)
      exact ⟨R, _, hR, (congrArg₂ ((𝓥 c).IsChangeOfData (V M) (𝓥 c') (u M g g')) (hcomm _ _ _)
        (hcomm _ _ _)).mp ((h.smul hs (constantCoefficient z' e')).isChangeOfData c c'
          (hs.smul (constantCoefficient z' e')))⟩
    refine ⟨fun M g g' k k' => ⟨hF M g, fun h => ⟨hF' M g k (hsing h), hid M g k (hsing h),
        fun h' => hu' M g g' k k' (hsing h) (hsing h')⟩, hu M g g'⟩, fun M g c hg => ?_,
      fun M => ⟨fun _ => or_iff_not_imp_left.2 fun h g => hface.2 (hfree M fun h' => (h h').elim),
        fun h g => (exists_gaugeFixing_isSymmetricUpToSmooth M).elim fun g' hg' =>
          hK.2 ⟨g', fun _ => hg', isFreeChange_of_forall (fun U => hface.1 (h U)) g g'⟩,
        fun g hg g' hg' => hequiv hg hg'⟩,
      fun M₁ M₂ M G => ?_⟩
    · have hc : HiddenFacesVanish (V' M) c.gaugeData := hzero (hshift M g (hface.1 hg)) c
      have hcme := (V M).satisfiesCME_toInteraction
      obtain ⟨-, -, -, hqme⟩ :=
        FieldTheoryResults.BVBFV.masterEquationPart m.succ_ne_zero c hcme (hU M) hc
      refine ⟨⟨_, ResidualSpace.isBFVOperator_boundaryOperator _ m.succ_ne_zero (hU M) hc⟩,
        exists_isState_ofBases (V M) c, fun Ψ hΨ => ?_⟩
      obtain ⟨z, e, ht, rfl⟩ := isState_ofBases_iff.1 hΨ
      have hs := (isSymmetricFunctional_sumOverGraphs (V := V' M) c g).smul
        (constantCoefficient z e)
      exact (ResidualSpace.coordinateMaster_eq_of_mem _ (V M) hs.1).trans
        ((masterOperator_withForms_eq (G := c.gaugeData) g.propagator 0 0 _ _).trans
          ((StateScaling.masterOperator_smul _ _).trans
            ((congrArg (constantCoefficient z e • ·) hqme).trans (smul_zero _))))
    · intro σ f₁ f₂
      obtain ⟨k, hk, r, hr, ⟨k₂, hk₂, hU₂⟩, ⟨k₁, hk₁, hU₁⟩, hI⟩ := exists_reflected_gaugeFixings G
      obtain ⟨E, hE, hE', hw⟩ := hglue M₂ M₁ M G k (fun _ => hk)
        (fun g₂ g₁ => ∀ hne : Nonempty G.S, (hI hne).choose.HasImageCharges g₂ g₁)
        fun hne => ⟨(hI hne).choose, fun _ _ h => h hne⟩
      refine ⟨k, hS.2 fun _ => hk, r, fun g₁ g₂ => E g₂ g₁, ?_⟩
      intro Pull K₁ K₂
      have hr' := hr.mono fun _ h => h.1
      have hid : ∀ᶠ x in 𝓝ˢ σ, ContMDiffAt J J ∞ (id : M.M → M.M) x :=
        Filter.Eventually.of_forall fun _ => contMDiffAt_id
      obtain ⟨O₂, hO₂, e₂⟩ :=
        exists_mem_nhdsSet_pullPair (b := r) G.contMDiff_fold_inl hid hr' k.propagator
      obtain ⟨O₁, hO₁, e₁⟩ :=
        exists_mem_nhdsSet_pullPair (a := r) G.contMDiff_fold_inr hr' hid k.propagator
      rw [← preimage_seam_fst] at hU₂
      rw [← preimage_seam_snd] at hU₁
      have hK₁ : k₁ ∈ K₁ := ⟨⟨hS.2 fun _ => hk₁, hSK (hS.2 fun _ => hk₁)⟩,
        exists_smooth_sub_congr hO₁ (fun x hx => (e₁ x hx).symm) hU₁⟩
      have hK₂ : k₂ ∈ K₂ := ⟨⟨hS.2 fun _ => hk₂, hSK (hS.2 fun _ => hk₂)⟩,
        exists_smooth_sub_congr hO₂ (fun x hx => (e₂ x hx).symm) hU₂⟩
      refine ⟨hr, fun g₁ k₁ g₂ k₂ => ⟨hE g₂ g₁, fun h₁ h₂ => hE' _ _ _ _ (hsing h₂) (hsing h₁)⟩,
        fun g hg => ⟨k₁, hK₁, hequiv hg hK₁.1.2⟩, fun g hg => ⟨k₂, hK₂, hequiv hg hK₂.1.2⟩,
        fun g₁ h₁ g₂ h₂ g hg c₁ c₂ c Ψ₁ hΨ₁ Ψ₂ hΨ₂ Ψ hΨ => ?_⟩
      obtain ⟨z₁, d₁, ht₁, rfl⟩ := isState_ofBases_iff.1 hΨ₁
      obtain ⟨z₂, d₂, ht₂, rfl⟩ := isState_ofBases_iff.1 hΨ₂
      obtain ⟨z, d, ht, rfl⟩ := isState_ofBases_iff.1 hΨ
      have hz₁ := ne_zero_of_isTorsionFactor_single ht₁
      have hz₂ := ne_zero_of_isTorsionFactor_single ht₂
      refine ⟨exists_isGluedSeries m.succ_ne_zero hz₂ hz₁, fun Φ hΦ => ?_⟩
      obtain ⟨Θ, F₁, Ψ', e, w, hΘ, hF₁, hint, rfl⟩ :=
        exists_isFibreIntegral_of_isGluedSeries hz₂ hz₁ hΦ
      obtain ⟨F₀, Ψ₀, hpair, hpush, hΨ₀⟩ := exists_pushforward_of_fibreIntegral G m.succ_ne_zero
        ht₂ ht₁ ht (isResidualPairing_residualPairing M₂) (isResidualPairing_residualPairing M₁)
          (isResidualPairing_residualPairing M) hΘ hF₁ hint
      obtain ⟨g', hg', hwit⟩ := hw g₂ (hS.1 h₂.1.1) g₁ (hS.1 h₁.1.1) (fun hne =>
        (hI hne).choose_spec g₂ g₁
          (preimage_seam_fst G ▸ exists_smooth_sub_congr hO₂ e₂ h₂.2)
          (preimage_seam_snd G ▸ exists_smooth_sub_congr hO₁ e₁ h₁.2)) c₂ c₁ g c F₀ Ψ₀ hpair hpush
      obtain ⟨hs, h⟩ := areEquivalentThrough_of_witness (V M).satisfiesCME_toInteraction (hU M)
        (hshift M g' (hfree M hg')) hwit
        (hthrough M g' (hK.1 (hSK (hS.2 hg'))) g (hK.1 hg) (transportedBases c g'))
      exact ⟨g', hSK (hS.2 hg'), transportedBases c g',
        (congrArg₂ ((𝓥 (transportedBases c g')).IsChangeOfData (V M) (𝓥 c) (u M g' g)) hΨ₀.symm
          (hcomm _ _ _)).mp ((h.smul hs (constantCoefficient z d)).isChangeOfData _ c
            (hs.smul (constantCoefficient z d)))⟩
  refine ⟨fun m b htr => ?_, fun B e hB he hshort => ?_⟩
  · refine key m _ False (fun M => isUnimodular_bf b htr) (fun M g _ => hasSmoothShifts_bf g b)
      (fun M g _ c => hiddenFacesVanish_bf_gaugeData c b) ⟨fun _ _ => 1,
        fun _ _ => ⟨map_one _, Or.inr rfl⟩, fun _ _ _ _ => rfl, fun M g _ g' _ => ?_,
        fun A B M G k _ R hR => ⟨fun _ _ => 1, fun _ _ => ⟨map_one _, Or.inr rfl⟩,
          fun _ _ _ _ _ _ => rfl, fun g₁ _ g₂ _ h c₁ c₂ g c F₀ Ψ₀ hpair hpush => ?_⟩⟩
    · obtain ⟨u, hu, hA, h⟩ := exists_areEquivalentThrough_bf g g' b htr
      refine ⟨u, ⟨hu, Or.inr hA⟩, fun c => ?_⟩
      rw [one_smul, one_smul]
      exact h c
    · obtain ⟨g', hg'⟩ := exists_hasWitness_bf (fun hne => (hR hne).imp fun K hK => hK g₁ g₂ h) b
        htr hpair hpush
      exact ⟨g', fun h => h.elim, (mul_one (1 : StateRing)).symm ▸ hg'⟩
  · have he' : ∀ i j, B (e i) (e j) = Matrix.fromBlocks (0 : Matrix ι ι ℝ) 1 1 0 i j :=
      fun i j => by rw [← he, LinearMap.BilinForm.toMatrix_apply]
    have hsymm : ∀ x y, B x y = B y x := LinearMap.BilinForm.isSymm_def.1
      ((LinearMap.BilinForm.isSymm_iff_basis e).2 fun i j => by
        rw [he', he']
        rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, eq_comm])
    have hB' : ∀ x y z, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆ := fun x y z =>
      ⟨hsymm x y, by rw [← lie_skew, map_neg, LinearMap.neg_apply, hB, neg_neg]⟩
    have hcme := fun M : PolarisedManifold 2 =>
      (BFLikeTheory.splitChernSimons M.M B e hB he).satisfiesCME_toInteraction
    have hU := fun M : PolarisedManifold 2 =>
      FurtherNotions.BVBFV.isUnimodular_splitChernSimons_of_shortLoopsContributeZero (M := M.M) B e
        fun P g c => (ResidualSpace.shortLoopsContributeZero_iff _ _).2 (hshort P g c)
    choose F hF hF' _ hF'' using fun M => exists_framingFunction (m := 1) (hcme M) (hU M)
    refine key 1 _ True hU
      (fun M g => hasSmoothShifts_splitChernSimons B e hB' (hcme M) (hU M))
      (fun M g hg c => hiddenFacesVanish_of_beyondTwo c (hcme M)
        (hiddenFacesVanishBeyondTwo_of_isSymmetricUpToSmooth B e (hg trivial) c)
        fun h => (h.elim two_ne_zero fun h => h.2 (hU M)).elim)
      ⟨F, fun M g => ⟨hF M g, Or.inl trivial⟩, hF', fun M g ⟨k, hk, h⟩ g' ⟨k', hk', h'⟩ =>
        (hF'' M g g' (hasSmoothShifts_of_isFreeChange B e hB' (hcme M) (hU M) h)
          (hasSmoothShifts_of_isFreeChange B e hB' (hcme M) (hU M) h')
          (haveEquivalentStates_splitChernSimons B e hB' (hcme M) (hU M) (hk trivial) (hk' trivial)
            h h')).imp fun u hu => ⟨⟨hu.1, Or.inl trivial⟩, hu.2⟩, fun M₁ M₂ M G k hk R hR => ?_⟩
    obtain ⟨E, hE, hE', h⟩ := exists_hasWitness_splitChernSimons hR B e (hcme M) (hU M) (hF M)
      (hF' M) (hk trivial)
    refine ⟨E, fun g₁ g₂ => ⟨hE g₁ g₂, Or.inl trivial⟩, hE',
      fun g₁ h₁ g₂ h₂ hg c₁ c₂ g c F₀ Ψ₀ hpair hpush => ?_⟩
    obtain ⟨g', hg', hw⟩ := h hg (h₁ trivial) (h₂ trivial) hpair hpush
    exact ⟨g', fun _ => hg', hw⟩

end BVBFV
