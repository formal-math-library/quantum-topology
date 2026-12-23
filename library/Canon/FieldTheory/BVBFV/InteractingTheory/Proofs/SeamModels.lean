/-
The witness of gluing on the space of families restricting to the pieces.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.JoinedWitness
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamPairingUnique
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedConverges
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedState
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.ShearedSpace
import Canon.Lemmas.StatementNotions.BVBFV.TransportedBases

/-!
# The space of the seam

Families on the glued manifold that restrict to representatives of the classes of the pieces give,
sheared, a space of residual fields with the coordinates of both pieces.  On it the witness of
gluing is the sum over graphs of a gauge fixing, symmetric up to smooth forms where the propagator
of the families is.

## Main results

* `QuantisationTheory.BVBFV.exists_fixing_of_restrictingFamilies`
* `QuantisationTheory.BVBFV.isSymmetricUpToSmooth_shearedSpace`
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {χ : ∀ R, Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (joinedDegree c₁ c₂ R)}
  {ψ : ∀ R, Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart
    (n + 1 - joinedDegree c₁ c₂ R)}
  {η : P.PairForm n} (h : IsPropagatedComplex χ ψ (chiDifferential G c₁ c₂) η)

/-- The sheared space is symmetric up to smooth where the propagator of the families is. -/
theorem isSymmetricUpToSmooth_shearedSpace (hη : IsSymmetricUpToSmooth η) :
    IsSymmetricUpToSmooth h.shearedSpace.propagator := by
  have hs := isSymmetricUpToSmooth_add hη
    (h.exists_propagatorShift.choose_spec.1.const_smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at hs

variable {ι : Type} [Fintype ι] [Nonempty ι]
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm n} {gf : GaugeFixing P} {c : ResidualBases gf} {V : Interaction n P.M ι}
  {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}

/-- **The witness of gluing on the space of restricting families**: a constant times the sum over
graphs of a gauge fixing of the glued manifold, up to an exact term, once the master equation of
the joined state and the comparison of the combined forms with the reduced space hold there.  The
families may restrict to the representatives `k₁` and `k₂` of other gauge fixings. -/
theorem exists_fixing_of_restrictingFamilies (hn : n ≠ 0) (hV : V.IsUnimodular)
    (Vg : GluedInteraction G V V₁ V₂) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    {k₁ : GaugeFixing P₁} {k₂ : GaugeFixing P₂}
    (hF : IsRestrictingFamilies G (transportedBases c₁ k₁) (transportedBases c₂ k₂) χ ψ)
    (hmaster : feynmanMaster V h.shearedSpace (comap
      (pairCoordinates G c₁ c₂ h.shearedSpace (Equiv.refl _) fun _ => rfl)
      (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
        P.boundaryOrientation)) = 0)
    {S : Set (GaugeFixing P)} {z : StateRing}
    (hS : ∀ (M : Bool → c.gaugeData.Res → h.shearedSpace.Res → ℝ)
      (K : h.shearedSpace.Res → h.shearedSpace.Res → ℝ)
      (hM : IsResidualReduction h.shearedSpace (ResidualSpace.ofBases c) M)
      (hK : IsReducedKernel h.shearedSpace (ResidualSpace.ofBases c) M K),
      GluedState.reducedFixing hM hK ∈ S)
    (hreduced : ∀ (M : Bool → c.gaugeData.Res → h.shearedSpace.Res → ℝ)
      (K : h.shearedSpace.Res → h.shearedSpace.Res → ℝ)
      (hM : IsResidualReduction h.shearedSpace (ResidualSpace.ofBases c) M)
      (hK : IsReducedKernel h.shearedSpace (ResidualSpace.ofBases c) M K) (μ : P.PairForm n)
      (θ : (t : c.gaugeData.Res) → (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (c.gaugeData.deg t)]→L[ℝ] ℝ)
      (θ' : (t : c.gaugeData.Res) → (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - c.gaugeData.deg t)]→L[ℝ] ℝ),
      (∀ t x (v : Fin (c.gaugeData.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
        θ t x v = ∑ r, if e : h.shearedSpace.deg r = c.gaugeData.deg t then
          M true t r * chi r x (v ∘ Fin.cast e) else 0) →
      (∀ t x (v : Fin (n + 1 - c.gaugeData.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
        θ' t x v = ∑ r, if e : h.shearedSpace.deg r = c.gaugeData.deg t then
          M false t r * chiDual r x (v ∘ Fin.cast (congrArg (n + 1 - ·) e)) else 0) →
      (∀ (p : P.M × P.M)
          (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
        μ p u = ∑ s : NeighbourPair h.shearedSpace, K s.1.1 s.1.2 *
          (-1) ^ (h.shearedSpace.deg s.1.1 + 1) *
          _root_.BVBFV.crossValue (chi s.1.1 p.1) (chiDual s.1.2 p.2) u) →
      ∃ ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing,
        IsWordSymmetric c.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        ∀ l, masterOperator V { c.gaugeData with eta := h.shearedSpace.propagator }
            P.boundaryOrientation ξ l =
          feynmanState V ((ResidualSpace.ofBases c).gaugeData.withForms (eta + μ) θ θ')
              P.orientation P.boundaryOrientation l -
            z * feynmanState V (reducedSpace hM hK).gaugeData P.orientation
              P.boundaryOrientation l)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hpair : IsCompositeSeamPairing G
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) F)
    (hΨ : IsResidualPushforward G c₁ c₂ c F Ψ₀) :
    ∃ g' ∈ S, ∃ ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing,
      IsWordSymmetric c.gaugeData ξ ∧ HasDegree (-1) ξ ∧
      masterOperator V { c.gaugeData with eta := g'.propagator } P.boundaryOrientation ξ =
        HSub.hSub (α := List (c.gaugeData.variables ι).Point → StateRing)
          (β := List (c.gaugeData.variables ι).Point → StateRing) Ψ₀
          (z • feynmanState V (transportedBases c g').gaugeData P.orientation
            P.boundaryOrientation) := by
  obtain rfl := hpair.eq (isCompositeSeamPairing_joined G c₁ c₂ (Nat.one_le_iff_ne_zero.2 hn) Vg hJ)
  have hD : chiDifferential G c₁ c₂ =
      chiDifferential G (transportedBases c₁ k₁) (transportedBases c₂ k₂) :=
    (chiDifferential_transportedBases (G := G) (c₁ := c₁) (c₂ := c₂) k₁ k₂).symm
  have hΨ' := isResidualPushforward_transportedBases k₁ k₂ hΨ
  rw [← seamQuadratic_transportedBases k₁ k₂] at hΨ'
  exact exists_fixing_of_joinedForms (c₁ := transportedBases c₁ k₁) (c₂ := transportedBases c₂ k₂)
    (U := h.shearedSpace) (σ := Equiv.refl _) (hσ := fun _ => rfl) hn hV
    (feynmanStateConverges_joinedData G c₁ c₂ (Nat.one_le_iff_ne_zero.2 hn) Vg hJ)
    (fun r s => congrFun (congrFun hD r) s)
    (fun k x v => congrArg (fun a => a v) (congrFun
      ((hF.pullback_shearedFamily (.inl k)).trans (hF.chi_fst k)) x))
    (fun k => (hF.pullback_shearedFamily (.inr k)).trans (hF.chi_opposite k))
    (fun k x v => congrArg (fun a => a v) (congrFun
      (((congrArg (fun w => Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) w)
        (congrArg Subtype.val (hF.shearedFamily_inr k)))).trans (hF.chi_snd k)) x))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hmaster hS hreduced hΨ'

end QuantisationTheory.BVBFV

end
