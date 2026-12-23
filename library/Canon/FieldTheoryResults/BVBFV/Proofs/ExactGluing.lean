/-
Gluing of the normalised states of BF and split Chern–Simons theory.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ImageCharges
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Proofs.BoundedOrder
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Proofs.NoComponentsWitness
import Canon.FieldTheoryResults.BVBFV.Proofs.GraphGluedStates
import Canon.FieldTheoryResults.BVBFV.Proofs.SingularChange

/-!
# Gluing in BF and split Chern–Simons theory

For pieces with image charges at the seam a glued state that comes from sums over graphs is
equivalent to the state of the whole.  The constant is the framing factor of the whole times a
series that starts with one and depends on the singularities of the propagators of the pieces.

## Main results

* `StatementNotions.BVBFV.areEquivalentUpTo_of_exactWitness`: equivalences from witnesses.
* `StatementNotions.BVBFV.exists_seamConstant`: gluing of sums over graphs.
* `StatementNotions.BVBFV.exists_gluingFactor_model`: gluing of states.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.GluedState

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Witness

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]
  {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}

/-- **The sum over graphs of a gauge fixing**, in the bases of another one and times their torsion
factor, is a pushforward of its state. -/
theorem exists_isPushforwardState_transported {V : Interaction n P.M ι}
    (h3 : ∀ t, 3 ≤ V.arity t) {g : GaugeFixing P} (g' : GaugeFixing P) {c : ResidualBases g}
    {κ : LaurentSeries ℂ} (hκ : (ResidualSpace.ofBases c).IsTorsionFactor ι κ) :
    ∃ (M : Bool → c.gaugeData.Res → (ResidualSpace.ofBases (transportedBases c g')).Res → ℝ)
      (f : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ),
      IsValueAtOne (feynmanState V (transportedBases c g').gaugeData P.orientation
        P.boundaryOrientation) f ∧
      IsPushforwardState V (ResidualSpace.ofBases (transportedBases c g'))
        (ResidualSpace.ofBases c) M (κ • f) := by
  set U : ResidualSpace P := ResidualSpace.ofBases (transportedBases c g')
  obtain ⟨M, hM⟩ := exists_isResidualReduction_ofBases U c
  obtain ⟨φ, hφ⟩ := exists_isPushforwardState (fun _ b => exists_isRelativeTorsion_of_bases b) V h3
    hM
  obtain ⟨κ₁, κ₀, Ψ, f, -, hκ₁, hΨ, hf, rfl⟩ := id hφ
  obtain rfl : κ = κ₁ * κ₀ :=
    isTorsionFactor_unique hκ (isTorsionFactor_mul_fibreConstant hM hκ₁ hΨ)
  refine ⟨M, f, ?_, hφ⟩
  have hst : U.state V = feynmanState V (transportedBases c g').gaugeData P.orientation
      P.boundaryOrientation := MasterEquationFree.state_eq_feynmanState V _ fun _ _ => rfl
  rwa [isFibreIntegral_ofBases hM (F := U.state V) (state_mem_formalFunctionals V U) hΨ, hst,
    comap_transition_feynmanState_transported c (transportedBases c g') V] at hf

/-- **The value at one of a witness is equivalent to a state**, up to the product of the constants
of the witness and of the change of gauge fixing. -/
theorem areEquivalentUpTo_of_exactWitness (h : IsBFOrSplitChernSimons V S C)
    {g g' : GaugeFixing P} {c : ResidualBases g}
    (hg' : ResidualSpace.ofBases (transportedBases c g') ∈ S P)
    {Ψ₀ ξ : List (c.gaugeData.variables ι).Point → StateRing} {z : StateRing}
    {w t : LaurentSeries ℂ} (hz : HasOrderBound 0 z) (hzw : Union.SumsTo z w)
    (hw : w ∈ framingConstants) (hξ : ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    (hξs : IsWordSymmetric c.gaugeData ξ) (hξd : HasDegree (-1) ξ)
    (he : masterOperator (V P) { c.gaugeData with eta := g'.propagator } P.boundaryOrientation ξ =
      HSub.hSub (α := List (c.gaugeData.variables ι).Point → StateRing)
        (β := List (c.gaugeData.variables ι).Point → StateRing) Ψ₀
        (z • feynmanState (V P) (transportedBases c g').gaugeData P.orientation
          P.boundaryOrientation))
    {a : ℤ} (hΨw : HasWeightBound variableWeight a Ψ₀)
    {f₀ : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ} (hf₀ : IsValueAtOne Ψ₀ f₀)
    (hreg : ∀ (r : List ((Bool × ι × c.gaugeData.Res) × ℝ)) (k : ℕ) (cs : Fin k → WordKind ι)
      (e : ℤ), IsLogSum P.boundaryOrientation cs (orderCoefficient f₀ r cs e))
    {κ : LaurentSeries ℂ} (hκ : (ResidualSpace.ofBases c).IsTorsionFactor ι κ)
    (hchange : ∀ M φ, IsPushforwardState (V P) (ResidualSpace.ofBases (transportedBases c g'))
      (ResidualSpace.ofBases c) M φ → ∃ ψ, IsNormalisedState (V P) (ResidualSpace.ofBases c) ψ ∧
        AreEquivalentUpTo (V P) g'.propagator (ResidualSpace.ofBases c) {t} φ ψ) :
    ∃ ψ, IsNormalisedState (V P) (ResidualSpace.ofBases c) ψ ∧
      AreEquivalentUpTo (V P) g'.propagator (ResidualSpace.ofBases c) {w * t} (κ • f₀) ψ := by
  have hn := ne_zero_of_isBFOrSplitChernSimons h
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  have hwords := fun G => hasBoundedWords_of_isBFOrSplitChernSimons h P G
  let L := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ
  set oN := P.boundaryOrientation
  set G : GaugeData n P.M P.N := { c.gaugeData with eta := g'.propagator }
  obtain ⟨M, f, hf, hpf⟩ := exists_isPushforwardState_transported h3 g' hκ
  obtain ⟨ψ, hψ, h₂⟩ := hchange M _ hpf
  obtain ⟨_, -, hchange'⟩ := id h₂
  have hφb := hchange'.mem.1
  have hφc := hchange'.closed.1
  have hκ0 : κ ≠ 0 := by
    obtain ⟨k, b, t, hk, ht, rfl⟩ := (isTorsionFactor_ofBases_iff (c := c) ι).1 hκ
    exact HahnSeries.single_ne_zero (ne_zero_of_isTorsionFactor_single ⟨k, b, t, hk, ht, rfl⟩)
  have hfb' : f ∈ boundedOrderStates ι c.gaugeData.Res P.aPart c.gaugeData.deg oN :=
    inv_smul_smul₀ hκ0 (show L from f) ▸ Submodule.smul_mem _ κ⁻¹ hφb
  have hfb := mem_boundedOrderStates_of_witness h hg' hz hzw hξ hξs hξd he hΨw hf₀ hf hfb' hreg
  obtain ⟨x, hx, hxd, himage, hyc⟩ :=
    exists_primitive_valueAtOne h hg' hz hzw hξ hξs hξd he hΨw hf₀ hf hfb hfb'
  let y : L := HSub.hSub (α := L) (β := L) (w • f) f₀
  have hy : y ∈ boundedOrderStates ι c.gaugeData.Res P.aPart c.gaugeData.deg oN :=
    Submodule.sub_mem _ (Submodule.smul_mem _ w hfb') hfb
  have hsmul := fun {f f' : L} hx => isFormalImage_masterOperator_series_smul (f := f) (f' := f')
    (ResidualSpace.ofBases c) g'.propagator hn h3 (hwords _) hx
  have hclosed : IsFormalImage (masterOperator (V P) G oN) (κ • f₀) 0 := by
    have h0 : HAdd.hAdd (α := L) (β := L) (w • (0 : L)) (-κ • (0 : L)) = 0 := by
      rw [smul_zero, smul_zero, add_zero]
    have h1 : κ • f₀ = HAdd.hAdd (α := L) (β := L) (w • (κ • f)) (-κ • y) := funext fun l => by
      show κ * f₀ l = w * (κ * f l) + -κ * (w * f l - f₀ l)
      ring
    have := isFormalImage_add (hasCombinations_masterOperator (G := G) oN hn P.isClopen_aPart)
      (hsmul hφb hφc w) (hsmul hy hyc (-κ))
    exact Eq.subst (motive := fun v => IsFormalImage (masterOperator (V P) G oN) (κ • f₀) v) h0
      (Eq.subst (motive := fun v => IsFormalImage (masterOperator (V P) G oN) v
        (HAdd.hAdd (α := L) (β := L) (w • (0 : L)) (-κ • (0 : L)))) h1.symm this)
  have hdiff : κ • y = HSub.hSub (α := L) (β := L) (w • κ • f) (κ • f₀) := funext fun l => by
    show κ * (w * f l - f₀ l) = w * (κ * f l) - κ * f₀ l
    ring
  have hwc : IsFormalImage (masterOperator (V P) G oN) (w • κ • f) 0 := by
    have := hsmul hφb hφc w
    rwa [smul_zero] at this
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, IsBoundaryEndomorphism (V P) (ResidualSpace.ofBases c) g'.propagator Ω := by
    obtain ⟨⟨Ω, -, -, -, hΩ, -⟩, -⟩ := hchange'
    exact ⟨Ω, hΩ⟩
  exact ⟨ψ, hψ, (isStateChange_of_exact hn h3 hΩ (Submodule.smul_mem _ κ hfb) hclosed
    (Submodule.smul_mem _ w hφb) hwc (Submodule.smul_mem _ κ hx)
    (fun l hl => (congrArg (κ * ·) (hxd l hl)).trans (mul_zero _))
    (Eq.subst (motive := fun v => IsFormalImage (masterOperator (V P) G oN) (κ • x) v) hdiff
      (hsmul hx himage κ))).trans_areEquivalentUpTo hn h3 (hwords _)
    (h₂.series_smul hn h3 (hwords _) hw fun _ ht => congrArg (w * ·) ht)⟩

end Witness

section Gluing

variable {m : ℕ} {A B P : PolarisedManifold (m + 1)} {G : BoundaryGluing A B P} {ι : Type}
  [hι : Fintype ι] {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}

omit hι in
/-- Whether a space is admissible depends on its propagator up to smooth forms. -/
theorem mem_of_propagator_eq_add (h : IsBFOrSplitChernSimons V S C) {W W' : ResidualSpace A}
    (hW : W ∈ S A) (hγ : ∃ γ : A.PairForm (m + 1),
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
        W'.propagator = W.propagator + γ) : W' ∈ S A := by
  obtain ⟨γ, hγ, he⟩ := hγ
  cases h with
  | bf hn b htr => exact Set.mem_univ _
  | splitChernSimons B e hB he' htr =>
    show IsSymmetricUpToSmooth W'.propagator
    rw [he]
    exact isSymmetricUpToSmooth_add hW hγ

variable {R : GaugeFixing A → GaugeFixing B → Prop}

/-- **The witness of gluing in the two models**, for gauge fixings that have image charges for one
geometry of a seam with points: the pairing of the sums over graphs pushes forward to the sum over
graphs of a gauge fixing of the whole, up to an exact term and a series that starts with one and is
the same for all of them.  In split Chern–Simons theory the gauge fixing of the whole has the joined
singularity. -/
theorem exists_exactWitness (h : IsBFOrSplitChernSimons V S C) (hI : Nonempty G.S →
      ∃ K : SeamGeometry G, ∀ g₁ g₂, R g₁ g₂ → K.HasImageCharges g₁ g₂) :
    ∃ (z : StateRing) (w : LaurentSeries ℂ) (θ : P.PairForm (m + 1)), HasOrderBound 0 z ∧
      Union.SumsTo z w ∧ w ∈ changeConstants ι C ∩ framingConstants ∧
      ∀ {g₁ : GaugeFixing A} {g₂ : GaugeFixing B}, R g₁ g₂ → ∀ {d₁ : ResidualBases g₁}
        {d₂ : ResidualBases g₂}, ResidualSpace.ofBases d₁ ∈ S A → ResidualSpace.ofBases d₂ ∈ S B →
        ∀ {g : GaugeFixing P} {c : ResidualBases g}
          {F : List (gluedVariables d₁ d₂ G ι).Point → StateRing}
          {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}, IsCompositeSeamPairing G
            (feynmanState (V A) d₁.gaugeData A.orientation A.boundaryOrientation)
            (feynmanState (V B) d₂.gaugeData B.orientation B.boundaryOrientation) F →
          IsResidualPushforward G d₁ d₂ c F Ψ₀ →
            HasWitness ι (V P) {g' | ResidualSpace.ofBases (transportedBases c g') ∈ S P ∧
              (C = signConstants ∨ IsEmpty ι ∨
                HasJoinedSingularity G θ g₁.propagator g₂.propagator g'.propagator)} z c Ψ₀ := by
  obtain ⟨h1, hzw, -, hw⟩ := exists_sumsTo_one
  have hone := one_mem_changeConstants (ι := ι) h
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons h P
  have hV := isUnimodular_of_isBFOrSplitChernSimons h P
  rcases isEmpty_or_nonempty ι with hι' | hι'
  · have hempty : ∀ P, IsEmpty (V P).Monomial := by
      cases h with
      | bf hn b htr => exact fun P => isEmpty_monomial_bf b
      | splitChernSimons B₀ e hB₀ he htr =>
        exact fun P => isEmpty_monomial_splitChernSimons B₀ e
    obtain ⟨g', hg'⟩ : ∃ g' : GaugeFixing P, ∀ b : ResidualBases g',
        ResidualSpace.ofBases b ∈ S P :=
      (exists_gaugeFixing_isSymmetricUpToSmooth P).imp fun g' hg' b => by
        cases h
        exacts [Set.mem_univ _, hg']
    refine ⟨1, 1, 0, h1, hzw, ⟨hone, hw⟩,
      fun {g₁ g₂} _ {d₁ d₂} _ _ {g c F Ψ₀} hpair hpush => ?_⟩
    have := isEmpty_point (n := m + 1) (ι := ι) (N := P.N) (ρ := c.gaugeData.Res) (s := P.aPart)
      (deg := c.gaugeData.deg)
    refine ⟨g', ⟨hg' _, Or.inr (Or.inl hι')⟩, 0, zero_mem _,
      fun _ _ _ _ _ _ _ _ _ => by simp, fun _ _ => rfl, ?_⟩
    rw [masterOperator_eq_zero_of_isEmpty]
    funext l
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x => this.elim x
    show (0 : StateRing) = Ψ₀ [] - 1 * feynmanState _ (transportedBases c g').gaugeData
      P.orientation P.boundaryOrientation []
    rw [apply_nil_of_isResidualPushforward hpush, apply_nil_of_isCompositeSeamPairing hpair,
      feynmanState_nil_of_isEmpty, feynmanState_nil_of_isEmpty, feynmanState_nil_of_isEmpty]
    simp
  cases h with
  | @bf _ _ i₁ hn 𝔤 _ _ b htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    refine ⟨1, 1, 0, h1, hzw, ⟨hone, hw⟩,
      fun {g₁ g₂} hR {d₁ d₂} _ _ {g c F Ψ₀} hpair hpush => ?_⟩
    obtain ⟨g', -, z, ξ, -, hz, hξ, hrest⟩ := exists_witness_bf_of_imageCharges
      (fun hne => (hI hne).imp fun K hK => hK _ _ hR) b htr hpair hpush
    obtain rfl : z = 1 := by simpa using hz 1 rfl
    exact ⟨g', ⟨Set.mem_univ _, Or.inl rfl⟩, ξ, hξ, hrest⟩
  | @splitChernSimons _ i₁ i₂ 𝔤 _ _ B₀ e hB₀ he htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    obtain rfl : i₂ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    obtain ⟨z, θ, hz, hbz, hw⟩ := exists_witness_splitChernSimons_of_imageCharges hI B₀ e hcme hV
    obtain ⟨w, hwf, hw₁, hzw⟩ := exists_framing_value hbz hz
    exact ⟨z, w, θ, hbz, hzw, ⟨⟨hwf, hw₁, fun h => (h.false hι'.some).elim⟩, hwf⟩,
      fun {g₁ g₂} hR {d₁ d₂} h₁ h₂ {g c F Ψ₀} hpair hpush =>
        (hw hR h₁ h₂ hpair hpush).imp fun g' hg' => ⟨⟨hg'.1.1, Or.inr (Or.inr hg'.1.2)⟩, hg'.2⟩⟩

/-- **Gluing of sums over graphs**: for pieces with image charges at the seam every glued state of
sums over graphs is equivalent to the state of any cohomological fields of the whole to which
admissible data can be changed, through a gauge fixing with the joined singularity and with the
constant of its change times one of the seam. -/
theorem exists_seamConstant [hd : DecidableEq ι] (h : IsBFOrSplitChernSimons V S C)
    (hI : Nonempty G.S → ∃ K : SeamGeometry G, ∀ g₁ g₂, R g₁ g₂ → K.HasImageCharges g₁ g₂)
    {F : ResidualSpace P → LaurentSeries ℂ} :
    ∃ w ∈ changeConstants ι C ∩ framingConstants, ∃ θ : P.PairForm (m + 1),
      ∀ W₁ ∈ S A, ∀ W₂ ∈ S B, (∀ (g₁ : GaugeFixing A) (g₂ : GaugeFixing B),
        (∃ γ, Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
          g₁.propagator = W₁.propagator + γ) →
        (∃ γ, Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
          g₂.propagator = W₂.propagator + γ) → R g₁ g₂) →
      ∀ {g : GaugeFixing P} {c : ResidualBases g}, (∀ W ∈ S P, ∀ M φ,
        IsPushforwardState (V P) W (ResidualSpace.ofBases c) M φ →
          ∃ ψ, IsNormalisedState (V P) (ResidualSpace.ofBases c) ψ ∧
            AreEquivalentUpTo (V P) W.propagator (ResidualSpace.ofBases c)
              {F (ResidualSpace.ofBases c) / F W} φ ψ) →
        ∀ {κ : LaurentSeries ℂ} {φ : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ},
          (ResidualSpace.ofBases c).IsTorsionFactor ι κ →
          IsGraphGluedState G V W₁ W₂ c κ φ →
          ∃ g' : GaugeFixing P, ResidualSpace.ofBases (transportedBases c g') ∈ S P ∧
            (C = signConstants ∨ IsEmpty ι ∨
              HasJoinedSingularity G θ W₁.propagator W₂.propagator g'.propagator) ∧
            ∃ ψ, IsNormalisedState (V P) (ResidualSpace.ofBases c) ψ ∧
              AreEquivalentUpTo (V P) g'.propagator (ResidualSpace.ofBases c)
                {w * (F (ResidualSpace.ofBases c) /
                  F (ResidualSpace.ofBases (transportedBases c g')))} φ ψ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨z, w, θ, hz, hzw, hw, hwit⟩ := exists_exactWitness h hI
  refine ⟨w, hw, θ, fun W₁ h₁ W₂ h₂ hR {g c} hc {κ φ} hκ hφ => ?_⟩
  obtain ⟨g₁, g₂, d₁, d₂, F', Ψ₀, f, hg₁, hg₂, hF', hpush, ⟨M, κ₀, hint⟩, hf, rfl⟩ := hφ
  obtain ⟨g', ⟨hg', hs⟩, ξ, hξ, hξs, hξd, he⟩ := hwit (hR g₁ g₂ hg₁ hg₂) (d₁ := d₁) (d₂ := d₂)
    (mem_of_propagator_eq_add (W' := ResidualSpace.ofBases d₁) h h₁ hg₁)
    (mem_of_propagator_eq_add (W' := ResidualSpace.ofBases d₂) h h₂ hg₂) hF' hpush
  obtain ⟨Vg⟩ : Nonempty (GluedInteraction G (V P) (V A) (V B)) := by
    cases h
    exacts [nonempty_gluedInteraction_bf G _, nonempty_gluedInteraction_splitChernSimons G _ _]
  have hw₁ := hasWeightBound_of_isFibreIntegral
    (hasWeightBound_of_isCompositeSeamPairing G (seamContractible_feynmanState G _ _ _ _)
      (hasWeightBound_feynmanState A.orientation A.boundaryOrientation
        (three_le_arity_of_isBFOrSplitChernSimons h A))
      (hasWeightBound_feynmanState B.orientation B.boundaryOrientation
        (three_le_arity_of_isBFOrSplitChernSimons h B)) hF') hint
  refine ⟨g', hg', hs.imp_right (Or.imp_right fun hs => ?_),
    areEquivalentUpTo_of_exactWitness h hg' hz hzw hw.2 hξ hξs hξd he hw₁ hf (fun r k cs e =>
      GluedRegular.isLogSum_orderCoefficient_of_isResidualPushforward
        (Nat.le_add_left 1 m) (three_le_arity_of_isBFOrSplitChernSimons h P) Vg hF' hpush hf r
        (k := k) cs e) hκ fun M φ hφ => hc _ hg' M φ hφ⟩
  obtain ⟨γ₁, hγ₁, e₁⟩ := hg₁
  obtain ⟨γ₂, hγ₂, e₂⟩ := hg₂
  exact hs.congr (agreeNear_of_isSmoothForm hγ₁ fun q _ => congrFun e₁ q)
    (agreeNear_of_isSmoothForm hγ₂ fun q _ => congrFun e₂ q)

/-- **Gluing in the two models**: for pieces with image charges at the seam every glued state of
sums over graphs is equivalent to the state of the whole, if admissible data can be changed to the
data there.  The constant is the framing factor of the whole times one that depends on the
singularities of the pieces. -/
theorem exists_gluingFactor_model [hd : DecidableEq ι] (h : IsBFOrSplitChernSimons V S C)
    (hI : Nonempty G.S → ∃ K : SeamGeometry G, ∀ g₁ g₂, R g₁ g₂ → K.HasImageCharges g₁ g₂)
    {F : ResidualSpace P → LaurentSeries ℂ} (hF : ∀ W : ResidualSpace P, F W ∈ framingConstants ∧
      (F W).coeff 0 = 1 ∧ (C = signConstants ∨ Nonempty P.N ∨ IsEmpty ι → F W = 1) ∧
        ∀ U : ResidualSpace P, AgreeUpToSmooth W.propagator U.propagator → F W = F U) :
    ∃ E : ResidualSpace A → ResidualSpace B → LaurentSeries ℂ,
      (∀ W₁ W₂, E W₁ W₂ ∈ framingConstants ∧ (E W₁ W₂).coeff 0 = 1 ∧
        (C = signConstants ∨ Nonempty P.N ∨ IsEmpty ι → E W₁ W₂ = 1) ∧
        ∀ U₁ U₂, AgreeUpToSmooth W₁.propagator U₁.propagator →
          AgreeUpToSmooth W₂.propagator U₂.propagator → E W₁ W₂ = E U₁ U₂) ∧
      ∀ W₁ ∈ S A, ∀ W₂ ∈ S B, (∀ (g₁ : GaugeFixing A) (g₂ : GaugeFixing B),
        (∃ γ, Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
          g₁.propagator = W₁.propagator + γ) →
        (∃ γ, Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
          g₂.propagator = W₂.propagator + γ) → R g₁ g₂) →
      ∀ {g : GaugeFixing P} {c : ResidualBases g}, (∀ W ∈ S P, ∀ M φ,
        IsPushforwardState (V P) W (ResidualSpace.ofBases c) M φ →
          ∃ ψ, IsNormalisedState (V P) (ResidualSpace.ofBases c) ψ ∧
            AreEquivalentUpTo (V P) W.propagator (ResidualSpace.ofBases c)
              {F (ResidualSpace.ofBases c) / F W} φ ψ) →
        ∀ {κ : LaurentSeries ℂ} {φ : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ},
          (ResidualSpace.ofBases c).IsTorsionFactor ι κ →
          IsGraphGluedState G V W₁ W₂ c κ φ →
          ∃ W ∈ S P, ∃ ψ, IsNormalisedState (V P) (ResidualSpace.ofBases c) ψ ∧
            AreEquivalentUpTo (V P) W.propagator (ResidualSpace.ofBases c)
              {E W₁ W₂ * F (ResidualSpace.ofBases c)} φ ψ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨w, hw, θ, hglue⟩ := exists_seamConstant h hI
  -- the constants of the gauge fixings with the joined singularity
  let Q : ResidualSpace A → ResidualSpace B → Set (LaurentSeries ℂ) := fun W₁ W₂ =>
    {x | ¬(C = signConstants ∨ Nonempty P.N ∨ IsEmpty ι) ∧
      ∃ (g' : GaugeFixing P) (b : ResidualBases g'),
        HasJoinedSingularity G θ W₁.propagator W₂.propagator g'.propagator ∧
          x = w / F (ResidualSpace.ofBases b)}
  have hQ : ∀ {W₁ W₂}, ∀ x ∈ Q W₁ W₂, ∀ y ∈ Q W₁ W₂, x = y := by
    rintro W₁ W₂ x ⟨-, g', b, hs, rfl⟩ y ⟨-, g'', b', hs', rfl⟩
    obtain ⟨γ, hγ, he⟩ := hs.exists_isSmoothForm hs' g'.isPropagator.1 g''.isPropagator.1
    exact congrArg (w / ·) ((hF _).2.2.2 (ResidualSpace.ofBases b')
      ⟨Set.univ, Filter.univ_mem, γ, hγ, fun q _ => he q⟩)
  have hsub : ∀ {W₁ W₂ U₁ U₂}, AgreeUpToSmooth W₁.propagator U₁.propagator →
      AgreeUpToSmooth W₂.propagator U₂.propagator → Q W₁ W₂ ⊆ Q U₁ U₂ := by
    intro W₁ W₂ U₁ U₂ h₁ h₂ x hx
    obtain ⟨γ₁, hγ₁, e₁⟩ := h₁.exists_eq_add
    obtain ⟨γ₂, hγ₂, e₂⟩ := h₂.exists_eq_add
    exact hx.imp_right fun ⟨g', b, hs, hx⟩ => ⟨g', b, hs.congr (agreeNear_of_isSmoothForm hγ₁ e₁)
      (agreeNear_of_isSmoothForm hγ₂ e₂), hx⟩
  have hex : ∀ s : Set (LaurentSeries ℂ), ∃ x, (s.Nonempty → x ∈ s) ∧ (x ∈ s ∨ x = 1) := fun s =>
    s.eq_empty_or_nonempty.elim (fun h => ⟨1, fun h' => (h'.ne_empty h).elim, Or.inr rfl⟩)
      fun ⟨x, hx⟩ => ⟨x, fun _ => hx, Or.inl hx⟩
  choose e he he₁ using hex
  refine ⟨fun W₁ W₂ => e (Q W₁ W₂), fun W₁ W₂ => ?_, fun W₁ h₁ W₂ h₂ hR {g c} hc {κ φ} hκ hφ => ?_⟩
  · beta_reduce
    refine and_assoc.1 ⟨?_, fun hP => (he₁ (Q W₁ W₂)).resolve_left fun hx => hx.1 hP,
      fun U₁ U₂ h₁ h₂ => congrArg e ((hsub h₁ h₂).antisymm (hsub h₁.symm h₂.symm))⟩
    rcases he₁ (Q W₁ W₂) with ⟨-, g', b, -, hx⟩ | hx
    · obtain ⟨hf, hf₁, -⟩ := hF (ResidualSpace.ofBases b)
      have hd := mul_mem_framingConstants hw.2 (inv_mem_framingConstants hf)
      rw [← div_eq_mul_inv] at hd
      have h0 := coeff_zero_mul hd.1 hf.1
      rw [div_mul_cancel₀ _ (ne_zero_and_order_eq_zero hf).1, hw.1.2.1, hf₁, mul_one] at h0
      rw [hx]
      exact ⟨hd, h0.symm⟩
    · rw [hx]
      exact ⟨one_mem_framingConstants, by simp⟩
  · obtain ⟨g', hg', hs, ψ, hψ, hA⟩ := hglue W₁ h₁ W₂ h₂ hR hc hκ hφ
    refine ⟨_, hg', ψ, hψ, ?_⟩
    by_cases hP : C = signConstants ∨ Nonempty P.N ∨ IsEmpty ι
    · have h1 : e (Q W₁ W₂) * F (ResidualSpace.ofBases c) = 1 := by
        rw [(he₁ (Q W₁ W₂)).resolve_left fun hx => hx.1 hP, (hF _).2.2.1 hP, mul_one]
      rw [(hF _).2.2.1 hP, (hF _).2.2.1 hP, div_one, mul_one] at hA
      refine areEquivalentUpTo_of_changeConstants h (fun z hz hz₁ => Eq.trans (hP.elim
        (fun hC => ?_) fun hP => hP.elim hz₁ hz.2.2) h1.symm)
        (hA.mono (Set.singleton_subset_iff.2 hw.1))
      exact eq_one_of_mem_signConstants (hC ▸ hz.1) hz.2.1
    · have hx : w / F (ResidualSpace.ofBases (transportedBases c g')) ∈ Q W₁ W₂ :=
        ⟨hP, g', transportedBases c g', hs.resolve_left (fun h => hP (Or.inl h)) |>.resolve_left
          fun h => hP (Or.inr (Or.inr h)), rfl⟩
      refine hA.mono (Set.singleton_subset_iff.2 (Eq.trans ?_
        (congrArg (· * F (ResidualSpace.ofBases c)) (hQ _ hx _ (he _ ⟨_, hx⟩)))))
      exact (mul_div_assoc _ _ _).symm.trans (div_mul_eq_mul_div _ _ _).symm

end Gluing

end StatementNotions.BVBFV
