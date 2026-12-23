/-
Gluing of the states of two pieces up to equivalence, with a factor of the seam.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.FramingFunction
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.GaugeChange
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ImageCharges
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SeamGluing
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Proofs.NoComponentsWitness
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.SeamConstant
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.MasterSymmetry
import Canon.Lemmas.StatementNotions.BVBFV.JoinedSingularity

/-!
# The factor of a seam

For pieces with image charges at the seam the pairing of the sums over graphs pushes forward to a
constant times the sum over graphs of a gauge fixing of the whole, up to an exact term.  In split
Chern–Simons theory the singularity of this gauge fixing is the joined one, so the constant is its
framing factor times a series that depends on the singularities of the pieces.

## Main results

* `StatementNotions.BVBFV.exists_jointFactor`: **the factor of a seam.**
* `StatementNotions.BVBFV.areEquivalentThrough_of_witness`: equivalence with any state of the whole.
-/

open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Factor

variable {m : ℕ} {A B P : PolarisedManifold (m + 1)} {G : BoundaryGluing A B P}

/-- **The factor of a seam**: a constant is the framing factor of any gauge fixing with the joined
singularity times a function of the singularities of the pieces. -/
theorem exists_jointFactor (G : BoundaryGluing A B P) (θ : P.PairForm (m + 1)) {z : StateRing}
    (hz : PowerSeries.constantCoeff z = 1) {F : GaugeFixing P → StateRing}
    (hF : ∀ g, PowerSeries.constantCoeff (F g) = 1)
    (hF' : ∀ g g', HaveEqualSingularities g g' → F g = F g') :
    ∃ E : GaugeFixing A → GaugeFixing B → StateRing,
      (∀ g₁ g₂, PowerSeries.constantCoeff (E g₁ g₂) = 1) ∧
      (∀ g₁ k₁ g₂ k₂, HaveEqualSingularities g₁ k₁ → HaveEqualSingularities g₂ k₂ →
        E g₁ g₂ = E k₁ k₂) ∧
      ∀ (g₁ : GaugeFixing A) (g₂ : GaugeFixing B) (g' : GaugeFixing P),
        HasJoinedSingularity G θ g₁.propagator g₂.propagator g'.propagator →
          E g₁ g₂ * F g' = z := by
  let Q : GaugeFixing A → GaugeFixing B → Set StateRing := fun g₁ g₂ => {x | ∃ g' : GaugeFixing P,
    HasJoinedSingularity G θ g₁.propagator g₂.propagator g'.propagator ∧ x * F g' = z}
  have hunit : ∀ g, IsUnit (F g) := fun g =>
    PowerSeries.isUnit_iff_constantCoeff.2 (hF g ▸ isUnit_one)
  have hsub : ∀ {g₁ k₁ g₂ k₂}, HaveEqualSingularities g₁ k₁ → HaveEqualSingularities g₂ k₂ →
      Q g₁ g₂ ⊆ Q k₁ k₂ := by
    intro g₁ k₁ g₂ k₂ h₁ h₂ x hx
    obtain ⟨γ₁, hγ₁, e₁⟩ := h₁.symm
    obtain ⟨γ₂, hγ₂, e₂⟩ := h₂.symm
    obtain ⟨g', hs, hx⟩ := hx
    exact ⟨g', hs.congr (agreeNear_of_isSmoothForm hγ₁ e₁) (agreeNear_of_isSmoothForm hγ₂ e₂), hx⟩
  have hex : ∀ s : Set StateRing, ∃ x, (s.Nonempty → x ∈ s) ∧ (x ∈ s ∨ x = 1) := fun s =>
    s.eq_empty_or_nonempty.elim (fun h => ⟨1, fun h' => (h'.ne_empty h).elim, Or.inr rfl⟩)
      fun ⟨x, hx⟩ => ⟨x, fun _ => hx, Or.inl hx⟩
  choose e he he₁ using hex
  refine ⟨fun g₁ g₂ => e (Q g₁ g₂), fun g₁ g₂ => ?_, fun g₁ k₁ g₂ k₂ h₁ h₂ =>
    congrArg e ((hsub h₁ h₂).antisymm (hsub h₁.symm h₂.symm)), fun g₁ g₂ g' hs => ?_⟩
  · rcases he₁ (Q g₁ g₂) with ⟨g', -, hx⟩ | hx
    · have h := congrArg PowerSeries.constantCoeff hx
      rwa [map_mul, hF, mul_one, hz] at h
    · exact (congrArg _ hx).trans (map_one _)
  · obtain ⟨w, hw⟩ := hunit g'
    obtain ⟨g'', hs', hx⟩ := he (Q g₁ g₂)
      ⟨z * w⁻¹.1, g', hs, by rw [← hw, Units.inv_mul_cancel_right]⟩
    obtain ⟨γ, hγ, hγe⟩ := hs'.exists_isSmoothForm hs g''.isPropagator.1 g'.isPropagator.1
    rwa [hF' g' g'' ⟨γ, hγ, fun q _ => hγe q ‹_›⟩]

end Factor

section Witness

variable {m : ℕ} {A B P : PolarisedManifold (m + 1)} {G : BoundaryGluing A B P} {g₁ : GaugeFixing A}
  {g₂ : GaugeFixing B} {g : GaugeFixing P} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
  {c : ResidualBases g} {ι : Type} [Fintype ι] {V : Interaction (m + 1) P.M ι}

/-- Without components every gauge fixing of the whole is a witness. -/
theorem hasWitness_of_isEmpty [IsEmpty ι] {V₁ : Interaction (m + 1) A.M ι}
    {V₂ : Interaction (m + 1) B.M ι} [IsEmpty V₁.Monomial] [IsEmpty V₂.Monomial]
    [IsEmpty V.Monomial] (g' : GaugeFixing P)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hpair : IsCompositeSeamPairing G
      (feynmanState V₁ c₁.gaugeData A.orientation A.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData B.orientation B.boundaryOrientation) F)
    (hΨ : IsResidualPushforward G c₁ c₂ c F Ψ₀) : HasWitness ι V {g'} 1 c Ψ₀ := by
  have := isEmpty_point (n := m + 1) (ι := ι) (N := P.N) (ρ := c.gaugeData.Res) (s := P.aPart)
    (deg := c.gaugeData.deg)
  refine ⟨g', rfl, 0, zero_mem _, fun _ _ _ _ _ _ _ _ _ => by simp, fun _ _ => rfl, ?_⟩
  rw [GluedState.masterOperator_eq_zero_of_isEmpty]
  funext l
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x => this.elim x
  show (0 : StateRing) = Ψ₀ [] - 1 * feynmanState _ (transportedBases c g').gaugeData
    P.orientation P.boundaryOrientation []
  rw [GluedState.apply_nil_of_isResidualPushforward hΨ, apply_nil_of_isCompositeSeamPairing hpair,
    GluedState.feynmanState_nil_of_isEmpty, GluedState.feynmanState_nil_of_isEmpty,
    GluedState.feynmanState_nil_of_isEmpty]
  simp

omit [Fintype ι] in
/-- The identity is a conjugation of a boundary operator to itself. -/
theorem isBoundaryConjugation_id [Fintype ι] {n : ℕ} {P : PolarisedManifold n} {g : GaugeFixing P}
    {V : Interaction n P.M ι} (c : ResidualBases g) :
    IsBoundaryConjugation c.gaugeData g.propagator V P.boundaryOrientation id :=
  fun _ hF hFw => ⟨hF, hFw, fun _ _ _ => rfl, fun _ => rfl, fun _ h => h, fun _ => rfl, rfl⟩

/-- **Equivalence with any state of the whole**: from the gauge fixing of a witness the functional
goes on to one whose state is equivalent, through the same operator. -/
theorem areEquivalentThrough_of_witness [DecidableEq ι] (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) {g' : GaugeFixing P} (hg' : HasSmoothShifts V g')
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing} {a w w' : StateRing}
    {u : FunctionalMap P ι} (h : HasWitness ι V {g'} (a * w') c Ψ₀)
    (hw : AreEquivalentThrough (transportedBases c g') g V u
      (w' • sumOverGraphs V (transportedBases c g') g')
      (w • sumOverGraphs V (transportedBases c g') g)) :
    IsSymmetricFunctional (G := (transportedBases c g').gaugeData) Ψ₀ ∧
      AreEquivalentThrough (transportedBases c g') g V u Ψ₀ ((a * w) • sumOverGraphs V c g) := by
  obtain ⟨g', rfl, ξ, hξ, hξs, hξd, he⟩ := h
  let d := transportedBases c g'
  have hs := isSymmetricFunctional_sumOverGraphs (V := V) d g'
  have hm := masterOperator_withForms_eq (V := V) (G := c.gaugeData) g'.propagator d.gaugeData.chi
    d.gaugeData.chiDual P.boundaryOrientation ξ
  have hM : IsSymmetricFunctional (G := d.gaugeData) (masterOperator V d.gaugeData
      P.boundaryOrientation ξ) :=
    RegularPrimitive.isSymmetricFunctional_master (ResidualSpace.ofBases d) m.succ_ne_zero hcme hV
      ((congrArg (fun η => HiddenFacesVanish V (d.gaugeData.withForms η _ _))
        (add_zero g'.propagator)).mp (hg' d 0 _ _ Manifold.isSmoothForm_zero)) ⟨hξ, hξs⟩
  have he' : Ψ₀ = masterOperator V d.gaugeData P.boundaryOrientation ξ +
      (a * w') • sumOverGraphs V d g' := sub_eq_iff_eq_add.1 (he.symm.trans hm.symm)
  have hΨ₀ : IsSymmetricFunctional (G := d.gaugeData) Ψ₀ := he' ▸ hM.add (hs.smul _)
  have hneg : masterOperator V d.gaugeData P.boundaryOrientation (-(1 : StateRing) • ξ) =
      -masterOperator V d.gaugeData P.boundaryOrientation ξ :=
    (StateScaling.masterOperator_smul (G := d.gaugeData) _ _).trans (neg_one_smul StateRing _)
  have h₁ : AreEquivalentThrough d g' V id Ψ₀ ((a * w') • sumOverGraphs V d g') :=
    ⟨isBoundaryConjugation_id d, -(1 : StateRing) • ξ, IsSymmetricFunctional.smul ⟨hξ, hξs⟩ _,
      fun l hl => mul_eq_zero_of_right _ (hξd l hl),
      (congrArg ((a * w') • sumOverGraphs V d g' - ·) (extendToResidual_id hΨ₀.1)).trans
        (Eq.trans (by rw [he', sub_add_cancel_right]) hneg.symm)⟩
  have h₂ := hw.smul (hs.smul w') a
  rw [smul_smul, smul_smul] at h₂
  exact ⟨hΨ₀, AreEquivalentThrough.trans (c := d) (gf₁ := g') (gf' := g) (u₁ := id) (u₂ := u)
    m.succ_ne_zero hΨ₀ (hs.smul _) h₁ h₂⟩

end Witness

section Models

variable {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **Gluing in BF theory**: up to an exact term the pairing of the sums over graphs pushes forward
to that of a gauge fixing of the whole. -/
theorem exists_hasWitness_bf {m : ℕ} {A B P : PolarisedManifold (m + 1)} {G : BoundaryGluing A B P}
    {g₁ : GaugeFixing A} {g₂ : GaugeFixing B} (h : Nonempty G.S → HasImageCharges G g₁ g₂)
    (b : Module.Basis ι ℝ 𝔤)
    (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) {c₁ : ResidualBases g₁}
    {c₂ : ResidualBases g₂} {g : GaugeFixing P} {c : ResidualBases g}
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hpair : IsCompositeSeamPairing G
      (feynmanState (Interaction.bf (m + 1) A.M b) c₁.gaugeData A.orientation A.boundaryOrientation)
      (feynmanState (Interaction.bf (m + 1) B.M b) c₂.gaugeData B.orientation B.boundaryOrientation)
      F)
    (hΨ : IsResidualPushforward G c₁ c₂ c F Ψ₀) :
    ∃ g', HasWitness ι (Interaction.bf (m + 1) P.M b) {g'} 1 c Ψ₀ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have := fun P : PolarisedManifold (m + 1) => isEmpty_monomial_bf (M := P.M) (n := m + 1) b
    exact ⟨g, hasWitness_of_isEmpty g hpair hΨ⟩
  · obtain ⟨g', -, z, ξ, -, hz, hξ⟩ := exists_witness_bf_of_imageCharges h b htr hpair hΨ
    obtain rfl : z = 1 := (mul_one z).symm.trans (hz 1 rfl)
    exact ⟨g', g', rfl, ξ, hξ⟩

/-- **Gluing in split Chern–Simons theory**: up to an exact term the pairing of the sums over graphs
pushes forward to that of a gauge fixing of the whole times its framing factor and a factor of the
seam, which depends on the singularities of the pieces. -/
theorem exists_hasWitness_splitChernSimons [hd : DecidableEq ι] {A B' C : PolarisedManifold 2}
    {G : BoundaryGluing A B' C} {R : GaugeFixing A → GaugeFixing B' → Prop}
    (h : Nonempty G.S → ∃ K : SeamGeometry (m := 1) G,
      ∀ g₁ g₂, R g₁ g₂ → K.HasImageCharges (m := 1) g₁ g₂)
    (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hcme : (Interaction.splitChernSimons C.M B e).SatisfiesCME)
    (hU : (Interaction.splitChernSimons C.M B e).IsUnimodular) {F : GaugeFixing C → StateRing}
    (hF : ∀ g, PowerSeries.constantCoeff (F g) = 1)
    (hF' : ∀ g g', HaveEqualSingularities (m := 1) g g' → F g = F g') {k : GaugeFixing C}
    (hk : IsSymmetricUpToSmooth k.propagator) :
    ∃ E : GaugeFixing A → GaugeFixing B' → StateRing,
      (∀ g₁ g₂, PowerSeries.constantCoeff (E g₁ g₂) = 1) ∧
      (∀ g₁ k₁ g₂ k₂, HaveEqualSingularities (m := 1) g₁ k₁ →
        HaveEqualSingularities (m := 1) g₂ k₂ → E g₁ g₂ = E k₁ k₂) ∧
      ∀ {g₁ : GaugeFixing A} {g₂ : GaugeFixing B'}, R g₁ g₂ → IsSymmetricUpToSmooth g₁.propagator →
        IsSymmetricUpToSmooth g₂.propagator → ∀ {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
          {g : GaugeFixing C} {c : ResidualBases g}
          {F₀ : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
          {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}, IsCompositeSeamPairing G
            (feynmanState (Interaction.splitChernSimons A.M B e) c₁.gaugeData A.orientation
              A.boundaryOrientation)
            (feynmanState (Interaction.splitChernSimons B'.M B e) c₂.gaugeData B'.orientation
              B'.boundaryOrientation) F₀ →
          IsResidualPushforward G c₁ c₂ c F₀ Ψ₀ → ∃ g', IsSymmetricUpToSmooth g'.propagator ∧
            HasWitness ι (Interaction.splitChernSimons C.M B e) {g'} (E g₁ g₂ * F g') c Ψ₀ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rcases isEmpty_or_nonempty ι with _ | _
  · have := fun P : PolarisedManifold 2 => isEmpty_monomial_splitChernSimons (M := P.M) B e
    obtain ⟨w, hw⟩ : IsUnit (F k) := PowerSeries.isUnit_iff_constantCoeff.2 (hF k ▸ isUnit_one)
    have h1 := congrArg PowerSeries.constantCoeff w.inv_mul
    rw [map_mul, hw, hF, mul_one, map_one] at h1
    refine ⟨fun _ _ => w⁻¹.1, fun _ _ => h1, fun _ _ _ _ _ _ => rfl,
      fun {g₁ g₂} _ _ _ {c₁ c₂ g c F₀ Ψ₀} hpair hΨ => ⟨k, hk, ?_⟩⟩
    rw [← hw, Units.inv_mul]
    exact hasWitness_of_isEmpty (m := 1) k hpair hΨ
  · obtain ⟨z, θ, h1, -, hz⟩ := exists_witness_splitChernSimons_of_imageCharges h B e hcme hU
    obtain ⟨E, hE, hE', hEF⟩ := exists_jointFactor (m := 1) G θ h1 hF hF'
    refine ⟨E, hE, hE', fun {g₁ g₂} hR hs₁ hs₂ {c₁ c₂ g c F₀ Ψ₀} hpair hΨ => ?_⟩
    obtain ⟨g', ⟨hs, hj⟩, hξ⟩ := hz hR hs₁ hs₂ hpair hΨ
    exact ⟨g', hs, hEF g₁ g₂ g' hj ▸ ⟨g', rfl, hξ⟩⟩

end Models

end StatementNotions.BVBFV
