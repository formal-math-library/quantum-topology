/-
Tests for normalised states of BF-like theories and their gluing.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.FieldTheory.BVBFV.BoundaryOperator.Sanity
import Canon.FieldTheory.BVBFV.GaugeEquivalence.Sanity
import Canon.FieldTheory.BVBFV.FeynmanState.Sanity
import Canon.FieldTheory.BVBFV.SeamPairing.Sanity
import Canon.FieldTheoryResults.BVBFV.TorsionFactor.Sanity
import Canon.FieldTheoryResults.BVBFV.FibreIntegral.Sanity
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates
import Canon.FieldTheoryResults.BVBFV.ResidualSpace.Sanity
import Canon.Lemmas.QuantisationTheory.BVBFV.ScaledFibreIntegral
import Canon.Lemmas.FieldTheoryResults.BVBFV.UnionBefore
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyState
import Canon.Lemmas.QuantisationTheory.BVBFV.UnimodularFirstProperty
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.ComplementPair
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.CarriedField
import Canon.Lemmas.QuantisationTheory.BVBFV.SecondGauge
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.SplitChernSimons

/-!
# Tests for the notions of the theorem on BF and Chern-Simons theories

* With the vertex variable set to one they give the states of residual spaces: the state of
  cohomological fields and the glued state.
* A normalised state is determined and starts with the torsion factor of the coordinates in which
  it is read: on the interval the phase times `|a|⁻¹` in the coordinate of `a`, also when it is
  computed in other bases; with two `A`-ends `ħ` times the phase, to the number of components.
  Zero and, on the interval, the bare sum over graphs are none.  In one system of coordinates it
  is the factor times the sum over graphs; in others it is that of the gauge fixing of the second
  bases: for `∫ dt B A` with two `A`-ends two gauge fixings give different states.
* A state is equivalent to itself, to its negative and to itself plus an exact term, a framing
  series starting with one is allowed where listed; without residual fields and interaction no
  other series is, and twice the constant one is not equivalent to it.
* The boundary operator of unimodular BF theory squares to zero; that of `A⁰ + B₀ A⁰ A¹` on
  the segment, whose classical master equation fails, does not.
* Glued states are residual pushforwards of the pairing.  Two segments glue their constants to
  one, and not to zero; nothing beside the interval, read in the coordinate of `a`, multiplies
  the constant term by the Gaussian factor `|a|⁻¹`.  Where the complement is an odd pair of lines,
  the power `ħ⁻¹` of the Gaussian factor cancels the one of the average.  A residual field of
  the first piece that survives the gluing is carried over with its sign.
* In split Chern–Simons theory short loops have to contribute zero on every manifold: on the
  three-torus they do for the two by two matrices, and the master equation fails.
-/

noncomputable section

namespace QuantisationTheory.BVBFV.InteractingTheorySanity

open scoped Manifold ContDiff Topology
open Module Set Filter
open _root_.BVBFV

set_option maxSynthPendingDepth 3

/-! ### Normalised states -/

section Normalised

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n}
  {gf gf' : GaugeFixing P} {V : Interaction n P.M ι} {c : ResidualBases gf}
  {c' : ResidualBases gf'}

omit [Fintype ι] in
/-- The transition to the same bases fixes a formal functional. -/
theorem comap_transition_self_eq (c : ResidualBases gf) :
    ∀ (l : List (c.gaugeData.variables ι).Point)
      (F : List (c.gaugeData.variables ι).Point → StateRing),
      F ∈ formalFunctionals (c.gaugeData.variables ι) StateRing →
        comap (c.transition ι c) F l = F l := by
  intro l
  induction l with
  | nil => exact fun F _ => comap_nil _ F
  | cons x l ih =>
    intro F hF
    have hG : (fun m => F (m ++ l)) ∈ formalFunctionals (c.gaugeData.variables ι) StateRing :=
      ⟨fun pre post i v v' => by simpa using hF.1 pre (post ++ l) i v v',
        fun pre post i a v => by simpa using hF.2.1 pre (post ++ l) i a v,
        fun pre post y z => by simpa using hF.2.2 pre (post ++ l) y z⟩
    have h1 := GaugeEquivalenceSanity.comap_transition_self (ι := ι) c hG x
    refine (comap_cons _ F x l).trans (Eq.trans ?_ h1)
    rw [comap_cons]
    refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    rw [ih _ (insertion_mem hF y), comap_nil]
    rfl

/-- **In one system of coordinates the state is the torsion factor times the sum over graphs.** -/
theorem eq_smul_feynmanState {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsNormalisedFeynmanState V c c Ψ)
    (hf : feynmanState V c.gaugeData P.orientation P.boundaryOrientation ∈
      formalFunctionals (c.gaugeData.variables ι) StateRing) :
    ∃ (e : ℤ) (z : ℂ),
      FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z) ∧
      Ψ = constantCoefficient z e •
        feynmanState V c.gaugeData P.orientation P.boundaryOrientation := by
  obtain ⟨e, z, hκ, rfl⟩ := h
  refine ⟨e, z, hκ, congrArg (constantCoefficient z e • ·) (funext fun l => ?_)⟩
  exact comap_transition_self_eq c l _ hf

/-- **A normalised state exists as soon as the torsion factor does.** -/
theorem exists_isNormalisedFeynmanState {κ : LaurentSeries ℂ}
    (h : FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) κ) :
    ∃ Ψ, IsNormalisedFeynmanState V c c' Ψ := by
  obtain ⟨k, b, t, hb, ht, rfl⟩ := h
  exact ⟨_, _, _, ⟨k, b, t, hb, ht, rfl⟩, rfl⟩

/-- **The normalised state is unique.** -/
theorem isNormalisedFeynmanState_unique {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsNormalisedFeynmanState V c c' Ψ) (h' : IsNormalisedFeynmanState V c c' Ψ') : Ψ = Ψ' := by
  obtain ⟨e, z, hκ, rfl⟩ := h
  obtain ⟨e', z', hκ', rfl⟩ := h'
  have hne : z ≠ 0 := fun hz =>
    FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_ne_zero hκ (by rw [hz, map_zero])
  have hs := FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_unique hκ hκ'
  have h1 := congrArg (fun s : LaurentSeries ℂ => s.coeff e) hs
  rw [HahnSeries.coeff_single_same] at h1
  have he : e = e' := by
    by_contra hee
    exact hne (h1.trans (HahnSeries.coeff_single_of_ne hee))
  subst he
  rw [HahnSeries.coeff_single_same] at h1
  rw [h1]

/-- **It starts with the torsion factor of the coordinates in which it is read.** -/
theorem coeff_zero_nil {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsNormalisedFeynmanState V c c' Ψ) :
    ∃ (e : ℤ) (z : ℂ),
      FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z) ∧
      PowerSeries.coeff 0 (Ψ []) = hbarMonomial z e := by
  obtain ⟨e, z, hκ, rfl⟩ := h
  refine ⟨e, z, hκ, ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, comap_nil]
  exact (BoundaryOperatorSanity.coeff_zero_constantCoefficient_mul _ _ _).trans
    (by rw [coeff_zero_feynmanState_nil, mul_one])

/-- A monomial with a non-zero coefficient is not zero. -/
theorem hbarMonomial_ne_zero {z : ℂ} (hz : z ≠ 0) (e : ℤ) : hbarMonomial z e ≠ 0 :=
  (IsUnit.mul (IsUnit.map _ (isUnit_iff_ne_zero.2 hz)) (LaurentPolynomial.isUnit_T e)).ne_zero

/-- **Non-example:** zero is no normalised state. -/
theorem not_isNormalisedFeynmanState_zero : ¬ IsNormalisedFeynmanState V c c' 0 := fun h => by
  obtain ⟨e, z, hκ, h0⟩ := coeff_zero_nil h
  refine hbarMonomial_ne_zero (fun hz => ?_) e (h0.symm.trans (map_zero _))
  exact FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_ne_zero hκ (by rw [hz, map_zero])

end Normalised

section IntervalState

open IntervalModel
open FieldTheoryResults.BVBFV.FreeModel (freeFamily)
open FieldTheoryResults.BVBFV.IntervalWitness (bases)

/-- **On the interval the state in the coordinate of `a` starts with the phase times `|a|⁻¹`**, in
whichever bases the graphs are computed. -/
theorem interval_coeff_zero (a b : ℝˣ)
    {Ψ : List ((bases a).gaugeData.variables Unit).Point → StateRing}
    (h : IsNormalisedFeynmanState (freeFamily 0 Unit free) (bases a) (bases b) Ψ) :
    PowerSeries.coeff 0 (Ψ []) =
      hbarMonomial (phase 1 1 IntervalEdge.bettiNone * ((|(a : ℝ)|⁻¹ : ℝ) : ℂ)) 0 := by
  obtain ⟨e, z, hκ, h0⟩ := coeff_zero_nil h
  have hu := FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_unique hκ
    (FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_interval a 1)
  have hne : z ≠ 0 := fun hz =>
    FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_ne_zero hκ (by rw [hz, map_zero])
  rw [pow_one] at hu
  have h1 := congrArg (fun s : LaurentSeries ℂ => s.coeff e) hu
  rw [HahnSeries.coeff_single_same] at h1
  have he : e = 0 := by
    by_contra hee
    exact hne (h1.trans (HahnSeries.coeff_single_of_ne hee))
  subst he
  rw [HahnSeries.coeff_single_same] at h1
  rw [h0, h1]

open FieldTheoryResults.BVBFV.IntervalWitness (basesTwo) in
/-- **With two `A`-ends the state of `N` components starts with the phase times `ħ`, to the power
`N`.** -/
theorem two_ends_coeff_zero (N : ℕ)
    {Ψ : List (basesTwo.gaugeData.variables (Fin N)).Point → StateRing}
    (h : IsNormalisedFeynmanState (freeFamily 0 (Fin N) (interval Set.univ)) basesTwo basesTwo Ψ) :
    PowerSeries.coeff 0 (Ψ []) =
      hbarMonomial (phase 1 1 IntervalEdge.bettiBoth ^ N) (N : ℤ) := by
  obtain ⟨e, z, hκ, h0⟩ := coeff_zero_nil h
  have hu := FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_unique hκ
    (FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_two_ends (Fintype.card (Fin N)))
  have hne : z ≠ 0 := fun hz =>
    FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_ne_zero hκ (by rw [hz, map_zero])
  rw [Fintype.card_fin] at hu
  have h1 := congrArg (fun s : LaurentSeries ℂ => s.coeff e) hu
  rw [HahnSeries.coeff_single_same] at h1
  have he : e = N := by
    by_contra hee
    exact hne (h1.trans (HahnSeries.coeff_single_of_ne hee))
  subst he
  rw [HahnSeries.coeff_single_same] at h1
  rw [h0, h1]

/-- **Example:** the interval has such states. -/
theorem exists_interval_state (a b : ℝˣ) :
    ∃ Ψ, IsNormalisedFeynmanState (freeFamily 0 Unit free) (bases a) (bases b) Ψ :=
  exists_isNormalisedFeynmanState
    (FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_interval a (Fintype.card Unit))

/-- **Non-example:** the bare sum over graphs lacks the factor. -/
theorem not_isNormalisedFeynmanState_bare :
    ¬ IsNormalisedFeynmanState (freeFamily 0 Unit free) (bases 1) (bases 1)
      (feynmanState (freeFamily 0 Unit free) (bases 1).gaugeData free.orientation
        free.boundaryOrientation) :=
  fun h => by
    have h1 := interval_coeff_zero 1 1 h
    rw [coeff_zero_feynmanState_nil] at h1
    have h2 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 0) h1
    simp [SeamPairingSanity.coeff_hbarMonomial] at h2
    exact FieldTheoryResults.BVBFV.UnionModel.phase_interval_ne_one h2.symm

open FieldTheoryResults.BVBFV.IntervalWitness (basesTwo) in
/-- **The graphs are those of the gauge fixing of the second bases:** with two `A`-ends and the
vertex `∫ dt B A`, the representatives `dt` and `d (t ^ 2)` give different states in the same
coordinates. -/
theorem normalisedState_sees_gauge
    {Ψ Ψ' : List (basesTwo.gaugeData.variables Unit).Point → StateRing}
    (h : IsNormalisedFeynmanState SecondGauge.lengthVertex basesTwo basesTwo Ψ)
    (h' : IsNormalisedFeynmanState SecondGauge.lengthVertex basesTwo SecondGauge.bases Ψ') :
    Ψ' ≠ Ψ := by
  obtain ⟨e, z, hκ, rfl⟩ := h
  obtain ⟨e', z', hκ', rfl⟩ := h'
  have hne : z ≠ 0 := fun hz =>
    FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_ne_zero hκ (by rw [hz, map_zero])
  have h1 := congrArg (fun s : LaurentSeries ℂ => s.coeff e)
    (FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_unique hκ hκ')
  rw [HahnSeries.coeff_single_same] at h1
  have he : e = e' := by
    by_contra hee
    exact hne (h1.trans (HahnSeries.coeff_single_of_ne hee))
  subst he
  rw [HahnSeries.coeff_single_same] at h1
  subst h1
  intro heq
  have h2 := congrArg (fun F => PowerSeries.coeff 1 (F SecondGauge.endPair)) heq
  exact SecondGauge.comap_feynmanState_ne (mul_left_cancel₀ (hbarMonomial_ne_zero hne e)
    ((PowerSeries.coeff_C_mul 1 _ _).symm.trans (h2.trans (PowerSeries.coeff_C_mul 1 _ _))))

end IntervalState

/-! ### Equivalence up to sign -/

section Equivalence

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n} {gf : GaugeFixing P}
  (c : ResidualBases gf) (gf' : GaugeFixing P) (V : Interaction n P.M ι) {Z : Set StateRing}

/-- **It is gauge equivalence with the constant a sign.** -/
theorem areGaugeEquivalent {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}
    (h : AreEquivalentUpToSign c gf' V Z Ψ Ψ') : AreGaugeEquivalent c.gaugeData gf'.propagator V
        P.boundaryOrientation Ψ Ψ' := by
  obtain ⟨ε, u, ξ, hε, hu, -, hξ, hw, hd, he⟩ := h
  refine ⟨u, ε, ξ, hu, ?_, hξ, hw, hd, he⟩
  rcases hε with rfl | rfl
  exacts [isUnit_one, isUnit_one.neg]

/-- **What is equivalent to zero vanishes at order zero in the degrees other than zero.** -/
theorem coeff_zero_of_areEquivalentUpToSign_zero
    {Ψ' : List (c.gaugeData.variables ι).Point → StateRing}
    (h : AreEquivalentUpToSign c gf' V Z 0 Ψ') {l : List (c.gaugeData.variables ι).Point}
    (hl : ∀ x ∈ l, CompositeIndex.block? x.1 = none)
    (hdeg : (c.gaugeData.variables ι).listDegree l ≠ 0) : PowerSeries.coeff 0 (Ψ' l) = 0 :=
  GaugeEquivalenceSanity.coeff_zero_of_areGaugeEquivalent_zero _ _ _ _
    (areGaugeEquivalent c gf' V h) hl hdeg

/-- A state is equivalent to itself plus an exact term. -/
theorem areEquivalentUpToSign_add_exact (hu : IsBoundaryConjugation c.gaugeData gf'.propagator V
    P.boundaryOrientation id)
    {Ψ ξ : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    (hξ : ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing) (hw : IsWordSymmetric
        c.gaugeData ξ)
    (hd : HasDegree (-1) ξ) :
    AreEquivalentUpToSign c gf' V {1} Ψ (Ψ + masterOperator V { c.gaugeData with eta :=
        gf'.propagator } P.boundaryOrientation ξ) :=
  ⟨1, id, ξ, Or.inl rfl, hu, rfl, hξ, hw, hd, by
    rw [GaugeEquivalenceSanity.extendToResidual_id c.gaugeData gf'.propagator hΨ, one_smul,
        add_sub_cancel_left]⟩

/-- **A state is equivalent to itself and to its negative.** -/
theorem areEquivalentUpToSign_self_and_neg {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing) :
    AreEquivalentUpToSign c gf V {1} Ψ Ψ ∧ AreEquivalentUpToSign c gf V {1} Ψ (-Ψ) := by
  have h0 := (GaugeEquivalenceSanity.masterOperator_zero (ι := ι) c.gaugeData V
      P.boundaryOrientation).symm
  constructor
  · refine ⟨1, id, 0, Or.inl rfl, GaugeEquivalenceSanity.isBoundaryConjugation_id c.gaugeData V
      P.boundaryOrientation, rfl,
      Submodule.zero_mem _, GaugeEquivalenceSanity.isWordSymmetric_zero _, fun _ _ => rfl, ?_⟩
    rw [GaugeEquivalenceSanity.extendToResidual_id c.gaugeData gf.propagator hΨ, one_smul, sub_self]
    exact h0
  · refine ⟨-1, id, 0, Or.inr rfl, GaugeEquivalenceSanity.isBoundaryConjugation_id c.gaugeData V
      P.boundaryOrientation, rfl,
      Submodule.zero_mem _, GaugeEquivalenceSanity.isWordSymmetric_zero _, fun _ _ => rfl, ?_⟩
    rw [GaugeEquivalenceSanity.extendToResidual_id c.gaugeData gf.propagator hΨ, neg_one_smul,
        neg_neg, sub_self]
    exact h0

/-- **A framing series starting with one is allowed where it is listed.** -/
theorem areEquivalentUpToSign_framing [IsEmpty V.Monomial] {a : StateRing}
    (ha : PowerSeries.coeff 0 a = 1) {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing) :
    AreEquivalentUpToSign c gf V {a} Ψ (a • Ψ) := by
  refine ⟨1, fun F => a • F, 0, Or.inl rfl,
    GaugeEquivalenceSanity.isBoundaryConjugation_smul_of_isEmpty c.gaugeData gf.propagator V
        P.boundaryOrientation ha,
    mul_one a, Submodule.zero_mem _, GaugeEquivalenceSanity.isWordSymmetric_zero _,
    fun _ _ => rfl, ?_⟩
  refine Eq.trans (funext fun l => ?_) (GaugeEquivalenceSanity.masterOperator_zero c.gaugeData V
      P.boundaryOrientation).symm
  have hid := congrFun (GaugeEquivalenceSanity.extendToResidual_id c.gaugeData gf.propagator hΨ) l
  simp only [extendToResidual, id] at hid
  simp only [one_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, extendToResidual, Pi.zero_apply,
    sub_eq_zero]
  rw [mul_left_comm]
  exact congrArg (a * ·) hid.symm

/-- **Non-example:** without residual fields twice the constant one is not equivalent to it. -/
theorem not_areEquivalentUpToSign_double [IsEmpty c.gaugeData.Res] :
    ¬ AreEquivalentUpToSign c gf' V Z one ((2 : StateRing) • one) := by
  rintro ⟨ε, u, ξ, hε, hu, -, -, -, -, he⟩
  have h := congrArg (fun F => PowerSeries.coeff 0 (F [])) he
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub] at h
  rw [GaugeEquivalenceSanity.coeff_zero_masterOperator { c.gaugeData with eta := gf'.propagator }
      V P.boundaryOrientation ξ (l := [])
      (by simp),
    GaugeEquivalenceSanity.coeff_zero_extendToResidual c.gaugeData gf'.propagator V
        P.boundaryOrientation hu one_mem
      (GaugeEquivalenceSanity.isWordSymmetric_one _) (l := []) (by simp)] at h
  simp [one, residualLaplacian, map_ofNat] at h
  have h2 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 0) h
  rcases hε with rfl | rfl <;> norm_num [SeamPairingSanity.coeff_laurent_one] at h2

/-- **Non-example:** where only one is listed, no other series rescales the constant one. -/
theorem not_areEquivalentUpToSign_framing [IsEmpty c.gaugeData.Res] [IsEmpty V.Monomial]
    {a : StateRing} (ha : PowerSeries.coeff 0 a = 1) (ha' : a ≠ 1) :
    ¬ AreEquivalentUpToSign c gf' V {1} one (a • one) := by
  rintro ⟨ε, u, ξ, hε, hu, h1, -, -, -, he⟩
  have hm : masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation ξ []
      = 0 := by
    simp [masterOperator, residualLaplacian, boundaryOperator, boundaryDeRhamOperator,
      boundaryDeRhamAux, BoundaryOperatorSanity.perturbative_of_isEmpty]
  have hx : extendToResidual c.gaugeData gf'.propagator u one [] = u one [] := by
    have ho : (fun b : List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point =>
        (one : List (c.gaugeData.variables ι).Point → StateRing)
          (b.map (boundaryInclusion c.gaugeData gf'.propagator))) = one := by
      funext b; cases b <;> rfl
    simp [extendToResidual, sortingSign, sortingParity, ho]
  have h := congrFun he []
  rw [hm, Pi.sub_apply, hx, h1, sub_eq_zero, Pi.smul_apply, Pi.smul_apply] at h
  simp only [one, smul_eq_mul, List.length_nil, if_true, mul_one] at h
  rcases hε with rfl | rfl
  · exact ha' ((one_mul a).symm.trans h)
  · have h0 := congrArg (fun s : StateRing => (PowerSeries.coeff 0 s).coeff 0) h
    rw [neg_one_mul, map_neg, ha, PowerSeries.coeff_zero_one] at h0
    norm_num [SeamPairingSanity.coeff_laurent_one] at h0

end Equivalence

/-! ### The square of the boundary operator -/

section Square

open BoundaryOperatorSanity IntervalModel
open IntervalPropagator (mixedGauge leftEnd subsingleton_left)

/-- **Example:** for BF theory of a unimodular Lie algebra the boundary operator of every gauge
fixing squares to zero. -/
theorem boundaryOperatorSquaresToZero_bf {n : ℕ} (hn : n ≠ 0) {ι : Type} [Fintype ι]
    [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤)
    (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) {P : PolarisedManifold n}
    {gf : GaugeFixing P} (c : ResidualBases gf) :
    BoundaryOperatorSquaresToZero (Interaction.bf n P.M b) c :=
  fun _ hF hw => UnimodularFirstProperty.boundaryOperator_sq c b htr hn hF hw

/-- The interaction `A⁰ + B₀ A⁰ A¹` in dimension one, whose classical master equation fails by
`A⁰ A¹`. -/
@[reducible] def failingInteraction : Interaction 0 (interval leftEnd).M Bool where
  Monomial := Bool
  fintypeMonomial := inferInstance
  arity t := match t with | false => 1 | true => 3
  field t := match t with
    | false => ![Sum.inl false]
    | true => ![Sum.inr false, Sum.inl false, Sum.inl true]
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq t := by
    cases t <;> simp [Fin.sum_univ_three, fieldDegree]
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _

/-- The unit interval, a manifold of dimension `0 + 1`. -/
local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

local instance (s : Set Ends) : DiscreteTopology (interval s).N :=
  inferInstanceAs (DiscreteTopology Ends)

/-- The segment polarised on the left has no residual fields. -/
def segmentBases : ResidualBases mixedGauge where
  rank _ := 0
  basisA p := have := (subsingleton_left (p : ℕ)).1; Module.Basis.empty _
  basisB p := have := (subsingleton_left (0 + 1 - (p : ℕ))).2; Module.Basis.empty _
  duality _ i := i.elim0

/-- The rules of the segment polarised on the left, without residual fields. -/
abbrev segmentData : GaugeData 0 (interval leftEnd).M (interval leftEnd).N :=
  segmentBases.gaugeData.boundaryData mixedGauge.propagator

/-- The right end, in the `B`-representation. -/
abbrev rightPoint : (interval leftEnd).N :=
  (Sum.inr 0 : Ends)

/-- The value `a` at the right end, as a field there. -/
def endField (a : ℝ) : sideForms 0 (interval leftEnd).N leftEndᶜ 0 :=
  ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0)
      (Sum.elim (fun _ => (0 : ℝ)) (fun _ => a) (y : Ends)),
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).mpr contMDiff_of_discreteTopology,
    fun y hy => ContinuousAlternatingMap.ext fun v => by
      rcases y with y | y
      · rfl
      · exact absurd (Classical.not_not.1 hy) fun ⟨_, h⟩ => Sum.inl_ne_inr h⟩

/-- The composite field of the letter of `A⁰` with value `a` at the right end. -/
def letterField (a : ℝ) : (segmentData.variables Bool).Point :=
  ⟨Sum.inr (false, ⟨[false], List.cons_ne_nil _ _⟩, 0), endField a⟩

/-- A form of degree zero that vanishes at the left end is the field of its value at the right
one. -/
theorem eq_endField (σ : (y : (interval leftEnd).N) → TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ)
    (hσ : ∀ y ∈ leftEnd, σ y = 0) : σ = (endField (σ rightPoint ![])).1 := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Subsingleton.elim v ![]]
  rcases y with y | y
  · rw [hσ _ ⟨y, rfl⟩]
    rfl
  · obtain rfl : y = 0 := Subsingleton.elim _ _
    rfl

/-- The parameter of a point of the segment. -/
def segmentPoint (x : (interval leftEnd).M) : ℝ :=
  (show unitInterval from x).1

/-- The collapsing bulk point is, at small scales, below the right end. -/
theorem collapseBulk_lt_one (u : ConfigurationVector 0 0 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      segmentPoint (collapseBulk segmentData rightPoint t 0 (boundaryRelative u 0)) < 1 := by
  obtain ⟨δ, β, hδ, -, hval⟩ := IntervalPropagator.exists_chart_affine (1 : unitInterval)
  set p := extChartAt (𝓡∂ 1) (1 : unitInterval) (1 : unitInterval) with hp
  have hp1 : β + δ * p 0 = 1 := by
    rw [← hval p (mem_extChartAt_target (1 : unitInterval)), hp, extChartAt_to_inv]
    rfl
  have hp0 : 0 ≤ p 0 := by
    have h : p ∈ range (𝓡∂ 1) := extChartAt_target_subset_range (1 : unitInterval)
      (mem_extChartAt_target (1 : unitInterval))
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  set w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with hw
  have hlim : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] 0) (𝓝[range (𝓡∂ 1)] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_⟩
    · have : Tendsto (fun t : ℝ => p + t • w) (𝓝 0) (𝓝 (p + (0 : ℝ) • w)) :=
        ((continuous_const.add (continuous_id.smul continuous_const))).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (p + t • w) 0
      simp [hw]
      linarith
  filter_upwards [hlim (extChartAt_target_mem_nhdsWithin (1 : unitInterval)),
    self_mem_nhdsWithin] with t htarget (ht : 0 < t)
  have hpt : segmentPoint (collapseBulk segmentData rightPoint t 0 (boundaryRelative u 0)) =
      ((extChartAt (𝓡∂ 1) (1 : unitInterval)).symm (p + t • w) : unitInterval) := by
    unfold collapseBulk segmentPoint
    refine congrArg (fun z => (((extChartAt (𝓡∂ 1) (1 : unitInterval)).symm z : unitInterval) : ℝ))
      (congrArg₂ (· + ·) ?_ ?_)
    · refine congrArg (fun y => extChartAt (𝓡∂ 1) (1 : unitInterval) (segmentData.incl y))
        (show collapseBase rightPoint (0 : EuclideanSpace ℝ (Fin 0)) = rightPoint from ?_)
      rw [collapseBase, add_zero, extChartAt_to_inv]
    · refine congrArg (t • ·) ?_
      show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 •
        EuclideanSpace.single 0 1 + _ = w
      rw [Subsingleton.elim (horizontalPart _) 0, map_zero, add_zero]
      simp [hw]
  rw [hpt, hval _ htarget]
  refine lt_of_le_of_ne ?_ fun h => ?_
  · rw [← hval _ htarget]
    exact unitInterval.le_one _
  · simp [hw] at h
    have : δ * t = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · rw [h'] at hδ; norm_num at hδ
    · linarith

/-- The sign of a word of two different letters, zero on all other words. -/
def wordSign : List Bool → StateRing
  | [false, true] => 1
  | [true, false] => -1
  | _ => 0

theorem wordSign_swap (u v : List Bool) (a b : Bool) :
    wordSign (u ++ a :: b :: v) = -wordSign (u ++ b :: a :: v) := by
  rcases u with _ | ⟨c, _ | ⟨d, u⟩⟩ <;> rcases v with _ | ⟨e, v⟩ <;> cases a <;> cases b <;>
    simp [wordSign]

/-- The antisymmetric functional of the words of two letters. -/
def wordPair : List (segmentData.variables Bool).Point → StateRing
  | [⟨Sum.inr (false, w, 0), α⟩] => wordSign w.1 * algebraMap ℝ StateRing (α.1 rightPoint ![])
  | _ => 0

theorem wordPair_mem : wordPair ∈ formalFunctionals (segmentData.variables Bool) StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · obtain (r | ⟨(_ | _), w, (_ | q)⟩) := i <;> simp [wordPair]
      rw [← mul_add]
      exact congrArg _ (map_add (algebraMap ℝ StateRing) _ _)
    all_goals simp [wordPair]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · obtain (r | ⟨(_ | _), w, (_ | q)⟩) := i <;> simp [wordPair, Algebra.smul_def]
      rw [mul_left_comm (algebraMap ℝ StateRing c)]
      exact congrArg _ (map_mul (algebraMap ℝ StateRing) _ _)
    all_goals simp [wordPair]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> simp [wordPair]

theorem wordPair_wordSymmetric : IsWordSymmetric segmentData wordPair := by
  intro pre post inA u v a b q α
  rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩
  · cases inA <;> cases q <;> simp [wordPair, koszulSign]
    exact (congrArg (· * _) (wordSign_swap u v a b)).trans (neg_mul _ _)
  all_goals simp [wordPair]

/-- The collapse of `A⁰` alone has the value `1` at the right end. -/
theorem boundaryFaceForm_letter (v) :
    boundaryFaceForm failingInteraction segmentData [] (fun _ : Fin (0 + 1) => false)
      (fun _ => none) (interval leftEnd).boundaryOrientation false rightPoint v = 1 := by
  unfold boundaryFaceForm
  erw [if_pos ⟨fun h => h.elim fun _ h' => Sum.inl_ne_inr h', Nat.zero_le _⟩]
  erw [CollapseSanity.formOfValues_zero_apply]
  have hI : ∀ u t, boundaryFaceIntegrand failingInteraction segmentData []
      (fun _ : Fin (0 + 1) => false) (fun _ => none) rightPoint (v : Fin 0 → _) t u = 1 := by
    intro u t
    unfold boundaryFaceIntegrand
    erw [CollapseSanity.wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, CollapseSanity.wedgeValue_nil]
    exact mul_one 1
  erw [show (∫ u in relativeDomain _, Filter.limUnder _ fun t => boundaryFaceIntegrand
    failingInteraction segmentData [] (fun _ : Fin (0 + 1) => false) (fun _ => none) rightPoint
      (v : Fin 0 → _) t u) = 1 from by
    simp only [hI, tendsto_const_nhds.limUnder_eq, MeasureTheory.setIntegral_const]
    erw [CollapseSanity.volume_relativeDomain_zero 0 zero_le_one]
    exact one_smul _ _]
  rw [show sortingSign (actionOrder failingInteraction segmentData (fun _ : Fin (0 + 1) => false)
    [] (collapsedRank failingInteraction segmentData (fun _ : Fin (0 + 1) => false) []
      (fun _ => none) HalfEdge.position)) = 1 from rfl]
  rw [show internalParity failingInteraction segmentData [] (fun _ : Fin (0 + 1) => false)
    (fun _ => none) rightPoint = 1 from rfl]
  simp [relativeSign]
  exact pow_zero _

/-- The join of the field `B₀` to the boundary vertex. -/
def vertexJoin (a : ℝ) :
    HalfEdge failingInteraction segmentData (fun _ : Fin (0 + 1) => true) [letterField a] →
      Option (HalfEdge failingInteraction segmentData (fun _ : Fin (0 + 1) => true) [letterField a])
  | Sum.inl ⟨_, ⟨0, _⟩⟩ => some (Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)
  | Sum.inl ⟨_, ⟨_ + 1, _⟩⟩ => none
  | Sum.inr _ => some (Sum.inl ⟨0, ⟨0, Nat.succ_pos _⟩⟩)

/-- Only `A⁰` alone collapses on the empty list. -/
theorem isCollapsedGraph_nil {inA : Bool} {τ : Fin (0 + 1) → Bool}
    {P : HalfEdge failingInteraction segmentData τ [] →
      Option (HalfEdge failingInteraction segmentData τ [])}
    (h : IsCollapsedGraph failingInteraction segmentData τ [] inA P) :
    inA = false ∧ τ = (fun _ => false) ∧ P = fun _ => none := by
  have hnone : ∀ x, P x = none := fun x => by
    cases e : P x with
    | none => rfl
    | some y =>
        rcases x with g | ⟨b, _⟩
        · rcases y with g' | ⟨b, _⟩
          · exact absurd (Subsingleton.elim (α := Fin 1) g.1 g'.1) ((h.1 _ _ e).2.2 g g' rfl rfl)
          · exact Fin.elim0 (show Fin 0 from b)
        · exact Fin.elim0 (show Fin 0 from b)
  obtain ⟨t, rfl⟩ : ∃ t, τ = fun _ => t :=
    ⟨τ 0, funext fun i => congrArg τ (Subsingleton.elim (α := Fin 1) i 0)⟩
  cases t
  · obtain ⟨i, hi⟩ := h.2 (Sum.inl ⟨0, (⟨0, Nat.one_pos⟩ : Fin 1)⟩) (hnone _)
    cases inA
    · exact ⟨rfl, rfl, funext hnone⟩
    · simp [HalfEdge.field] at hi
  · obtain ⟨i, hi⟩ := h.2 (Sum.inl ⟨0, (⟨1, by omega⟩ : Fin 3)⟩) (hnone _)
    obtain ⟨j, hj⟩ := h.2 (Sum.inl ⟨0, (⟨0, by omega⟩ : Fin 3)⟩) (hnone _)
    cases inA <;> simp [HalfEdge.field] at hi hj

/-- On the composite field of `A⁰` either `A⁰` stands beside it or `B₀` is joined to it. -/
theorem isCollapsedGraph_letter {τ : Fin (0 + 1) → Bool} (a : ℝ)
    {P : HalfEdge failingInteraction segmentData τ [letterField a] →
      Option (HalfEdge failingInteraction segmentData τ [letterField a])}
    (h : IsCollapsedGraph failingInteraction segmentData τ [letterField a] false P) :
    (τ = (fun _ => false) ∧ P = fun _ => none) ∨
      ∃ _ : τ = fun _ => true, HEq P (vertexJoin a) := by
  obtain ⟨t, rfl⟩ : ∃ t, τ = fun _ => t :=
    ⟨τ 0, funext fun i => congrArg τ (Subsingleton.elim (α := Fin 1) i 0)⟩
  have hb : ∀ (b : Fin (boundaryCount segmentData [letterField a]))
      (p : Fin (blockAt segmentData [letterField a] b).2.length),
      HalfEdge.field (V := failingInteraction) (G := segmentData)
        (τ := fun _ : Fin (0 + 1) => t) (l := [letterField a]) (Sum.inr ⟨b, p⟩) =
          Sum.inl false := by
    intro b p
    obtain rfl : b = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : p = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) p _
    rfl
  cases t
  · refine Or.inl ⟨rfl, funext fun x => ?_⟩
    have hx : ∀ x : HalfEdge failingInteraction segmentData (fun _ : Fin (0 + 1) => false)
        [letterField a], x.field = Sum.inl false := by
      rintro (⟨v, p⟩ | ⟨b, p⟩)
      · fin_cases v; fin_cases p; rfl
      · exact hb b p
    cases e : P x with
    | none => rfl
    | some y =>
        obtain ⟨⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := (h.1 x y e).2
        · rw [hx y] at h2; exact absurd h2 Sum.inl_ne_inr
        · rw [hx x] at h1; exact absurd h1 Sum.inl_ne_inr
  · refine Or.inr ⟨rfl, heq_of_eq ?_⟩
    set g : Fin 3 → HalfEdge failingInteraction segmentData (fun _ : Fin (0 + 1) => true)
      [letterField a] := fun p => Sum.inl ⟨0, p⟩ with hg
    set z : HalfEdge failingInteraction segmentData (fun _ : Fin (0 + 1) => true) [letterField a] :=
      Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩ with hz
    have hall : ∀ x : HalfEdge failingInteraction segmentData (fun _ : Fin (0 + 1) => true)
        [letterField a], (∃ p, x = g p) ∨ x = z := by
      rintro (⟨v, p⟩ | ⟨b, p⟩)
      · exact Or.inl ⟨p, by fin_cases v; rfl⟩
      · obtain rfl : b = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : p = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) p _
        exact Or.inr rfl
    have h0 : P (g 0) = some z ∧ P z = some (g 0) := by
      cases e : P (g 0) with
      | none =>
          obtain ⟨i, hi⟩ := h.2 _ e
          exact nomatch hi
      | some y =>
          rcases hall y with ⟨p, rfl⟩ | rfl
          · exact absurd rfl ((h.1 _ _ e).2.2 ⟨0, 0⟩ ⟨0, p⟩ rfl rfl)
          · exact ⟨rfl, (h.1 _ _ e).1⟩
    have hA : ∀ p, p ≠ 0 → P (g p) = none := by
      intro p hp
      cases e : P (g p) with
      | none => rfl
      | some y =>
          rcases hall y with ⟨q, rfl⟩ | rfl
          · exact absurd rfl ((h.1 _ _ e).2.2 ⟨0, p⟩ ⟨0, q⟩ rfl rfl)
          · have h1 := (h.1 _ _ e).1
            rw [h0.2] at h1
            exact absurd (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Option.some.inj h1))).2) fun h2 =>
              hp h2.symm
    funext x
    rcases hall x with ⟨p, rfl⟩ | rfl
    · fin_cases p
      · exact h0.1
      · exact hA 1 (by decide)
      · exact hA 2 (by decide)
    · exact h0.2

/-- `B₀` may be joined to the field of `A⁰`. -/
theorem isCollapsedGraph_vertexJoin :
    IsCollapsedGraph failingInteraction segmentData (fun _ : Fin (0 + 1) => true) [letterField 1]
      false (vertexJoin 1) := by
  constructor
  · rintro (⟨v, p⟩ | ⟨b, p⟩) h' e
    · fin_cases v; fin_cases p
      · obtain rfl := Option.some.inj e
        exact ⟨rfl, Or.inr ⟨false, rfl, rfl⟩, fun g g' _ h => nomatch h⟩
      · cases e
      · cases e
    · obtain rfl := Option.some.inj e
      obtain rfl : b = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : p = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) p _
      exact ⟨rfl, Or.inl ⟨false, rfl, rfl⟩, fun g g' h => nomatch h⟩
  · rintro (⟨v, p⟩ | ⟨b, p⟩) e
    · fin_cases v; fin_cases p
      · cases e
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    · cases e

set_option maxHeartbeats 1000000 in
-- unfolding the signs of the concrete subgraph
/-- The face of `B₀ A⁰ A¹` collapsing onto the composite field is not zero. -/
theorem boundaryFaceForm_vertexJoin (v) :
    boundaryFaceForm failingInteraction segmentData [letterField 1] (fun _ : Fin (0 + 1) => true)
      (vertexJoin 1) (interval leftEnd).boundaryOrientation false rightPoint v ≠ 0 := by
  unfold boundaryFaceForm
  erw [if_pos ⟨fun h => h.elim fun _ h' => Sum.inl_ne_inr h', Nat.zero_le _⟩]
  erw [CollapseSanity.formOfValues_zero_apply]
  have hI : ∀ u, ∀ᶠ t in 𝓝[>] (0 : ℝ), boundaryFaceIntegrand failingInteraction segmentData
      [letterField 1] (fun _ : Fin (0 + 1) => true) (vertexJoin 1) rightPoint
        (v : Fin 0 → _) t u = 1 := by
    intro u
    filter_upwards [collapseBulk_lt_one u] with t ht
    unfold boundaryFaceIntegrand
    erw [CollapseSanity.wedgeValue_cons_zero, CollapseSanity.wedgeValue_cons_zero,
        CollapseSanity.wedgeValue_cons_zero,
      CollapseSanity.wedgeValue_nil]
    have hbase : ∀ h : EuclideanSpace ℝ (Fin 0), collapseBase rightPoint h = rightPoint := fun h
        => by
      rw [collapseBase, Subsingleton.elim h 0, add_zero, extChartAt_to_inv]
    show (1 : ℝ) * (Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1)
      (collapseBase rightPoint ((0 : EuclideanSpace ℝ (Fin 0)) + t • u.2 ⟨0, Nat.one_pos⟩) : Ends) *
        (((if segmentPoint (collapseBulk segmentData rightPoint t 0 (boundaryRelative (k' := 0) u
            0)) <
              segmentPoint (endMap (collapseBase rightPoint ((0 : EuclideanSpace ℝ (Fin 0)) +
                t • u.2 ⟨0, Nat.one_pos⟩) : Ends)) then (1 : ℝ) else 0) +
          (0 * segmentPoint (endMap (collapseBase rightPoint ((0 : EuclideanSpace ℝ (Fin 0)) +
                t • u.2 ⟨0, Nat.one_pos⟩) : Ends)) +
            0 * segmentPoint (collapseBulk segmentData rightPoint t 0
              (boundaryRelative (k' := 0) u 0)) + 0)) * 1)) = 1
    erw [hbase]
    have h1 : segmentPoint (endMap (Sum.inr 0 : Ends)) = 1 := rfl
    simp [h1]
    exact ht
  erw [show (∫ u in relativeDomain _, Filter.limUnder _ fun t => boundaryFaceIntegrand
    failingInteraction segmentData [letterField 1] (fun _ : Fin (0 + 1) => true)
      (vertexJoin 1) rightPoint (v : Fin 0 → _) t u) = 1 from by
    rw [show (fun u => Filter.limUnder (𝓝[>] (0 : ℝ)) fun t => boundaryFaceIntegrand
      failingInteraction segmentData [letterField 1] (fun _ : Fin (0 + 1) => true)
      (vertexJoin 1) rightPoint (v : Fin 0 → _) t u) = fun _ => 1 from
      funext fun u => CollapseSanity.limUnder_eq_of_eventually_eq (hI u)]
    rw [MeasureTheory.setIntegral_const]
    erw [CollapseSanity.volume_relativeDomain_zero 1 le_rfl]
    exact one_smul _ _]
  rw [mul_one]
  refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) (pow_ne_zero _ ?_)
  unfold Manifold.frameSign
  split_ifs <;> norm_num

/-- The constant of a collapse is not zero. -/
theorem collapseConstant_ne_zero {k m r : ℕ} (w : ℤˣ) (f : Fin m → Bool × List Bool) (b : Bool)
    (q : ℕ) :
    (((k + 1).factorial : ℂ))⁻¹ * ((w : ℤ) : ℂ) * Complex.I * Complex.I ^ (k + 1) *
      (∏ i, blockConstant 0 (f i).1 (f i).2.length) * ((-1) ^ (0 + 1) * Complex.I) ^ r *
        (blockConstant 0 b q)⁻¹ ≠ 0 := by
  have hb : ∀ b' q', blockConstant 0 b' q' ≠ 0 := fun b' q' => by
    cases b' <;> simp [blockConstant]
  simp [Finset.prod_ne_zero_iff, hb, Nat.factorial_ne_zero]

/-- `A⁰` alone may collapse. -/
theorem isCollapsedGraph_source :
    IsCollapsedGraph failingInteraction segmentData (fun _ : Fin (0 + 1) => false) [] false
      fun _ => none :=
  ⟨fun _ _ e => Option.noConfusion rfl (heq_of_eq e), fun h _ => by
    rcases h with ⟨v, p⟩ | ⟨b, _⟩
    · fin_cases v; fin_cases p; exact ⟨false, rfl⟩
    · exact Fin.elim0 (show Fin 0 from b)⟩

set_option maxHeartbeats 400000 in
-- the sums over the subgraphs are evaluated
/-- `A⁰` alone collapses to its composite field. -/
theorem exists_collapseTerm_nil :
    ∃ (z : ℂ) (e : ℤ), z ≠ 0 ∧ ∀ G : List (segmentData.variables Bool).Point → StateRing,
      collapseTerm failingInteraction segmentData (interval leftEnd).boundaryOrientation 0 G [] =
        constantCoefficient z e * G [letterField 1] := by
  classical
  refine ⟨?z, ?e, ?hz, fun G => ?main⟩
  case main =>
    rw [collapseTerm, Fintype.sum_bool]
    have hA : ∀ (inA : Bool) (g : Finset (Fin ([] : List (segmentData.variables
        Bool).Point).length) →
        StateRing), (∑ A ∈ (Finset.univ : Finset (Fin
          ([] : List (segmentData.variables Bool).Point).length)).powerset.filter (fun A =>
            ∀ a ∈ A, ∃ J, CompositeIndex.block?
              (([] : List (segmentData.variables Bool).Point).get a).1 = some (inA, J)), g A) =
          g ∅ := by
      intro inA g
      refine (Finset.sum_eq_single ∅ (fun A _ hA => absurd
        (Finset.eq_empty_of_forall_notMem fun a _ => a.elim0) hA) fun h => absurd ?_ h)
      simp
    rw [hA true, hA false]
    dsimp only
    have e1 : List.filter (fun x => decide (x ∈ (∅ : Finset (Fin
        ([] : List (segmentData.variables Bool).Point).length)))) (List.finRange _) = [] := rfl
    have e2 : List.filter (fun x => decide (x ∉ (∅ : Finset (Fin
        ([] : List (segmentData.variables Bool).Point).length)))) (List.finRange _) = [] := rfl
    rw [e1, e2, show List.map ([] : List (segmentData.variables Bool).Point).get [] = [] from rfl]
    refine (congrArg₂ (fun a b : StateRing => a + b)
      (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => ?_) ?_).trans (zero_add _)
    · exact absurd (isCollapsedGraph_nil (Finset.mem_filter.1 hP).2).1 Bool.noConfusion
    refine (Finset.sum_eq_single (fun _ => false) (fun τ _ hne =>
      Finset.sum_eq_zero fun P hP => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
    · exact absurd (isCollapsedGraph_nil (Finset.mem_filter.1 hP).2).2.1 hne
    refine (Finset.sum_eq_single (fun _ => none) (fun P hP hne => ?_) fun h => ?_).trans ?_
    · exact absurd (isCollapsedGraph_nil (Finset.mem_filter.1 hP).2).2.2 hne
    · refine absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) h
      exact isCollapsedGraph_source
    refine congrArg₂ (· * ·) (congrArg₂ constantCoefficient ?_ ?_) ?_
    rotate_left 2
    rotate_right 2
    · exact rfl
    · exact rfl
    have key : ∀ {J : List Bool}, J = [false] → ∀ {q : ℕ}, q = 0 →
        ∀ σ : (y : (interval leftEnd).N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ,
          (∀ y ∈ leftEnd, σ y = 0) → (∀ v, σ rightPoint v = 1) →
        collapsedValue segmentData (interval leftEnd).boundaryOrientation false J q σ G [] =
          G [letterField 1] := by
      intro J hJ q hq σ h0 hσ
      subst hJ hq
      have he := eq_endField σ h0
      rw [hσ] at he
      subst he
      rw [collapsedValue, dif_pos (List.cons_ne_nil _ _)]
      erw [dif_pos (endField 1).2]
      rfl
    refine key ?_ ?_ _ ?_ ?_
    · with_unfolding_all rfl
    · with_unfolding_all rfl
    · exact fun y hy => if_neg fun h => h.1 hy
    · exact boundaryFaceForm_letter
  case hz => exact collapseConstant_ne_zero _ _ _ _

/-- Beside the composite field of `A⁰` nothing is seen by the word functional. -/
theorem collapsedValue_beside (inA : Bool) (J : List Bool) {q : ℕ}
    (σ : (y : (interval leftEnd).N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) :
    collapsedValue segmentData (interval leftEnd).boundaryOrientation inA J q σ wordPair
        [letterField 1] =
      0 := by
  rw [collapsedValue, if_pos rfl]
  split_ifs with hJ hσ
  · cases inA <;> cases q <;> rfl
  · rfl
  · refine finsum_eq_zero_of_forall_eq_zero fun y => mul_eq_zero_of_right _ ?_
    exact zero_mul _

set_option maxHeartbeats 1000000 in
-- the sums over the subgraphs are evaluated
/-- The word functional sees the collapse of `B₀ A⁰ A¹` on the field of `A⁰`. -/
theorem coeff_zero_collapseTerm_letter :
    PowerSeries.coeff 0 (collapseTerm failingInteraction segmentData
      (interval leftEnd).boundaryOrientation 0 wordPair [letterField 1]) ≠ 0 := by
  classical
  rw [collapseTerm, Fintype.sum_bool]
  dsimp only
  set z : Fin ([letterField 1] : List (segmentData.variables Bool).Point).length :=
    ⟨0, Nat.one_pos⟩ with hz
  have hzero : ∀ x : Fin ([letterField 1] : List (segmentData.variables Bool).Point).length,
      x = z := fun x => Subsingleton.elim (α := Fin 1) _ _
  have hA : ∀ A : Finset (Fin ([letterField 1] : List (segmentData.variables Bool).Point).length),
      A ≠ {z} → A = ∅ := fun A h => Finset.eq_empty_of_forall_notMem fun x hx => h
      (Finset.eq_singleton_iff_unique_mem.2 ⟨hzero x ▸ hx, fun y _ => hzero y⟩)
  have e1 : List.filter (fun x => decide (x ∈ ({z} : Finset (Fin ([letterField 1] : List
      (segmentData.variables Bool).Point).length)))) (List.finRange _) = [z] := rfl
  have e2 : List.filter (fun x => decide (x ∉ ({z} : Finset (Fin ([letterField 1] : List
      (segmentData.variables Bool).Point).length)))) (List.finRange _) = [] := rfl
  have e4 : List.filter (fun x => decide (x ∉ (∅ : Finset (Fin ([letterField 1] : List
      (segmentData.variables Bool).Point).length)))) (List.finRange _) = [z] := rfl
  refine ne_of_eq_of_ne (congrArg (PowerSeries.coeff 0) (congrArg₂ (fun a b : StateRing => a + b)
    (Finset.sum_eq_zero fun A hA' => ?inTrue)
    (Finset.sum_eq_single {z} (fun A _ hne => ?inFalse) fun h' => absurd ?mem h'))) ?_
  case inTrue =>
    have hA0 : A = ∅ := hA A fun e => by
      obtain ⟨J, hJ⟩ := (Finset.mem_filter.1 hA').2 z (by rw [e]; exact Finset.mem_singleton_self z)
      cases hJ
    subst hA0
    rw [e4]
    exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P _ =>
      mul_eq_zero_of_right _ (collapsedValue_beside _ _ _)
  case inFalse =>
    obtain rfl := hA A hne
    rw [e4]
    exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P _ =>
      mul_eq_zero_of_right _ (collapsedValue_beside _ _ _)
  case mem =>
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), fun x _ => ?_⟩
    rw [hzero x]
    exact ⟨_, rfl⟩
  rw [zero_add, e1, e2, show List.map ([letterField 1] : List (segmentData.variables
      Bool).Point).get
    [z] = [letterField 1] from rfl,
    show List.map ([letterField 1] : List (segmentData.variables Bool).Point).get [] = [] from rfl]
  refine ne_of_eq_of_ne (congrArg (PowerSeries.coeff 0)
    ((Finset.sum_eq_single (fun _ => true) (fun τ _ hne => Finset.sum_eq_zero fun P hP => ?other)
      fun h' => absurd (Finset.mem_univ _) h').trans
    (Finset.sum_eq_single (vertexJoin 1) (fun P hP hne => ?otherP) fun h' => absurd ?memP h'))) ?_
  case other =>
    obtain ⟨rfl, rfl⟩ | ⟨e, -⟩ := isCollapsedGraph_letter 1 (Finset.mem_filter.1 hP).2
    · refine mul_eq_zero_of_right _ ?_
      have key : ∀ {J : List Bool}, J = [false, false] → ∀ (q : ℕ)
          (σ : (y : (interval leftEnd).N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ),
          collapsedValue segmentData (interval leftEnd).boundaryOrientation false J q σ wordPair
              [] = 0 := by
        intro J hJ q σ
        subst hJ
        rw [collapsedValue, dif_pos (List.cons_ne_nil _ _)]
        split_ifs
        · cases q
          · exact zero_mul _
          · rfl
        · rfl
      refine key ?_ _ _
      with_unfolding_all rfl
    · exact absurd e hne
  case otherP =>
    obtain ⟨h', -⟩ | ⟨-, e⟩ := isCollapsedGraph_letter 1 (Finset.mem_filter.1 hP).2
    · exact absurd (congrFun h' 0) (Bool.noConfusion : true ≠ false)
    · exact absurd (eq_of_heq e) hne
  case memP =>
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, isCollapsedGraph_vertexJoin⟩
  rw [coeff_zero_constantCoefficient_mul]
  refine mul_ne_zero (hbarMonomial_ne_zero (collapseConstant_ne_zero _ _ _ _) _) ?_
  have key : ∀ {J : List Bool}, J = [false, true] → ∀ {q : ℕ}, q = 0 →
      ∀ σ : (y : (interval leftEnd).N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ,
        (∀ y ∈ leftEnd, σ y = 0) → (∀ v, σ rightPoint v ≠ 0) →
      PowerSeries.coeff 0 (collapsedValue segmentData (interval leftEnd).boundaryOrientation false J
        q σ wordPair []) ≠ 0 := by
    intro J hJ q hq σ h0 hσ
    subst hJ hq
    obtain ⟨w, hw0, rfl⟩ : ∃ w : ℝ, w ≠ 0 ∧ σ = (endField w).1 :=
      ⟨_, hσ ![], eq_endField σ h0⟩
    rw [collapsedValue, dif_pos (List.cons_ne_nil _ _)]
    erw [dif_pos (endField w).2]
    show PowerSeries.coeff 0 (1 * algebraMap ℝ StateRing w) ≠ 0
    rw [one_mul]
    intro h
    refine hw0 ((map_eq_zero_iff (algebraMap ℝ (LaurentPolynomial ℂ)) ?_).1 ?_)
    · exact (algebraMap ℝ (LaurentPolynomial ℂ)).injective
    · simpa [PowerSeries.algebraMap_apply] using h
  refine key ?_ ?_ _ ?_ ?_
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · exact fun y hy => if_neg fun h => h.1 hy
  · exact boundaryFaceForm_vertexJoin

/-- **Non-example:** where the classical master equation fails, the boundary operator does not
square to zero. -/
theorem not_boundaryOperatorSquaresToZero_failing :
    ¬ BoundaryOperatorSquaresToZero failingInteraction segmentBases := by
  intro h
  have h0 := congrArg (fun F => PowerSeries.coeff 2 (F []))
    (h wordPair wordPair_mem wordPair_wordSymmetric)
  obtain ⟨z, e, hz, hnil⟩ := exists_collapseTerm_nil
  have hR : ∀ l, boundaryDeRhamOperator segmentData wordPair l = 0 := by
    intro l
    refine mul_eq_zero_of_right _ ?_
    suffices hd : ∀ (pre : List (segmentData.variables Bool).Point) (x : (segmentData.variables
        Bool).Point)
        (post : List (segmentData.variables Bool).Point),
        ((boundaryDifferential segmentData x).map fun y => wordPair (pre ++ y :: post)).sum = 0 by
      have : ∀ l pre, boundaryDeRhamAux segmentData wordPair pre l = 0 := by
        intro l
        induction l with
        | nil => exact fun _ => rfl
        | cons x l ih => exact fun pre => by rw [boundaryDeRhamAux, hd, mul_zero, zero_add, ih]
      exact this l []
    rintro pre ⟨(r | ⟨inA, I, q⟩), α⟩ post
    · rfl
    · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩ <;> cases inA <;>
        simp [boundaryDifferential, wordPair]
  have hF1 : ∀ l, PowerSeries.coeff 0
      (boundaryOperator failingInteraction segmentData (interval leftEnd).boundaryOrientation
          wordPair l)
        = 0 := fun l => by
    simp only [boundaryOperator, Pi.add_apply, hR, zero_add, coeff_zero_perturbative]
  have hlast : PowerSeries.coeff 0 (collapseTerm failingInteraction segmentData
      (interval leftEnd).boundaryOrientation 1
      (boundaryOperator failingInteraction segmentData (interval leftEnd).boundaryOrientation
          wordPair) [])
        = 0 := by
    classical
    simp only [collapseTerm, map_sum]
    refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero
      fun τ _ => Finset.sum_eq_zero fun P _ => ?_
    rw [coeff_zero_constantCoefficient_mul, collapsedValue]
    split_ifs with hJ hσ
    · simp only [hF1, mul_zero]
    · simp only [map_zero, mul_zero]
    · let _ : Fintype (interval leftEnd).N :=
        @Fintype.ofFinite _ (inferInstanceAs (Finite Ends))
      refine mul_eq_zero_of_right _ ?_
      rw [finsum_eq_sum_of_fintype, map_sum]
      simp only [hF1, coeff_zero_constantCoefficient_mul, mul_zero, Finset.sum_const_zero]
    · exact absurd rfl (by assumption : ¬(0 : ℕ) = 0)
  have hout : boundaryDeRhamOperator segmentData
      (boundaryOperator failingInteraction segmentData (interval leftEnd).boundaryOrientation
          wordPair)
        [] = 0 := mul_zero _
  have hkey : PowerSeries.coeff 2
      (boundaryOperator failingInteraction segmentData (interval leftEnd).boundaryOrientation
        (boundaryOperator failingInteraction segmentData (interval leftEnd).boundaryOrientation
            wordPair) [])
      = hbarMonomial z e * PowerSeries.coeff 0 (collapseTerm failingInteraction segmentData
          (interval leftEnd).boundaryOrientation 0 wordPair [letterField 1]) := by
    rw [boundaryOperator, Pi.add_apply, hout, zero_add, perturbativeBoundaryOperator,
      PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_range_one,
      show 2 - (1 + 1) = 0 from rfl, show 2 - (0 + 1) = 1 from rfl, hlast, add_zero, hnil,
      constantCoefficient, PowerSeries.coeff_C_mul]
    simp only [boundaryOperator, Pi.add_apply, hR, zero_add, perturbativeBoundaryOperator,
      PowerSeries.coeff_mk, Finset.sum_range_one]
  exact mul_ne_zero (hbarMonomial_ne_zero hz e) coeff_zero_collapseTerm_letter
    (hkey.symm.trans (h0.trans (map_zero _)))

end Square

/-! ### Glued states -/

section Glued

/-- **A glued state is a multiple of the residual pushforward of the pairing.** -/
theorem exists_isResidualPushforward {n : ℕ} {ι : Type} [Fintype ι]
    {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {gf₁ : GaugeFixing P₁}
    {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
    {c : ResidualBases gf} {Ψ₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {Ψ₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsGluedFeynmanState G c₁ c₂ c Ψ₁ Ψ₂ Ψ) :
    ∃ F Ψ₀ e z, IsCompositeSeamPairing G Ψ₁ Ψ₂ F ∧ IsResidualPushforward G c₁ c₂ c F Ψ₀ ∧
      Ψ = constantCoefficient z e • Ψ₀ := by
  obtain ⟨b₁, b₂, b, Φ, h₁, h₂, h₀, hΦ, F, Ψ₀, e, z, hF, hI, rfl⟩ := h
  exact ⟨F, Ψ₀, e, z, hF,
    FieldTheoryResults.BVBFV.FibreIntegralSanity.isResidualPushforward_of_isFibreIntegral G h₁ h₂ h₀ hΦ hI,
    rfl⟩

open Manifold IntervalModel Manifold.IntervalForms SeamPairingSanity BoundaryGluingSanity
open IntervalPropagator (mixedGauge subsingleton_left)

/-- The glued segment has no classes. -/
theorem subsingleton_glued (k : ℕ) :
    Subsingleton ((interval (gluedPart seg seg)).cohomologyA k) ∧
      Subsingleton ((interval (gluedPart seg seg)).cohomologyB k) := by
  have h0 : (gluedPart seg seg : Set Ends).Nonempty := ⟨_, mem_glued 0⟩
  have h1 : (gluedPart seg seg : Set Ends) ≠ univ := fun h => not_mem_glued 0 (h ▸ mem_univ _)
  have h3 : (gluedPart seg seg : Set Ends)ᶜ ≠ univ := fun h => h0.ne_empty (compl_univ_iff.1 h)
  rcases k with _ | _ | k
  · exact ⟨subsingleton_cohomology_zero h0, subsingleton_cohomology_zero (nonempty_compl.2 h1)⟩
  · exact ⟨subsingleton_cohomology_one h1, subsingleton_cohomology_one h3⟩
  · exact ⟨subsingleton_cohomology_of_two_le (Nat.le_add_left 2 k),
      subsingleton_cohomology_of_two_le (Nat.le_add_left 2 k)⟩

/-- The gauge fixing of the glued segment: the propagator `H (x - y)`. -/
def gluedGauge : GaugeFixing (interval (gluedPart seg seg)) where
  repA _ := 0
  classA_repA p x := @Subsingleton.elim _ (subsingleton_glued p).1 _ _
  repB _ := 0
  classB_repB p x := @Subsingleton.elim _ (subsingleton_glued p).2 _ _
  propagator := IntervalPropagator.kernel (gluedPart seg seg) 0 0 0
  isPropagator := by
    refine IntervalPropagator.isPropagator_kernel 0 0 0 _ _ (fun z hz y hy => ?_)
      (fun z hz x hx => ?_) ?_
    · rcases z with z | z
      · simp [stepAffine, endMap, not_lt.2 y.2.1]
      · exact absurd hz (not_mem_glued z)
    · rcases z with z | z
      · exact absurd (mem_glued z) hz
      · simp [stepAffine, endMap, not_lt.2 x.2.2]
    · refine ⟨fun _ => 0,
        fun p => have := (subsingleton_glued (p : ℕ)).1; Basis.empty _,
        fun p => have := (subsingleton_glued (0 + 1 - (p : ℕ))).2; Basis.empty _,
        fun p i => i.elim0, fun x w _ => ?_⟩
      simp

/-- Its empty bases. -/
def gluedBases : ResidualBases gluedGauge where
  rank _ := 0
  basisA p := have := (subsingleton_glued (p : ℕ)).1; Basis.empty _
  basisB p := have := (subsingleton_glued (0 + 1 - (p : ℕ))).2; Basis.empty _
  duality _ i := i.elim0

instance : IsEmpty gluedBases.gaugeData.Res := ⟨fun r => Fin.elim0 r.2⟩

instance : IsEmpty bases.gaugeData.Res := ⟨fun r => Fin.elim0 r.2⟩

/-- The zero map identifies the fields of the segments, which have none. -/
theorem isCompatibleIdentification_segments
    {b₁ b₂ : ∀ g h, ResidualFields (interval seg) g →ₗ[ℝ] ResidualFields (interval seg) h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields (interval (gluedPart seg seg)) g →ₗ[ℝ]
      ResidualFields (interval (gluedPart seg seg)) h →ₗ[ℝ] ℝ} :
    IsCompatibleIdentification segGluing b₁ b₂ b fun _ => 0 := by
  have hv : ∀ g (v : ResidualFields (interval (gluedPart seg seg)) g), v = 0 := fun g v =>
    Prod.ext (funext fun p => @Subsingleton.elim _ (subsingleton_glued _).1 _ _)
      (funext fun q => @Subsingleton.elim _ (subsingleton_glued _).2 _ _)
  refine ⟨fun g h v w => by rw [hv g v]; simp, fun g v _ => ⟨rfl, rfl⟩,
    fun g v _ => ⟨rfl, rfl⟩, fun p α α₁ _ => ⟨@Subsingleton.elim _ (subsingleton_left p).1 _ _,
      fun _ => ⟨0, 0, ?_, ?_, @Subsingleton.elim _ (subsingleton_left p).1 _ _,
        @Subsingleton.elim _ (subsingleton_glued p).1 _ _⟩⟩,
    fun q β β₂ _ => ⟨@Subsingleton.elim _ (subsingleton_left q).2 _ _, fun _ => ⟨0, 0, ?_, ?_,
      @Subsingleton.elim _ (subsingleton_left q).2 _ _,
      @Subsingleton.elim _ (subsingleton_glued q).2 _ _⟩⟩⟩
  all_goals first
    | exact Manifold.pullback_zero _
    | exact (Manifold.pullback_zero _).symm

/-- **Example:** the constants of two segments glue to the constant one. -/
theorem isGluedFeynmanState_segments :
    IsGluedFeynmanState segGluing bases bases gluedBases (ι := Unit) one one one := by
  obtain ⟨b₁, hb₁, -⟩ := exists_unique_isResidualPairing (interval seg)
  obtain ⟨b, hb, -⟩ := exists_unique_isResidualPairing (interval (gluedPart seg seg))
  let σ : (Bool × Unit × gluedBases.gaugeData.Res) ⊕ Fin 0 ⊕ Fin 0 ≃
      Bool × Unit × (bases.gaugeData.Res ⊕ bases.gaugeData.Res) := Equiv.equivOfIsEmpty _ _
  refine ⟨b₁, b₁, b, _, hb₁, hb₁, hb, isCompatibleIdentification_segments, one, one, 0, 1,
    isCompositeSeamPairing_one, ?_, ?_⟩
  · refine ⟨_, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, σ,
      Matrix.of fun i => i.elim0, one, rfl, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
      Subsingleton.elim _ _, fun x => isEmptyElim x, by simp [Fintype.card_eq_zero],
      fun r => r.elim0, by simp [Matrix.det_isEmpty], one_mem, fun r => r.elim0, ?_,
      ResidualPushforwardSanity.isSeriesExpectation_one _ _ _, ?_⟩
    · rw [FieldTheoryResults.BVBFV.IntervalWitness.seriesQuadratic_noLines,
        FieldTheoryResults.BVBFV.IntervalWitness.exp_zero, one_mul',
        FieldTheoryResults.BVBFV.IntervalWitness.comap_one]
    · simp [FieldTheoryResults.BVBFV.gaussianFactor, gaussianNormalisation, FieldTheoryResults.BVBFV.frameBerezinian,
        Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly,
        Matrix.det_isEmpty]
  · simp [constantCoefficient, hbarMonomial]

/-- Without residual coordinates the fibre integral keeps the constant term and has factor one. -/
theorem fibreIntegral_nil {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] {aPart : Set N}
    {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] [IsEmpty ρ] [IsEmpty ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ}
    {M : Bool × Unit × ρ' → Bool × Unit × ρ → ℝ}
    {F : List (compositeSpace 0 N Unit ρ aPart deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace 0 N Unit ρ' aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, FieldTheoryResults.BVBFV.IsFibreIntegral 0 aPart deg deg' M L F Ψ₀ κ) :
    κ = 1 ∧ Ψ₀ [] = F [] := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, hF, hexp, rfl⟩ := h
  obtain rfl : m = 0 := by
    rcases m with _ | m
    · rfl
    · exact isEmptyElim (σ (Sum.inr (Sum.inl 0))).2.2
  refine ⟨by simp [FieldTheoryResults.BVBFV.gaussianFactor, FieldTheoryResults.BVBFV.frameBerezinian,
    gaussianNormalisation, Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly,
    Matrix.det_isEmpty, HahnSeries.single_zero_one], PowerSeries.ext fun K => ?_⟩
  have hg : g [] = F [] := by
    have e := congrFun hF []
    rw [FieldTheoryResults.BVBFV.IntervalWitness.seriesQuadratic_noLines,
      FieldTheoryResults.BVBFV.IntervalWitness.exp_zero, one_mul'] at e
    exact e.symm.trans (comap_nil _ F)
  rw [(hexp [] K).2, finsum_eq_single _ 0 fun j hj => ?_]
  · simp [hg, hbarMonomial]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [Function.iterate_succ_apply', seriesContraction]

/-- **A glued state of the constants of two segments starts with one.** -/
theorem isGluedFeynmanState_segments_nil
    {Ψ : List (gluedBases.gaugeData.variables Unit).Point → StateRing}
    (h : IsGluedFeynmanState segGluing bases bases gluedBases one one Ψ) : Ψ [] = 1 := by
  obtain ⟨b₁, b₂, b, Φ, -, -, -, -, F, Ψ₀, e, z, hF, hI, rfl⟩ := h
  have hF1 : F [] = 1 := by
    obtain ⟨-, r₁, r₂, -, hl⟩ := hF
    obtain ⟨w, hw, -, hsum⟩ := hl []
    have h1 := isCompositeSeamContraction_one_unique
      (hw ([], [], 1) (by simp [splits]) ⟨by simp, by simp⟩)
    simpa [splits, h1] using hsum
  obtain ⟨hκ, h0⟩ := fibreIntegral_nil hI
  obtain ⟨he, hz⟩ : e = 0 ∧ z = 1 := by
    have h1 := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) hκ
    by_cases he : e = 0
    · subst he
      exact ⟨rfl, by simpa [HahnSeries.coeff_one] using h1⟩
    · simp [HahnSeries.coeff_one, HahnSeries.coeff_single_of_ne (Ne.symm he)] at h1
  subst he hz
  rw [Pi.smul_apply, smul_eq_mul]
  exact (congrArg (_ * ·) (h0.trans hF1)).trans (by simp [constantCoefficient, hbarMonomial])

/-- **Non-example:** zero is no glued state of the constants. -/
theorem not_isGluedFeynmanState_zero :
    ¬ IsGluedFeynmanState segGluing bases bases gluedBases (ι := Unit) one one 0 := fun h =>
  zero_ne_one (α := StateRing) (isGluedFeynmanState_segments_nil h)

end Glued

section ComplementPair

open SegmentGluing IntervalModel

/-- **Where the constants of the pieces are two odd lines of the complement, the Gaussian factor
takes away the power of `ħ` of the average**: with one vertex, the term of a glued state free of
`ħ` is the product of the constants up to a sign. -/
theorem isGluedFeynmanState_complement_pair {gf : GaugeFixing (interval (gluedPart ∅ Set.univ))}
    (c : ResidualBases gf) {Ψ : List (c.gaugeData.variables Unit).Point → StateRing}
    (h : IsGluedFeynmanState ComplementPair.gluing ComplementPair.left ComplementPair.right c
      ComplementPair.leftValue ComplementPair.rightValue Ψ) :
    ((PowerSeries.coeff 1 (Ψ [])).coeff 0) ^ 2 = 1 := by
  obtain ⟨b₁, b₂, b, Φ, -, -, -, -, F, Ψ₀, e, z, hF, hI, rfl⟩ := h
  obtain ⟨z', hz', hκ, h1, -⟩ := ComplementPair.value_of_isFibreIntegral c hF hI
  have hz : z ≠ 0 := fun hz => by
    rw [hz, map_zero, eq_comm, HahnSeries.single_eq_zero_iff] at hκ
    exact hz' hκ
  obtain rfl : e = -1 := by
    by_contra he
    have := congrArg (fun s : LaurentSeries ℂ => s.coeff e) hκ
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne he] at this
    exact hz this
  obtain rfl : z = z' := HahnSeries.single_injective _ hκ
  rw [Pi.smul_apply, smul_eq_mul, constantCoefficient, PowerSeries.coeff_C_mul, hbarMonomial,
    ← LaurentPolynomial.single_eq_C_mul_T, show (0 : ℤ) = -1 + 1 from rfl,
    AddMonoidAlgebra.coeff_single_mul_add]
  exact h1

/-- There is such a glued state. -/
theorem exists_isGluedFeynmanState_complement_pair :
    ∃ (gf : GaugeFixing (interval (gluedPart ∅ Set.univ))) (c : ResidualBases gf)
      (Ψ : List (c.gaugeData.variables Unit).Point → StateRing),
      IsGluedFeynmanState ComplementPair.gluing ComplementPair.left ComplementPair.right c
        ComplementPair.leftValue ComplementPair.rightValue Ψ := by
  obtain ⟨gf, c, b₁, b₂, b, Φ, h₁, h₂, h₃, h₄, F, Ψ₀, z, hF, h, -⟩ := ComplementPair.exists_value
  exact ⟨gf, c, _, b₁, b₂, b, Φ, h₁, h₂, h₃, h₄, F, Ψ₀, -1, z, hF, h, rfl⟩

end ComplementPair

section CarriedField

open SegmentGluing IntervalModel
open IntervalPropagator (leftEnd)

/-- **The field of the first piece is carried to the whole**: where the constant on the whole is
`t` times one, the coordinate of the first piece glues to `t` times the Gaussian factor `|t|⁻¹`. -/
theorem isGluedFeynmanState_carried_field {gf : GaugeFixing (interval (gluedPart ∅ leftEnd))}
    (c : ResidualBases gf) {j : Fin (c.rank 0)} {t : ℝ}
    (ht : c.basisA 0 j = t • CarriedField.wholeOne)
    {Ψ : List (c.gaugeData.variables Unit).Point → StateRing}
    (h : IsGluedFeynmanState CarriedField.gluing CarriedField.left CarriedField.right c
      CarriedField.coordinateValue one Ψ) :
    Ψ [⟨Sum.inl (true, (), ⟨0, j⟩), (1 : ℝ)⟩] =
      constantCoefficient ((|t|⁻¹ * t : ℝ) : ℂ) 0 := by
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, F, Ψ₀, e, z, hF, hI, rfl⟩ := h
  obtain ⟨hκ, hv⟩ := CarriedField.value_of_isFibreIntegral c
    (CarriedField.matrix_entries c ht hb₁ hb₂ hb hΦ) hF hI
  have hz : z ≠ 0 := fun hz => by
    rw [hz, map_zero, eq_comm, HahnSeries.single_eq_zero_iff] at hκ
    simp [CarriedField.scale_ne_zero c ht] at hκ
  obtain rfl : e = 0 := by
    by_contra he
    have := congrArg (fun s : LaurentSeries ℂ => s.coeff e) hκ
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne he] at this
    exact hz this
  obtain rfl : z = ((|t|⁻¹ : ℝ) : ℂ) := HahnSeries.single_injective _ hκ
  show constantCoefficient _ 0 * Ψ₀ [_] = _
  rw [hv]
  refine PowerSeries.ext fun K => ?_
  rw [constantCoefficient, PowerSeries.coeff_C_mul, constantCoefficient, PowerSeries.coeff_C,
    Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_smul, PowerSeries.coeff_one]
  split_ifs
  · rw [hbarMonomial, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, mul_smul_comm, mul_one, AddMonoidAlgebra.smul_single]
    congr 1
    rw [Complex.real_smul]
    push_cast
    ring
  · simp

/-- Such glued states exist, in every bases of the whole. -/
theorem exists_isGluedFeynmanState_carried_field
    {gf : GaugeFixing (interval (gluedPart ∅ leftEnd))} (c : ResidualBases gf) :
    ∃ (j : Fin (c.rank 0)) (t : ℝ) (Ψ : List (c.gaugeData.variables Unit).Point → StateRing),
      c.basisA 0 j = t • CarriedField.wholeOne ∧
      IsGluedFeynmanState CarriedField.gluing CarriedField.left CarriedField.right c
        CarriedField.coordinateValue one Ψ := by
  obtain ⟨j, -⟩ := CarriedField.exists_coordinate c
  obtain ⟨t, ht⟩ := CarriedField.bijective_smul_wholeOne.2 (c.basisA 0 j)
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, -⟩ := GluedState.exists_frame CarriedField.gluing
    CarriedField.left CarriedField.right c (ι := Unit)
  obtain ⟨F, Ψ₀, z, hF, hI⟩ := CarriedField.exists_isFibreIntegral c
    (CarriedField.matrix_entries c ht.symm hb₁ hb₂ hb hΦ) (CarriedField.scale_ne_zero c ht.symm)
    fun inA x y => CarriedField.matrix_off c inA x y
  exact ⟨j, t, _, ht.symm, b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, F, Ψ₀, 0, z, hF, hI, rfl⟩

end CarriedField

section Beside

open IntervalModel EmptyModel
open FieldTheoryResults.BVBFV FieldTheoryResults.BVBFV.EmptyPieceModel FieldTheoryResults.BVBFV.UnionModel
open FieldTheoryResults.BVBFV.EmptyStateModel (seamPairing_nil pieceMap)
open FieldTheoryResults.BVBFV.IntervalWitness (bases)

/-- The one residual coordinate of the interval in the basis of `a`. -/
abbrev coordinate (a : ℝˣ) : (bases a).gaugeData.Res :=
  ⟨(0 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩

instance subsingleton_res (a : ℝˣ) : Subsingleton (bases a).gaugeData.Res :=
  ⟨fun x y => by
    rcases x with ⟨p, i⟩
    rcases y with ⟨q, j⟩
    fin_cases p <;> fin_cases q
    · exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin 1) i j)
    all_goals first
      | exact (show Fin 0 from i).elim0
      | exact (show Fin 0 from j).elim0⟩

instance subsingleton_pieces :
    Subsingleton (emptyBases.gaugeData.Res ⊕ (bases 1).gaugeData.Res) :=
  ⟨fun x y => match x, y with
    | .inl x, _ => Fin.elim0 x.2
    | _, .inl y => Fin.elim0 y.2
    | .inr x, .inr y => congrArg Sum.inr (Subsingleton.elim x y)⟩

/-- The coordinate of a scaled basis vector in another scaled basis. -/
theorem repr_scaled {κ E : Type*} [AddCommGroup E] [Module ℝ E] (v : Basis κ ℝ E) (u w : κ → ℝˣ)
    (j : κ) : (v.unitsSMul u).repr (v.unitsSMul w j) j = ((u j)⁻¹ : ℝˣ) * (w j : ℝ) := by
  rw [Basis.repr_unitsSMul, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def, map_smul,
    Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]

/-- **Nothing beside the interval: in the coordinate of `a` the Gaussian factor `|a|⁻¹` multiplies
the constant term.** -/
theorem isGluedFeynmanState_beside_nil (a : ℝˣ)
    {Ψ₂ : List ((bases 1).gaugeData.variables Unit).Point → StateRing}
    {Ψ : List ((bases a).gaugeData.variables Unit).Point → StateRing}
    (h : IsGluedFeynmanState (emptyGluing (interval ∅)) emptyBases (bases 1) (bases a)
      one Ψ₂ Ψ) :
    Ψ [] = constantCoefficient (((|(a : ℝ)|⁻¹ : ℝ)) : ℂ) 0 * Ψ₂ [] := by
  obtain ⟨b₁, b₂, b, Φ, -, -, -, hΦ, F, Ψ₀, e, z, hF, hI, rfl⟩ := h
  obtain ⟨hκ, h0⟩ := fibreIntegral_unit_nil (r := (a : ℝ)) (Sum.inr (coordinate 1)) (coordinate a)
    rfl rfl (fun inA => (identificationMatrix_union_repr (bases a) hΦ emptyBases (bases 1) inA 0
      _ _).trans (by
        cases inA
        · show ((bases 1).basisB 0).repr ((bases a).basisB 0 _) _ = _
          refine (repr_scaled _ _ _ _).trans ?_
          simp
        · show ((bases 1).basisA 0).repr ((bases a).basisA 0 _) _ = _
          refine (repr_scaled _ _ _ _).trans ?_
          simp)) hI
  have hz : z ≠ 0 := fun hz => by
    rw [hz, map_zero, eq_comm, HahnSeries.single_eq_zero_iff] at hκ
    simp at hκ
  have h1 := congrArg (fun s : LaurentSeries ℂ => s.coeff e) hκ
  rw [HahnSeries.coeff_single_same] at h1
  have he : e = 0 := by
    by_contra hee
    exact hz (h1.trans (HahnSeries.coeff_single_of_ne hee))
  subst he
  rw [HahnSeries.coeff_single_same] at h1
  rw [Pi.smul_apply, smul_eq_mul, h1]
  exact congrArg (_ * ·) (h0.trans ((seamPairing_nil hF).trans (one_mul _)))

/-- **Example:** a functional on the interval beside nothing glues to a state in the coordinate
of `a`, through an integral over the residual fields of both pieces. -/
theorem exists_isGluedFeynmanState_beside (a : ℝˣ)
    {Ψ₂ : List ((bases 1).gaugeData.variables Unit).Point → StateRing}
    (hΨ₂ : Ψ₂ ∈ formalFunctionals _ StateRing) :
    ∃ Ψ : List ((bases a).gaugeData.variables Unit).Point → StateRing,
      IsGluedFeynmanState (emptyGluing (interval ∅)) emptyBases (bases 1) (bases a) one Ψ₂ Ψ := by
  obtain ⟨b, hb, -⟩ := exists_unique_isResidualPairing (interval ∅)
  have : Unique (emptyBases.gaugeData.Res ⊕ (bases 1).gaugeData.Res) :=
    uniqueOfSubsingleton (Sum.inr (coordinate 1))
  have : Unique (bases a).gaugeData.Res := uniqueOfSubsingleton (coordinate a)
  refine ⟨_, 0, b, b, _, isResidualPairing_empty, hb, hb, isCompatibleIdentification_union _,
    comap (pieceMap (bases 1)) Ψ₂, _, 0, _,
    EmptyStateModel.isCompositeSeamPairing_pieceMap _ hΨ₂,
    isFibreIntegral_scaled (r := (a : ℝ)) ?_ ?_ a.ne_zero (fun inA => ?_) (fun inA => ?_)
      (comap_mem _ hΨ₂), rfl⟩
  · exact (congrArg _ (Subsingleton.elim _ (Sum.inr (coordinate 1)))).trans rfl
  · exact (congrArg _ (Subsingleton.elim _ (coordinate a))).trans rfl
  · refine (congrArg₂ (fun t s => identificationMatrix emptyBases (bases 1) (bases a) Unit
      (unionMap (interval ∅)) (inA, (), t) (inA, (), s)) (Subsingleton.elim _ (coordinate a))
      (Subsingleton.elim _ (Sum.inr (coordinate 1)))).trans ?_
    refine (identificationMatrix_union_repr (bases a) (isCompatibleIdentification_union (b := b) _)
      emptyBases (bases 1) inA 0 _ _).trans ?_
    cases inA
    · show ((bases 1).basisB 0).repr ((bases a).basisB 0 _) _ = _
      refine (repr_scaled _ _ _ _).trans ?_
      simp
    · show ((bases 1).basisA 0).repr ((bases a).basisA 0 _) _ = _
      refine (repr_scaled _ _ _ _).trans ?_
      simp
  · cases inA <;> rfl

end Beside

/-! ### States with the vertex variable set to one -/

section AtOne

open FieldTheoryResults.BVBFV (IsValueAtOne)

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Setting the vertex variable to one commutes with a constant `z ħᵉ`. -/
theorem isValueAtOne_smul {W : GradedSpace.{0}} {F : List W.Point → StateRing}
    {f : List W.Point → LaurentSeries ℂ} (hf : IsValueAtOne F f) (z : ℂ) (e : ℤ) :
    IsValueAtOne (constantCoefficient z e • F) (HahnSeries.single e z • f) := by
  intro l e'
  have hK : ∀ K, (PowerSeries.coeff K ((constantCoefficient z e • F) l)).coeff e' =
      z * (PowerSeries.coeff K (F l)).coeff (e' - e) := fun K => by
    simp only [Pi.smul_apply, smul_eq_mul, constantCoefficient, PowerSeries.coeff_C_mul,
      hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
    rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]
  refine ⟨(hf l (e' - e)).1.subset fun K hK' h => hK' (by rw [hK, h, mul_zero]), ?_⟩
  simp only [hK, ← mul_finsum]
  · rw [Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_single_mul, (hf l (e' - e)).2]

/-- **At one it is the state on the residual fields of the bases.** -/
theorem exists_isNormalisedState {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) (V : Interaction n P.M ι)
    {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsNormalisedFeynmanState V c c Ψ)
    (hm : feynmanState V c.gaugeData P.orientation P.boundaryOrientation ∈
      formalFunctionals (c.gaugeData.variables ι) StateRing) :
    ∃ (e : ℤ) (z : ℂ), ∀ f,
      IsValueAtOne (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) f →
      IsValueAtOne Ψ (HahnSeries.single e z • f) ∧
        FieldTheoryResults.BVBFV.IsNormalisedState V (FieldTheoryResults.BVBFV.ResidualSpace.ofBases c)
          (HahnSeries.single e z • f) := by
  obtain ⟨e, z, hκ, rfl⟩ := eq_smul_feynmanState h hm
  refine ⟨e, z, fun f hf => ⟨isValueAtOne_smul hf z e, HahnSeries.single e z, f,
    (FieldTheoryResults.BVBFV.FibreIntegralSanity.isTorsionFactor_ofBases c ι _).2 hκ, ?_, rfl⟩⟩
  rwa [FieldTheoryResults.BVBFV.ResidualSpaceSanity.state_ofBases]

/-- **The glued state of residual spaces is the value at one of a glued state.** -/
theorem exists_isGluedFeynmanState_of_isGluedNormalisedState
    (V : ∀ P : PolarisedManifold n, Interaction n P.M ι) {P₁ P₂ P : PolarisedManifold n}
    (G : BoundaryGluing P₁ P₂ P) (W₁ : FieldTheoryResults.BVBFV.ResidualSpace P₁)
    (W₂ : FieldTheoryResults.BVBFV.ResidualSpace P₂) {gf : GaugeFixing P} (c : ResidualBases gf)
    {φ : List (compositeSpace n P.N ι c.gaugeData.Res P.aPart c.gaugeData.deg).Point →
      LaurentSeries ℂ}
    (h : FieldTheoryResults.BVBFV.IsGluedNormalisedState V G W₁ W₂ c φ) :
    ∃ (gf₁ : GaugeFixing P₁) (gf₂ : GaugeFixing P₂) (c₁ : ResidualBases gf₁)
      (c₂ : ResidualBases gf₂) (Ψ₁ : List (c₁.gaugeData.variables ι).Point → StateRing)
      (Ψ₂ : List (c₂.gaugeData.variables ι).Point → StateRing)
      (Ψ : List (c.gaugeData.variables ι).Point → StateRing) (κ : LaurentSeries ℂ)
      (f : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ),
      IsGluedFeynmanState G c₁ c₂ c Ψ₁ Ψ₂ Ψ ∧ IsValueAtOne Ψ f ∧ φ = κ • f := by
  obtain ⟨gf₁, gf₂, c₁, c₂, M₁, M₂, -, -, b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, κ₁, κ₂, ε₁, ε₂, κ₀,
    Ψ₁, Ψ₂, F, Ψ₀, f, -, -, -, -, hF, hI, hf, rfl⟩ := h
  obtain ⟨e, z, rfl⟩ : ∃ (e : ℤ) (z : ℂ), κ₀ = HahnSeries.single e z := by
    obtain ⟨_, m, de, e', f', σ, q, g, -, -, -, -, -, -, -, -, -, -, -, -, -, hκ⟩ := hI
    exact ⟨_, _, hκ⟩
  refine ⟨gf₁, gf₂, c₁, c₂, Ψ₁, Ψ₂, constantCoefficient z e • Ψ₀, κ₁ * ε₁ * (κ₂ * ε₂),
    HahnSeries.single e z • f, ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, F, Ψ₀, e, z, hF, hI, rfl⟩,
    isValueAtOne_smul hf z e, ?_⟩
  rw [smul_smul]

end AtOne

/-! ### Short loops -/

section ShortLoops

open FieldTheoryResults.BVBFV

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Short loops have to contribute zero on every manifold.**  Split Chern–Simons theory of the two
by two matrices has a gauge fixing on some manifold for which short loops and hidden faces
contribute zero, while the state does not solve the master equation. -/
theorem exists_shortLoops_masterOperator_ne_zero :
    ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (e : Basis (Fin 2 ⊕ Fin 2) ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (hB : B.lieInvariant (Matrix (Fin 2) (Fin 2) ℝ))
      (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0)
      (M : PolarisedManifold 2) (g : GaugeFixing M) (c : ResidualBases g),
      let V := BFLikeTheory.splitChernSimons M.M B e hB he
      let W := ResidualSpace.ofBases c
      IsSymmetricUpToSmooth g.propagator ∧
        (∀ w x, V.loopCoefficient w x ![] • W.shortLoopDifferential x = 0) ∧
        (∀ (j : ℕ) E w place x q (v : Fin q → _), 0 < j →
          W.bulkFace (j := j) V E w place x v = 0) ∧
        ∃ Ψ : List (W.fields (Fin 2)).Point → StateRing, W.IsState V Ψ ∧
          W.masterOperator V Ψ ≠ 0 :=
  ⟨_, _, _, _, _, TwoVertexThree.exists_masterOperator_ne_zero⟩

end ShortLoops

end QuantisationTheory.BVBFV.InteractingTheorySanity

end
