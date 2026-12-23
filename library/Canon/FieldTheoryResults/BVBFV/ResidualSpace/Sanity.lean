import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.FieldTheory.BVBFV.Models.Disc.GaugeFixing
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalBases
import Canon.Lemmas.FieldTheory.BVBFV.MixedPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheory.BVBFV.TorusBases
import Canon.FieldTheory.BVBFV.FeynmanState.Sanity
import Canon.Lemmas.QuantisationTheory.BVBFV.CohomologicalFields
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.ActionSign
import Canon.Lemmas.QuantisationTheory.BVBFV.DualComplex
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Forms
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleMasterEquation

/-!
# Tests for spaces of residual fields

* the mixed interval, which has no cohomology, has the space `t ↦ dt` with differential one
  and propagator `H (x - y) - 2 x (1 - y)`;
* a manifold with a non-zero class, as the free interval, has no space without coordinates;
* with zero differential the forms are closed and every class is that of exactly one combination;
* the cohomological space has the forms and the Feynman series of the gauge fixing, and the
  integrals against its `B`-forms are the coordinates of the classes;
* on the disc it has the area form and the constant one, on the torus two coordinates of degree one,
  on the mixed interval none;
* with zero differential a space is the cohomological one of some gauge fixing, in every degree it
  has at least as many coordinates as the cohomology, and exactly as many without differential;
* the dual complex has the other relative cohomology and the differential squares to zero;
* its forms satisfy the laws of the graphs and its series solves the master equation;
* the differential is the matrix of `∫ χ ∧ dχ`, and no space has the zero kernel;
* on the mixed interval the series starts with `∓ i/ħ` on a pair of residual coordinates and
  with their product on two pairs.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualSpaceSanity

open scoped Manifold ContDiff
open Manifold Filter

set_option maxSynthPendingDepth 3

open _root_.BVBFV IntervalModel IntervalPropagator IntervalWitness

variable {n : ℕ} {P : PolarisedManifold n}

/-! ### A space with a differential -/

/-- The mixed interval has a space with the forms `t`, `dt`, `2 dt`, `2 (1 - t)`, the kernel
`H (x - y) - 2 x (1 - y)` and a non-zero differential. -/
theorem exists_residual :
    ∃ W : ResidualSpace (interval leftEnd),
      W.gaugeData = residualData ∧ ∃ r s, W.differential r s ≠ 0 :=
  ⟨residual, rfl, (0 : Fin 2), (1 : Fin 2), by
    show residualDifferential 0 1 ≠ 0
    rw [residualDifferential_zero.2]
    exact one_ne_zero⟩

/-- The values of these forms at points of the interval. -/
theorem values_residual (x y : unitInterval) :
    residual.gaugeData.chi (0 : Fin 2) x ![] = (x : ℝ) ∧
      residual.gaugeData.chiDual (1 : Fin 2) y ![] = 2 * (1 - (y : ℝ)) ∧
      residual.gaugeData.eta (x, y) ![] =
        (if (y : ℝ) < x then 1 else 0) - 2 * (x : ℝ) * (1 - (y : ℝ)) := by
  refine ⟨rfl, rfl, ?_⟩
  show residualKernel (x, y) = _
  simp only [residualKernel, IntervalForms.stepAffine]
  ring

/-! ### Coordinates are needed for the classes -/

/-- Without coordinates every class vanishes. -/
theorem classA_eq_zero_of_isEmpty (W : ResidualSpace P) [IsEmpty W.Res] (q : ℕ) (α : P.closedA q) :
    P.classA q α = 0 := by
  obtain ⟨a, -, -, β, hβ, hv⟩ := W.exists_cycle q α
  have h0 : β = 0 := Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext
    fun w => (hv x w).trans (Finset.sum_of_isEmpty _)))
  rw [← hβ, h0, map_zero]

/-- The free interval has no space of residual fields without coordinates. -/
theorem nonempty_res_free (W : ResidualSpace IntervalEdge.none) : Nonempty W.Res := by
  by_contra h
  have := not_nonempty_iff.1 h
  have h1 := classA_eq_zero_of_isEmpty W 0 (IntervalForms.closedOne rfl)
  exact one_ne_zero (α := ℝ) ((IntervalForms.bijective_smul_classOne
    (s := (∅ : Set IntervalForms.Points)) rfl).1
      (((one_smul ℝ _).trans h1).trans (zero_smul ℝ _).symm))

/-- Two different coordinates of one degree have different forms. -/
theorem chi_injective (W : ResidualSpace P) (r s : W.Res) (h : W.deg r = W.deg s) (hne : r ≠ s) :
    P.wedgeIntegral (W.chiDual r).1 (W.chi r).1 ≠ P.wedgeIntegral (W.chiDual r).1 (W.chi s).1 := by
  rw [(W.duality r r rfl).1 rfl, (W.duality r s h).2 hne]
  exact one_ne_zero

/-- The middle of the interval. -/
def middle : (interval leftEnd).M :=
  (⟨1 / 2, by norm_num⟩ : unitInterval)

/-- It is an interior point. -/
theorem isInteriorPoint_middle : (𝓡∂ (0 + 1)).IsInteriorPoint middle := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  obtain ⟨-, -, hrange, -, -⟩ := (interval leftEnd).isBoundary
  have h' : middle ∈ (𝓡∂ (0 + 1)).boundary (interval leftEnd).M := h
  rw [← hrange] at h'
  obtain ⟨z, hz⟩ := h'
  have hz' : ((endMap z : unitInterval) : ℝ) = 1 / 2 :=
    congrArg (fun t : unitInterval => (t : ℝ)) hz
  rcases z with z | z <;> norm_num [endMap] at hz'

/-- No space contracts with the zero kernel, not even where the cohomology vanishes: the kernel
is one on small spheres. -/
theorem propagator_ne_zero (W : ResidualSpace (interval leftEnd)) : W.propagator ≠ 0 := fun h => by
  refine zero_ne_one (tendsto_nhds_unique ?_
    (W.propagator_sphere middle isInteriorPoint_middle))
  rw [h]
  simp [Manifold.pullback_zero, Manifold.IntervalForms.integral_sphereZero]

/-! ### Zero differential -/

/-- With zero differential the forms are closed. -/
theorem extDeriv_chi_eq_zero (W : ResidualSpace P) (h : ∀ r s, W.differential r s = 0) (r : W.Res) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (W.chi r).1 = 0 :=
  funext fun x => ContinuousAlternatingMap.ext fun w =>
    (W.extDeriv_chi r x w).trans (Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left (h r s) _)

/-- With zero differential a combination is exact only if its coefficients vanish, and every class
is that of a combination: the cohomological residual fields. -/
theorem classes_of_zero_differential (W : ResidualSpace P) (h : ∀ r s, W.differential r s = 0)
    (q : ℕ) :
    (∀ α : P.closedA q, ∃ a : W.Res → ℝ, (∀ r, W.deg r ≠ q → a r = 0) ∧
      ∃ β : P.closedA q, P.classA q β = P.classA q α ∧
        ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
          β.1.1 x w = ∑ r, a r * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) ∧
    ∀ (a : W.Res → ℝ) (β : P.closedA q), (∀ r, W.deg r ≠ q → a r = 0) →
      (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        β.1.1 x w = ∑ r, a r * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) →
      P.classA q β = 0 → a = 0 := by
  refine ⟨fun α => ?_, fun a β ha hv h0 => funext fun s => ?_⟩
  · obtain ⟨a, ha, -, hβ⟩ := W.exists_cycle q α
    exact ⟨a, ha, hβ⟩
  · obtain ⟨c, hc⟩ := W.exists_primitive q a β ha hv h0
    rw [← hc s]
    exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (h r s)

/-! ### Cohomology is the minimal choice -/

open QuantisationTheory.BVBFV in
/-- Without differential a space is the space of dual bases of a gauge fixing, with the same
degrees, forms and propagator. -/
theorem equiv_ofBases_of_zero_differential (W : ResidualSpace P)
    (h : ∀ r s, W.differential r s = 0) :
    ∃ (gf : GaugeFixing P) (c : ResidualBases gf) (e : (ResidualSpace.ofBases c).Res ≃ W.Res),
      (ResidualSpace.ofBases c).propagator = W.propagator ∧
      (∀ t, W.deg (e t) = (ResidualSpace.ofBases c).deg t) ∧
      (∀ t q, chiTerm (ResidualSpace.ofBases c) q t = chiTerm W q (e t)) ∧
      ∀ t q, chiDualTerm (ResidualSpace.ofBases c) q t = chiDualTerm W q (e t) :=
  exists_equiv_ofBases W h

open scoped Classical in
/-- In every degree there are at least as many coordinates as the dimension of `H(M, ∂₁M)`, and
exactly as many in all degrees precisely when the differential is zero. -/
theorem minimal_iff_zero_differential (W : ResidualSpace P) :
    (∀ q, Module.finrank ℝ (P.cohomologyA q) ≤ Fintype.card {r : W.Res // W.deg r = q}) ∧
      ((∀ q, Module.finrank ℝ (P.cohomologyA q) = Fintype.card {r : W.Res // W.deg r = q}) ↔
        ∀ r s, W.differential r s = 0) :=
  ⟨QuantisationTheory.BVBFV.finrank_cohomologyA_le_card W,
    QuantisationTheory.BVBFV.forall_finrank_eq_card_iff W⟩

open QuantisationTheory.BVBFV in
/-- The dual complex has the cohomology relative to `∂₂M`: every class is that of a cocycle and a
cocycle with the class zero is a coboundary. -/
theorem dualComplex_cohomology (W : ResidualSpace P) {p : ℕ} (hp : p ≤ n + 1) :
    (∀ y : P.cohomologyB (n + 1 - p), ∃ (b : W.Res → ℝ) (hb : IsHomogeneous W p b)
      (h : differentialB W b = 0), P.classB (n + 1 - p) (cocycleForm W p b hb h) = y) ∧
    ∀ (b : W.Res → ℝ) (hb : IsHomogeneous W p b) (h : differentialB W b = 0),
      P.classB (n + 1 - p) (cocycleForm W p b hb h) = 0 → ∃ c, differentialB W c = b :=
  ⟨exists_cocycle W hp, exists_coboundary W hp⟩

/-- The differential squares to zero. -/
theorem differential_squared (W : ResidualSpace P) (r t : W.Res) :
    ∑ s, W.differential r s * W.differential s t = 0 :=
  QuantisationTheory.BVBFV.differential_comp W r t

open QuantisationTheory.BVBFV in
open scoped Classical in
/-- The matrix is `∫ χ_s ∧ dχ_r`, so the residual action is the value of `∫ ⟨b, da⟩`. -/
theorem differential_eq_wedgeIntegral (W : ResidualSpace P) (r s : W.Res)
    (h : W.deg s = W.deg r + 1) :
    P.wedgeIntegral (W.chiDual s).1 (Manifold.extDeriv (𝓡∂ (n + 1)) (W.chi r).1) =
      W.differential r s := by
  have hd : Manifold.extDeriv (𝓡∂ (n + 1)) (W.chi r).1 =
      (formA W (W.deg r + 1) (W.differential r)).1 := funext fun x =>
    ContinuousAlternatingMap.ext fun w =>
      (W.extDeriv_chi r x w).trans (formA_apply W (W.deg r + 1) (W.differential r) x w).symm
  have key : ∀ q (e : n + 1 - W.deg s = q) (γ : (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r + 1)]→L[ℝ] ℝ),
      P.wedgeIntegral (formB W q (Pi.single s 1)).1 γ = P.wedgeIntegral (W.chiDual s).1 γ := by
    intro q e γ
    subst e
    have h1 : formB W (n + 1 - W.deg s) (Pi.single s 1) = W.chiDual s := by
      simp only [formB, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        LinearMap.coe_proj, Function.eval]
      rw [Finset.sum_eq_single s (fun t _ ht => by rw [Pi.single_eq_of_ne ht, zero_smul])
        (by simp), Pi.single_eq_same, one_smul]
      exact dif_pos rfl
    rw [h1]
  rw [hd, ← key (n + 1 - (W.deg r + 1)) (by rw [h]),
    wedgeIntegral_form W (by have := W.deg_le s; omega) _ _ (isHomogeneous_differential W r)]
  simp [Pi.single_apply]

/-- The forms of the Feynman rules keep the laws of the space: they are data for Stokes' theorem
on graphs and are adapted to the boundary. -/
theorem gaugeData_laws (W : ResidualSpace P) :
    IsStokesGaugeData P W.gaugeData ∧ IsBoundaryAdapted P W.gaugeData :=
  ⟨QuantisationTheory.BVBFV.isStokesGaugeData W, QuantisationTheory.BVBFV.isBoundaryAdapted W⟩

/-- **The residual quadratic term is needed:** with it the series of any space solves the master
equation of the space. -/
theorem master_state {ι : Type} [Fintype ι] [DecidableEq ι] (W : ResidualSpace P)
    {V : Interaction n P.M ι} (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V W.gaugeData) : W.master V (W.state V) = 0 :=
  QuantisationTheory.BVBFV.master_state_eq_zero W hn hcme hV hhidden

/-! ### The cohomological space -/

variable {gf : GaugeFixing P} (c : ResidualBases gf)

/-- It has the forms and the propagator of the gauge fixing. -/
theorem gaugeData_ofBases : (ResidualSpace.ofBases c).gaugeData = c.gaugeData :=
  rfl

/-- Its complex has no differential. -/
theorem differential_ofBases (r s : (ResidualSpace.ofBases c).Res) :
    (ResidualSpace.ofBases c).differential r s = 0 :=
  rfl

/-- For two `A`-ends it has one coordinate, of form degree one, and the propagator
`H (x - y) - x`. -/
theorem ofBases_basesTwo :
    Nat.card (ResidualSpace.ofBases basesTwo).Res = 1 ∧
      (∀ r, (ResidualSpace.ofBases basesTwo).deg r = 1) ∧
      (ResidualSpace.ofBases basesTwo).propagator = kernel Set.univ (-1) 0 0 := by
  refine ⟨?_, ?_, rfl⟩
  · show Nat.card (Σ p : Fin (0 + 2), Fin (![0, 1] p)) = 1
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [Fin.sum_univ_two]
  · rintro ⟨p, i⟩
    match p with
    | ⟨0, _⟩ => exact (show Fin 0 from i).elim0
    | ⟨1, _⟩ => rfl

/-- For two `A`-ends the form of the `B`-field of the coordinate is the constant one, dual to
`dt`. -/
theorem chiDual_ofBases_basesTwo (y : (interval Set.univ).M) :
    ((ResidualSpace.ofBases basesTwo).chiDual ⟨(1 : Fin 2), (0 : Fin 1)⟩).1 y
      (fun i => Fin.elim0 i) = 1 := by
  show (IntervalPropagator.gaugeA.repB 0 (basesTwo.basisB 1 (0 : Fin 1))).1.1 y _ = 1
  erw [IntervalPropagator.lineRep_lineBasis _ IntervalPropagator.bijective_classOne_compl
    (0 : Fin 1)]
  rfl

/-- The coordinates of a class relative to `∂₁M` are its integrals against the forms of the
`B`-fields: `[α] = ∑ (∫ χ^i ∧ α) [χ_i]`. -/
theorem classA_eq_sum_ofBases (p : Fin (n + 2)) (α : P.closedA p) : P.classA p α =
    ∑ i, P.wedgeIntegral ((ResidualSpace.ofBases c).chiDual ⟨p, i⟩).1 α.1.1 • c.basisA p i := by
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing (p : ℕ) (n + 1 - p)
  have h (i j) : Φ (c.basisB p i) (c.basisA p j) = if i = j then 1 else 0 := by
    rw [← c.duality, ← hΦ, gf.classA_repA, gf.classB_repB]
  refine ((c.basisA p).sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (· • c.basisA p i) (Eq.trans ?_ (hΦ (gf.repB _ (c.basisB p i)) α))
  rw [gf.classB_repB]
  conv_rhs => rw [← (c.basisA p).sum_repr (P.classA p α), map_sum]
  simp [h]

/-- **The mixed interval** has no cohomological residual fields, and its propagator is the step
`H (x - y)`, for every gauge fixing. -/
theorem ofBases_mixed {gf : GaugeFixing (interval leftEnd)} (c : ResidualBases gf) :
    IsEmpty (ResidualSpace.ofBases c).Res ∧ ∀ x y : unitInterval, x ≠ y →
      (ResidualSpace.ofBases c).propagator (x, y) ![] = if (y : ℝ) < x then 1 else 0 := by
  refine ⟨⟨fun r => ?_⟩, fun x y h => ?_⟩
  · have := (subsingleton_left (r.1 : ℕ)).1
    exact (c.basisA r.1).ne_zero r.2 (Subsingleton.elim _ _)
  · refine (congrArg (fun η => η ![]) (propagator_eq_step gf (x, y) h)).trans ?_
    show IntervalForms.stepAffine 0 0 0 (x, y) = _
    simp [IntervalForms.stepAffine]

/-- On the torus it has at least two coordinates of form degree one, for every gauge fixing. -/
theorem ofBases_torus {gf : GaugeFixing TorusModel.torus} (c : ResidualBases gf) :
    ∃ r s, r ≠ s ∧ (ResidualSpace.ofBases c).deg r = 1 ∧ (ResidualSpace.ofBases c).deg s = 1 :=
  have h := TorusModel.two_le_rank_one c
  ⟨⟨1, ⟨0, by omega⟩⟩, ⟨1, ⟨1, by omega⟩⟩,
    fun e => zero_ne_one (congrArg Fin.val (eq_of_heq (Sigma.mk.inj e).2)), rfl, rfl⟩

/-- On the disc with an `A`-circle it has one coordinate, of form degree two, with the area form
for the `A`-field and the constant one for the `B`-field. -/
theorem ofBases_disc :
    let W := ResidualSpace.ofBases (gf := ClosedDisc.gauge)
      ⟨ClosedDisc.rank, ClosedDisc.basisA, ClosedDisc.basisB, ClosedDisc.duality_basis⟩
    Nat.card W.Res = 1 ∧ (W.chi ⟨(2 : Fin 3), (0 : Fin 1)⟩).1 = ClosedDisc.area ∧
      ∀ y, (W.chiDual ⟨(2 : Fin 3), (0 : Fin 1)⟩).1 y (fun i => Fin.elim0 i) = 1 := by
  refine ⟨?_, ?_, fun y => ?_⟩
  · show Nat.card (Σ p : Fin (1 + 2), Fin (![0, 0, 1] p)) = 1
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [Fin.sum_univ_three]
  · exact congrArg (fun a : ClosedDisc.disc.closedA 2 => a.1.1) (ClosedDisc.repA_basisA (0 : Fin 1))
  · exact congrArg (fun b : ClosedDisc.disc.closedB 0 => b.1.1 y fun i => Fin.elim0 i)
      (ClosedDisc.repB_basisB (0 : Fin 1))

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : Interaction n P.M ι) (W : ResidualSpace P)

omit [Fintype ι] in
/-- With zero differential the residual action vanishes. -/
theorem residualAction_eq_zero (h : ∀ r s, W.differential r s = 0) :
    W.residualAction (ι := ι) = 0 := by
  funext l
  unfold ResidualSpace.residualAction
  split
  · rename_i x v y w
    have hq : W.actionCoefficient x y = 0 := by
      rcases x with ⟨_ | _, i, r⟩ <;> rcases y with ⟨_ | _, j, s⟩ <;>
        simp [ResidualSpace.actionCoefficient, h]
    simp [hq, constantCoefficient, hbarMonomial]
  · rfl

/-- The exponential of zero is one. -/
theorem exp_zero {U : GradedSpace.{0}} :
    exp (0 : List U.Point → StateRing) = one :=
  (eq_exp (fun b => funext fun l => mul_zero _) (E := one) (by simp [one]) fun x l => by
    rw [show insertion x (0 : List U.Point → StateRing) = 0 from rfl, zero_mul']
    simp [one]).symm

/-- The Feynman series of the cohomological space is that of the gauge fixing. -/
theorem state_ofBases :
    (ResidualSpace.ofBases c).state V =
      feynmanState V c.gaugeData P.orientation P.boundaryOrientation := by
  rw [ResidualSpace.state, residualAction_eq_zero _ (differential_ofBases c), exp_zero, one_mul']
  rfl

/-! ### Values of the series -/

/-- Without variables the series is that of the graphs. -/
theorem state_nil :
    W.state V [] = feynmanState V W.gaugeData P.orientation P.boundaryOrientation [] := by
  simp [ResidualSpace.state, mul_nil, exp_nil]

omit [Fintype ι] in
/-- The residual action has degree zero. -/
theorem hasDegree_residualAction : HasDegree 0 (W.residualAction (ι := ι)) := by
  intro l hl
  unfold ResidualSpace.residualAction
  split
  · rename_i x v y w
    have hq : W.actionCoefficient x y = 0 := by
      rcases x with ⟨_ | _, i, r⟩ <;> rcases y with ⟨_ | _, j, s⟩ <;>
        simp only [ResidualSpace.actionCoefficient] <;> split_ifs <;> try rfl
      all_goals
        simp [GradedSpace.listDegree, GaugeData.variables, compositeSpace] at hl
      · rw [W.differential_eq_zero s r (fun e => hl (by rw [e]; push_cast; ring))]
        simp
      · rw [W.differential_eq_zero r s (fun e => hl (by rw [e]; push_cast; ring))]
        simp
    simp [hq, constantCoefficient, hbarMonomial]
  · rfl

/-- All entries of a list are residual coordinates. -/
def IsResidualList {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {G : GaugeData n M N}
    {κ : Type} (l : List (G.variables κ).Point) : Prop :=
  ∀ z ∈ l, ∃ (x : Bool × κ × G.Res) (a : ℝ), z = ⟨Sum.inl x, a⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Residual coordinates and no vertex have no graph. -/
theorem coeff_zero_feynmanState_residualList {l : List (W.gaugeData.variables ι).Point}
    (hl : IsResidualList l) (hne : l ≠ []) :
    PowerSeries.constantCoeff
      (feynmanState V W.gaugeData P.orientation P.boundaryOrientation l) = 0 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, feynmanState, PowerSeries.coeff_mk]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ => ?_)
  let e : Fin l.length := ⟨0, List.length_pos_of_ne_nil hne⟩
  have hb : ∀ d : Fin l.length, CompositeIndex.block? (l.get d).1 = none := fun d => by
    obtain ⟨x, a, hx⟩ := hl (l.get d) (List.get_mem l d)
    rw [hx]
    rfl
  have h0 : boundaryCount W.gaugeData l = 0 :=
    List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun d _ => by
      rw [hb d]; exact Bool.false_ne_true)
  obtain ⟨h, -⟩ := ((Finset.mem_filter.1 hQ).2.2.2 e (hb e)).exists
  rcases h with ⟨v, _⟩ | ⟨b, _⟩
  · exact v.elim0
  · exact absurd b.2 (by omega)

omit [DecidableEq ι] [Fintype ι] in
/-- A product with a function that is zero at order zero on residual coordinates is zero there. -/
theorem constantCoeff_mul_eq_zero {l : List (W.gaugeData.variables ι).Point}
    (hl : IsResidualList l) (E G : List (W.gaugeData.variables ι).Point → StateRing)
    (hG : ∀ m, IsResidualList m → PowerSeries.constantCoeff (G m) = 0) :
    PowerSeries.constantCoeff (mul E G l) = 0 := by
  induction l generalizing E G with
  | nil => simp [hG [] hl]
  | cons x l ih =>
    have hl' : IsResidualList l := fun z hz => hl z (List.mem_cons_of_mem x hz)
    have h2 : ∀ m, IsResidualList m → PowerSeries.constantCoeff (insertion x G m) = 0 :=
      fun m hm => hG (x :: m) fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [hl _ List.mem_cons_self, hm z hz]
    rw [mul_cons, map_add, ih hl' _ _ hG, ih hl' _ _ h2, add_zero]

omit [DecidableEq ι] [Fintype ι] in
/-- A product with a function that is one at order zero on the empty list and zero on other lists
of residual coordinates has there the values of the other factor. -/
theorem constantCoeff_mul_eq {l : List (W.gaugeData.variables ι).Point}
    (hl : IsResidualList l) (E G : List (W.gaugeData.variables ι).Point → StateRing)
    (h0 : PowerSeries.constantCoeff (G []) = 1)
    (hG : ∀ m, IsResidualList m → m ≠ [] → PowerSeries.constantCoeff (G m) = 0) :
    PowerSeries.constantCoeff (mul E G l) = PowerSeries.constantCoeff (E l) := by
  induction l generalizing E with
  | nil => simp [h0]
  | cons x l ih =>
    have hl' : IsResidualList l := fun z hz => hl z (List.mem_cons_of_mem x hz)
    rw [mul_cons, map_add, ih hl' _, constantCoeff_mul_eq_zero W hl' _ _ fun m hm => ?_, add_zero]
    · rfl
    · refine hG (x :: m) (fun z hz => ?_) (List.cons_ne_nil x m)
      rcases List.mem_cons.1 hz with rfl | hz
      exacts [hl _ List.mem_cons_self, hm z hz]

/-- At vertex order zero the series on residual coordinates is the exponential of the residual
action. -/
theorem coeff_zero_state_residualList {l : List (W.gaugeData.variables ι).Point}
    (hl : IsResidualList l) :
    PowerSeries.coeff 0 (W.state V l) = PowerSeries.coeff 0 (exp W.residualAction l) := by
  have h0 := coeff_zero_feynmanState_nil V W.gaugeData P.orientation P.boundaryOrientation
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_mul_eq W hl _ _ h0 fun m hm hne =>
    coeff_zero_feynmanState_residualList V W hm hne

omit [Fintype ι] in
/-- The residual action is even. -/
theorem twist_residualAction (b : ℤ) :
    twist b (W.residualAction (ι := ι)) = W.residualAction := by
  rw [twist_of_hasDegree (hasDegree_residualAction W), koszulSign_zero_right, one_smul]

/-- At vertex order zero the series on two residual coordinates is the residual action. -/
theorem coeff_zero_state_pair (x y : Bool × ι × W.Res) (a b : ℝ) :
    PowerSeries.coeff 0 (W.state V [⟨Sum.inl x, a⟩, ⟨Sum.inl y, b⟩]) =
      PowerSeries.coeff 0 (W.residualAction (ι := ι) [⟨Sum.inl x, a⟩, ⟨Sum.inl y, b⟩]) := by
  rw [coeff_zero_state_residualList V W (by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨x, a, rfl⟩
    · exact ⟨y, b, List.mem_singleton.1 hz⟩)]
  refine congrArg (PowerSeries.coeff 0) ?_
  have h1 : W.residualAction (ι := ι) [⟨Sum.inl x, a⟩] = 0 := rfl
  simp [exp_cons (twist_residualAction W), mul_cons, exp_nil, insertion, twist, h1]

/-- The coordinate `z⁺` of `2 (1 - t)` in the component `i`, with the value `u`. -/
def zPlus {κ : Type} (i : κ) (u : ℝ) : (residual.gaugeData.variables κ).Point :=
  ⟨Sum.inl (false, i, (1 : Fin 2)), u⟩

/-- The coordinate `z` of `t` in the component `i`, with the value `u`. -/
def zCoord {κ : Type} (i : κ) (u : ℝ) : (residual.gaugeData.variables κ).Point :=
  ⟨Sum.inl (true, i, (0 : Fin 2)), u⟩

/-- The residual action on the mixed interval: `- i u u'/ħ` for `z⁺` before `z`, with the Koszul
sign in the other order and nothing between different components. -/
theorem residualAction_residual (u u' : ℝ) :
    residual.residualAction [zPlus true u, zCoord true u'] =
        constantCoefficient (Complex.I * ((-(u * u') : ℝ) : ℂ)) (-1) ∧
      residual.residualAction [zCoord true u', zPlus true u] =
        constantCoefficient (Complex.I * ((u * u' : ℝ) : ℂ)) (-1) ∧
      residual.residualAction [zPlus false u, zCoord true u'] = 0 := by
  have h01 : residual.differential (0 : Fin 2) (1 : Fin 2) = 1 := residualDifferential_zero.2
  have d0 : residual.deg (0 : Fin 2) = 0 := rfl
  have d1 : residual.deg (1 : Fin 2) = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [zPlus, zCoord, ResidualSpace.residualAction, ResidualSpace.actionCoefficient, h01, d0]
  · simp [zPlus, zCoord, ResidualSpace.residualAction, ResidualSpace.actionCoefficient, koszulSign,
      h01, d0, d1, mul_comm u u']
  · simp [zPlus, zCoord, ResidualSpace.residualAction, ResidualSpace.actionCoefficient,
      constantCoefficient, hbarMonomial]

/-- **The values on the mixed interval**: `(i/ħ) ∫ b da` is `- (i/ħ) z⁺ z`, with the Koszul sign
in the other order and nothing between different components. -/
theorem state_residual (V : Interaction 0 (interval leftEnd).M Bool) (u u' : ℝ) :
    PowerSeries.coeff 0 (residual.state V [zPlus true u, zCoord true u']) =
        hbarMonomial (Complex.I * ((-(u * u') : ℝ) : ℂ)) (-1) ∧
      PowerSeries.coeff 0 (residual.state V [zCoord true u', zPlus true u]) =
        hbarMonomial (Complex.I * ((u * u' : ℝ) : ℂ)) (-1) ∧
      PowerSeries.coeff 0 (residual.state V [zPlus false u, zCoord true u']) = 0 := by
  obtain ⟨h1, h2, h3⟩ := residualAction_residual u u'
  refine ⟨?_, ?_, ?_⟩
  · refine ((coeff_zero_state_pair V residual _ _ u u').trans
      (congrArg (PowerSeries.coeff 0) h1)).trans ?_
    simp [constantCoefficient]
  · refine ((coeff_zero_state_pair V residual _ _ u' u).trans
      (congrArg (PowerSeries.coeff 0) h2)).trans ?_
    simp [constantCoefficient]
  · refine ((coeff_zero_state_pair V residual _ _ u u').trans
      (congrArg (PowerSeries.coeff 0) h3)).trans ?_
    simp

/-- **Products of pairs:** on the coordinates of both components the value is the product of the
two pair values, `(-i/ħ) (-i/ħ)`. -/
theorem state_residual_four (V : Interaction 0 (interval leftEnd).M Bool) :
    PowerSeries.coeff 0
        (residual.state V [zPlus true 1, zCoord true 1, zPlus false 1, zCoord false 1]) =
      hbarMonomial (-1) (-2) := by
  rw [coeff_zero_state_residualList V residual (by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩)]
  have h01 : residual.differential (0 : Fin 2) (1 : Fin 2) = 1 := residualDifferential_zero.2
  have d0 : residual.deg (0 : Fin 2) = 0 := rfl
  have d1 : residual.deg (1 : Fin 2) = 1 := rfl
  simp only [exp_cons (twist_residualAction residual), mul_cons, mul_nil, exp_nil, insertion,
    twist, zPlus, zCoord]
  simp [ResidualSpace.residualAction, ResidualSpace.actionCoefficient, constantCoefficient,
    koszulSign, GradedSpace.listDegree, GaugeData.variables, compositeSpace, h01, d0, d1,
    hbarMonomial]
  rw [mul_mul_mul_comm, ← map_mul, Complex.I_mul_I, map_neg, map_one,
    ← LaurentPolynomial.T_add, neg_one_mul]
  norm_num

/-! ### Dimension two -/

/-- **The sign of the action in both degrees on the disc:** there are spaces with a pair of degrees
`p`, `p + 1` and differential one, and on it `(i/ħ) ∫ ⟨b, da⟩` has coefficient `+1` for `z⁺`
before `z`, as `(1 - p) (2 - p)` is even. -/
theorem actionCoefficient_disc {p : ℕ} (hp : p ≤ 1) :
    ∃ (W : ResidualSpace DiscModel.disc) (r s : W.Res),
      W.deg r = p ∧ W.deg s = p + 1 ∧ W.differential r s = 1 ∧
        W.actionCoefficient (ι := Unit) (false, (), s) (true, (), r) = 1 := by
  obtain ⟨W, r, s, hr, hs, hd, he, -⟩ :=
    QuantisationTheory.BVBFV.AcyclicPair.exists_residualAction_disc hp ()
  exact ⟨W, r, s, hr, hs, hd, he⟩

end FieldTheoryResults.BVBFV.ResidualSpaceSanity

end
