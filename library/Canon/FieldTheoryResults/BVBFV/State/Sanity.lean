/-
Tests for states on spaces of residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsionExistence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.TwoSteps
import Canon.Lemmas.FieldTheoryResults.BVBFV.AcyclicInterval
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Operator
import Canon.Lemmas.FieldTheoryResults.BVBFV.NoCoordinates
import Canon.FieldTheoryResults.BVBFV.SeriesPushforward.Sanity
import Canon.FieldTheoryResults.BVBFV.VertexSum.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalFibre
import Canon.Lemmas.FieldTheoryResults.BVBFV.Torsion.Change
import Canon.Lemmas.QuantisationTheory.BVBFV.SecondGauge
import Canon.FieldTheoryResults.BVBFV.TorsionFactor.Sanity
import Canon.Lemmas.Supplements.BVBFV.ConnectedGraphs
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheoryResults.BVBFV.ChangeOfData

/-!
# Tests for states on spaces of residual fields

* The torsion half-density exists and does not depend on the choices: one pushforward is enough.
  Along every reduction and over every Lagrangian subspace it is pushed forward, with the free
  action, to that of the smaller space, and a change of coordinates multiplies it by powers of
  determinants, as befits a half-density.
* For cohomological residual fields it is `T_M`, for the constant function on the interval it is
  `(2π) ^ (-1/4) (-i) ^ (1/4)`, and for the fields `t` and `dt` it is `-i ħ`, since their Gaussian
  integral is `i/ħ`.
* A theory has exactly one state on every space.  Without fields and vertices its value has one
  factor for each component.  For cohomological residual fields it is `T_M`, once for each
  component, times the sum over graphs.  On the interval its values on residual fields and on
  fields at the ends are computed, without interaction and for the vertex `∫ dt B A`.
* In dimension at least two it is the exponential of the free action and the sum over the connected
  graphs, as in the source.
* With the vertex variable set to one the state is its own pushforward along the identity.  When `t`
  and `dt` are integrated out, the quotient of its values with and without fields at the ends
  changes its sign.
* Pushforwards compose, and in BF theory they solve the modified quantum master equation.
-/

noncomputable section

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

namespace Supplements.StateTests

open BVBFV FieldTheoryResults.BVBFV FieldTheoryResults.BVBFV.ResidualSpace QuantisationTheory.BVBFV ResidualTorsion

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {T : LaurentPolynomial ℂ}

/-- **One pushforward is enough**: a monomial is the torsion half-density if one of its pushforwards
with the free action is `T_M`. -/
theorem hasTorsion_iff_exists {z : ℂ} {e : ℤ} (hz : z ≠ 0) : W.HasTorsion (hbarMonomial z e) ↔
    ∃ (gf : GaugeFixing P) (c : ResidualBases gf) (M : Bool → (ofBases c).Res → W.Res → ℝ)
      (L : Submodule ℝ (Bool × Unit × W.Res → ℝ)) (z' : ℂ) (e' : ℤ),
      IsTorsionMonomial c.basisA (HahnSeries.single e' z') ∧
        W.IsPushforward (ofBases c) M L
          (PowerSeries.C (hbarMonomial z e) • exponential _ (W.freeAction_nil Unit))
          (PowerSeries.C (hbarMonomial z' e') • one) := by
  constructor
  · intro h
    obtain ⟨gf⟩ := nonempty_gaugeFixing P
    obtain ⟨c⟩ := nonempty_residualBases gf
    obtain ⟨M, hM⟩ := exists_isResidualReduction_ofBases W c
    obtain ⟨L, z₀, d₀, -, hL⟩ := exists_isFibreIntegral (ι := Unit) hM
    have hP := isPushforward_iff.2 ⟨hM, Submodule.smul_mem _ _ (exp_mem (residualAction_mem W)), _,
      z₀, d₀, hL.smul (hbarMonomial z e), rfl⟩
    rw [← exponential_freeAction] at hP
    obtain ⟨z', e', hT, h1⟩ := h gf c M L _ hP
    exact ⟨gf, c, M, L, z', e', hT, h1 ▸ hP⟩
  · rintro ⟨gf, c, M, L, z', e', hT, hP⟩
    rw [exponential_freeAction] at hP
    obtain ⟨hM, -, Ψ₀, z₁, d₁, hL, h1⟩ := isPushforward_iff.1 hP
    have hL' := hL.smul (hbarMonomial z⁻¹ (-e))
    rw [monomial_smul_cancel hz] at hL'
    have h2 := monomial_smul_cancel (inv_ne_zero hz) (-e) Ψ₀
    rw [eq_exp_of_isFibreIntegral_exp hM hL', ← exponential_eq_exp (residualAction_nil _),
      exponential_residualAction_ofBases, inv_inv, neg_neg] at h2
    rw [← h2, monomial_smul_smul] at h1
    have h3 : hbarMonomial z' e' = hbarMonomial (z * z₁) (e + d₁) := PowerSeries.C_injective (by
      simpa [one] using congrFun h1 [])
    refine hasTorsion_iff.2 ⟨z, e, rfl, isTorsionFactor_of_isFibreIntegral hM hL'
      (isTorsionFactor_iff.2 ⟨_, hT, ?_⟩)⟩
    rw [HahnSeries.single_mul_single, ← laurentHom_hbarMonomial, ← h3, laurentHom_hbarMonomial,
      Fintype.card_unit, pow_one]

/-- **The half-density is pushed forward with the free action to that of any smaller space**, along
every reduction and over every Lagrangian subspace. -/
theorem hasTorsion_pushforward (h : W.HasTorsion T) {M : Bool → W'.Res → W.Res → ℝ}
    {L : Submodule ℝ (Bool × Unit × W.Res → ℝ)} {Φ : List (W'.fields Unit).Point → StateRing}
    (hΦ : W.IsPushforward W' M L
      (PowerSeries.C T • exponential _ (W.freeAction_nil Unit)) Φ) :
    ∃ T', W'.HasTorsion T' ∧ Φ = PowerSeries.C T' • exponential _ (W'.freeAction_nil Unit) := by
  obtain ⟨z, e, rfl, hκ⟩ := hasTorsion_iff.1 h
  rw [exponential_freeAction, ← exponential_eq_exp (residualAction_nil W)] at hΦ
  obtain ⟨z', e', hκ', rfl⟩ := exists_of_isPushforward hκ hΦ
  exact ⟨_, hasTorsion_iff.2 ⟨z', e', rfl, hκ'⟩, by
    rw [exponential_freeAction, exponential_eq_exp]⟩

open Classical in
/-- **It transforms as a half-density**: in other coordinates of the residual fields it is
multiplied by the product over the form degrees `p` of `|det| ^ ((-1) ^ (p + 1))`, for the matrix of
the new coordinates of degree `p`. -/
theorem hasTorsion_change (h : W.HasTorsion T) {M : Bool → W'.Res → W.Res → ℝ}
    (hM : IsResidualReduction W W' M) (e : W'.Res ≃ W.Res) (he : ∀ t, W.deg (e t) = W'.deg t) :
    W'.HasTorsion (LaurentPolynomial.C ((∏ p ∈ Finset.range (n + 2),
      |((Matrix.of fun t t' => M true t (e t')).toSquareBlock W'.deg p).det| ^
        ((-1 : ℤ) ^ (p + 1)) : ℝ) : ℂ) * T) := by
  obtain ⟨z, k, rfl, hκ⟩ := hasTorsion_iff.1 h
  have h1 := isTorsionFactor_change hM e he hκ
  rw [HahnSeries.single_mul_single, add_zero] at h1
  refine hasTorsion_iff.2 ⟨_, _, ?_, h1⟩
  rw [mul_comm z, hbarMonomial, hbarMonomial, map_mul, mul_assoc]

end Supplements.StateTests

namespace FieldTheoryResults.BVBFV.StateSanity

open _root_.BVBFV ResidualSpace QuantisationTheory.BVBFV Supplements.ResidualTorsion

variable {n : ℕ} {P : PolarisedManifold n} {W W' W'' : ResidualSpace P}

/-- A monomial with a coefficient other than zero does not vanish. -/
theorem hbarMonomial_ne_zero {z : ℂ} (hz : z ≠ 0) (e : ℤ) : hbarMonomial z e ≠ 0 := fun h =>
  hz ((congrArg (fun p : LaurentPolynomial ℂ => p.coeff e) h).symm.trans (by
    simp [coeff_hbarMonomial])).symm

/-! ### The torsion half-density -/

section Torsion

variable {ι : Type} [Fintype ι] {T T' : LaurentPolynomial ℂ}

/-- **It does not depend on the choices.** -/
theorem hasTorsion_unique (h : W.HasTorsion T) (h' : W.HasTorsion T') : T = T' := by
  obtain ⟨z, e, rfl, hκ⟩ := hasTorsion_iff.1 h
  obtain ⟨z', e', rfl, hκ'⟩ := hasTorsion_iff.1 h'
  obtain ⟨e₀, z₀, hz₀, h₀⟩ := exists_eq_single hκ'
  obtain ⟨rfl, rfl⟩ := (single_eq_single_iff hz₀).1 ((isTorsionFactor_unique hκ hκ').trans h₀)
  obtain ⟨rfl, rfl⟩ := (single_eq_single_iff hz₀).1 h₀
  rfl

open Gauge.IsReidemeisterTorsion in
/-- **It exists** when `M` has a triangulation of class `C¹` with `∂₁M` a union of simplices. -/
theorem exists_hasTorsion {K : TriangulationB P.M} (hK : K.IsOfClass (𝓡∂ (n + 1)) 1)
    (hcov : ∀ x ∈ P.incl '' P.aPart,
      ∃ s ∈ faces K, x ∈ K.simplex s ∧ K.simplex s ⊆ P.incl '' P.aPart) :
    ∃ T, W.HasTorsion T := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing P
  obtain ⟨κ, hκ⟩ := exists_isTorsionFactor
    (fun _ h => exists_isRelativeTorsion hK hcov (periodsAgree hK) h) W gf Unit
  obtain ⟨e, z, -, rfl⟩ := exists_eq_single hκ
  exact ⟨_, hasTorsion_iff.2 ⟨z, e, rfl, hκ⟩⟩

/-- **For cohomological residual fields it is `T_M`.** -/
theorem hasTorsion_ofBases_iff {gf : GaugeFixing P} {c : ResidualBases gf} :
    (ofBases c).HasTorsion T ↔
      ∃ z e, IsTorsionMonomial c.basisA (HahnSeries.single e z) ∧ T = hbarMonomial z e := by
  rw [hasTorsion_iff]
  simp only [isTorsionFactor_ofBases_iff, isTorsionFactor_iff, Fintype.card_unit, pow_one]
  exact exists₂_congr fun z e =>
    ⟨fun ⟨h, T, hT, h'⟩ => ⟨h' ▸ hT, h⟩, fun ⟨hT, h⟩ => ⟨h, _, hT, rfl⟩⟩

/-- BV pushforwards are linear over monomials in `ħ`. -/
theorem isPushforward_monomial_smul {M : Bool → W'.Res → W.Res → ℝ}
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)} {Ψ : List (W.fields ι).Point → StateRing}
    {Φ : List (W'.fields ι).Point → StateRing} (h : W.IsPushforward W' M L Ψ Φ) (z : ℂ) (e : ℤ) :
    ∃ L', W.IsPushforward W' M L' ((PowerSeries.C (hbarMonomial z e) : StateRing) • Ψ)
      ((PowerSeries.C (hbarMonomial z e) : StateRing) • Φ) := by
  obtain ⟨hF, hE, Ψ₀, z₀, d₀, hL, rfl⟩ := isSeriesPushforward_iff.1 h.2
  obtain ⟨L', hL'⟩ := GluedState.isFibreIntegral_smul ⟨_, hL⟩ (hbarMonomial z e)
  exact ⟨L', h.1, isSeriesPushforward_iff.2 ⟨Submodule.smul_mem _ _ hF, hE, _, z₀, d₀, hL',
    smul_comm _ _ _⟩⟩

open AcyclicPair in
/-- The factor `1 + λ (i/ħ) b z z⁺` for `b = 0`. -/
theorem factor_zero {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {aPart : Set N} (p : ℕ) :
    factor (n := n) (aPart := aPart) p 0 = one := by
  have h : action (n := n) (aPart := aPart) p 0 = 0 := funext fun l => by
    unfold action
    split
    · simp [coefficient, matrix, hbarMonomial]
    · rfl
  rw [factor, h, smul_zero, add_zero]

open IntervalModel IntervalPropagator FreeInterval AcyclicPair in
/-- The exponential of the free action of the fields `t` and `dt` on the interval. -/
theorem exponential_freeAction (_ : DecidableEq Unit) :
    exponential _ (fields.freeAction_nil Unit) = weight 0 1 0 := by
  have hc (x y : Bool × Unit × Fin 2) :
      fields.actionCoefficient (ι := Unit) x y = coefficient 0 1 x y := by
    have g0 : fields.deg (0 : Fin 2) = 0 := rfl
    have g1 : fields.deg (1 : Fin 2) = 1 := rfl
    have d00 : fields.differential (0 : Fin 2) (0 : Fin 2) = 0 :=
      IntervalWitness.residualDifferential_zero.1
    have d01 : fields.differential (0 : Fin 2) (1 : Fin 2) = 1 :=
      IntervalWitness.residualDifferential_zero.2
    have d10 : fields.differential (1 : Fin 2) (0 : Fin 2) = 0 :=
      IntervalWitness.residualDifferential_one 0
    have d11 : fields.differential (1 : Fin 2) (1 : Fin 2) = 0 :=
      IntervalWitness.residualDifferential_one 1
    rcases coordinate_cases x with rfl | rfl | rfl | rfl <;>
      rcases coordinate_cases y with rfl | rfl | rfl | rfl <;>
        simp [actionCoefficient, coefficient, line, conjugate, matrix, koszulSign, g0, g1, d00, d01,
          d10, d11]
  have h1 : fields.freeAction Unit = action 0 1 := by
    funext l
    rcases l with _ | ⟨⟨x | x, v⟩, _ | ⟨⟨y | y, w⟩, _ | ⟨u, l⟩⟩⟩
    case cons.inl.cons.inl.nil =>
      exact congrArg (fun t : ℝ => PowerSeries.C (hbarMonomial
        (Complex.I * ((show ℝ from v) * (show ℝ from w) * t : ℝ)) (-1))) (hc x y)
    all_goals rfl
  rw [weight, factor_zero, exponential_eq_exp, exponential_eq_exp, h1]
  exact (mul_one' _).symm

open IntervalModel IntervalPropagator FreeInterval in
/-- **Example:** for the fields `t` and `dt` on the interval it is `-i ħ`, as their Gaussian
integral is `i/ħ` and the torsion is one. -/
theorem hasTorsion_interval : fields.HasTorsion T ↔ T = hbarMonomial (-Complex.I) 1 := by
  classical
  have h : fields.HasTorsion (hbarMonomial (-Complex.I) 1) := by
    obtain ⟨L, hL⟩ := isPushforward_monomial_smul
      (SeriesPushforwardSanity.isPushforward_interval.2 rfl) (-Complex.I) 1
    rw [monomial_smul_smul, ← exponential_freeAction] at hL
    refine (Supplements.StateTests.hasTorsion_iff_exists (neg_ne_zero.2 Complex.I_ne_zero)).2 ⟨_,
      IntervalWitness.acyclicBases, IntervalWitness.acyclicMatrix, L, _, _, ?_, hL⟩
    convert isTorsionMonomial_one
    simp
  exact ⟨fun h' => hasTorsion_unique h' h, fun h' => h' ▸ h⟩

end Torsion

/-! ### States -/

section States

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **There is at most one state.** -/
theorem isState_unique {Ψ Ψ' : List (W.fields ι).Point → StateRing} (h : W.IsState V Ψ)
    (h' : W.IsState V Ψ') : Ψ = Ψ' := by
  obtain ⟨T, hT, rfl⟩ := h
  obtain ⟨T', hT', rfl⟩ := h'
  rw [hasTorsion_unique hT hT']

open Gauge.IsReidemeisterTorsion in
/-- **Every theory has a state on every space** over a triangulated manifold. -/
theorem exists_isState {K : TriangulationB P.M} (hK : K.IsOfClass (𝓡∂ (n + 1)) 1)
    (hcov : ∀ x ∈ P.incl '' P.aPart,
      ∃ s ∈ faces K, x ∈ K.simplex s ∧ K.simplex s ⊆ P.incl '' P.aPart) :
    ∃ Ψ, W.IsState V Ψ :=
  (exists_hasTorsion hK hcov).imp' _ fun T hT => ⟨T, hT, rfl⟩

/-- **For cohomological residual fields the state is `T_M` times the sum over graphs**, with one
factor `T_M` for each component. -/
theorem isState_ofBases_iff {gf : GaugeFixing P} {c : ResidualBases gf}
    {Ψ : List ((ofBases c).fields ι).Point → StateRing} : (ofBases c).IsState V Ψ ↔
      ∃ z e, IsTorsionMonomial c.basisA (HahnSeries.single e z) ∧
        Ψ = PowerSeries.C (hbarMonomial z e ^ Fintype.card ι) • (ofBases c).graphSum V := by
  have h0 : (ofBases c).residualAction (ι := ι) = 0 := funext fun l => by
    convert residualAction_ofBases_eq_zero c l
    rfl
  have h : mul (exponential _ ((ofBases c).freeAction_nil ι)) ((ofBases c).graphSum V) =
      (ofBases c).graphSum V := by
    rw [exponential_eq_exp, freeAction_eq, h0, IntervalWitness.exp_zero, one_mul']
  unfold ResidualSpace.IsState
  rw [h]
  constructor
  · rintro ⟨T, hT, hΨ⟩
    obtain ⟨z, e, hz, rfl⟩ := hasTorsion_ofBases_iff.1 hT
    exact ⟨z, e, hz, hΨ⟩
  · rintro ⟨z, e, hz, hΨ⟩
    exact ⟨_, hasTorsion_ofBases_iff.2 ⟨z, e, hz, rfl⟩, hΨ⟩

/-- A state is a formal function. -/
theorem isState_mem {Ψ : List (W.fields ι).Point → StateRing} (h : W.IsState V Ψ) :
    Ψ ∈ formalFunctions (W.fields ι) StateRing := by
  obtain ⟨z, e, -, rfl⟩ := isState_iff.1 h
  exact Submodule.smul_mem _ _ (state_mem_formalFunctionals _ W)

/-- Its value without fields does not vanish at order zero in the vertices: zero is no state. -/
theorem coeff_isState_nil {Ψ : List (W.fields ι).Point → StateRing} (h : W.IsState V Ψ) :
    PowerSeries.coeff 0 (Ψ []) ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := h
  rw [Pi.smul_apply, mul_nil, exponential_eq_exp, exp_nil, one_mul, smul_eq_mul,
    PowerSeries.coeff_C_mul, graphSum_eq_feynmanState, coeff_zero_feynmanState_empty, mul_one]
  obtain ⟨z, e, rfl, hκ⟩ := hasTorsion_iff.1 hT
  exact pow_ne_zero _ (hbarMonomial_ne_zero (ne_zero_of_isTorsionFactor hκ) e)

end States

section Interval

open IntervalModel IntervalPropagator FreeInterval

variable (β : sideForms 0 (interval leftEnd).N leftEndᶜ 0)
  (α : sideForms 0 (interval leftEnd).N leftEnd 0)

/-- **Example:** the state of the free theory on the interval with the residual fields `t` and `dt`
is `-i ħ` without fields, one on the coordinates of `t` and of the dual of `dt`, and `-β α` on a
`𝔹`-field `β` and an `𝔸`-field `α` at the ends. -/
theorem exists_isState_interval : ∃ Ψ, fields.IsState (free _) Ψ ∧
    Ψ [] = PowerSeries.C (hbarMonomial (-Complex.I) 1) ∧ Ψ coordinates = 1 ∧
      Ψ (ends fields β α) = PowerSeries.C (hbarMonomial
        (-((β.1 (Sum.inr 0 : Ends) ![] : ℂ) * (α.1 (Sum.inl 0 : Ends) ![] : ℂ))) 0) := by
  have h1 (a : (fields.fields Unit).Point) : fields.freeAction Unit [a] = 0 := by
    rcases a with ⟨x | x, v⟩ <;> rfl
  refine ⟨_, ⟨_, hasTorsion_interval.2 rfl, rfl⟩, ?_, ?_, ?_⟩ <;>
    simp only [Fintype.card_unit, pow_one]
  · rw [Pi.smul_apply, mul_nil, exponential_eq_exp, exp_nil, graphSum_nil, mul_one, smul_eq_mul,
      mul_one]
  · have h : fields.freeAction Unit coordinates = PowerSeries.C (hbarMonomial Complex.I (-1)) := by
      refine (congrArg (fun t : ℝ => PowerSeries.C
        (hbarMonomial (Complex.I * (1 * 1 * t : ℝ)) (-1))) actionCoefficient_coordinates).trans ?_
      simp
    rw [Pi.smul_apply, coordinates, mul_exponential_pair _ h1, ← coordinates, graphSum_coordinates,
      h, graphSum_nil, mul_one, zero_add, smul_eq_mul, ← map_mul, hbarMonomial_mul]
    simp [hbarMonomial]
  · have h : fields.freeAction Unit (ends fields β α) = 0 := rfl
    rw [Pi.smul_apply, ends, mul_exponential_pair _ h1, ← ends, graphSum_ends, h, zero_mul,
      add_zero, smul_eq_mul, ← map_mul, hbarMonomial_mul]
    refine congrArg₂ (fun z e => PowerSeries.C (hbarMonomial z e)) ?_ rfl
    linear_combination (β.1 (Sum.inr 0 : Ends) ![] : ℂ) * (α.1 (Sum.inl 0 : Ends) ![] : ℂ) *
      Complex.I_sq

end Interval

/-! ### The vertex variable set to one -/

section Summed

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **There is at most one summed state.** -/
theorem isSummedState_unique {ψ ψ' : List (W.fields ι).Point → LaurentSeries ℂ}
    (h : W.IsSummedState V ψ) (h' : W.IsSummedState V ψ') : ψ = ψ' := by
  obtain ⟨Ψ, hΨ, hψ⟩ := h
  obtain ⟨Ψ', hΨ', hψ'⟩ := h'
  obtain rfl := isState_unique hΨ hΨ'
  exact VertexSumSanity.isValueAtOne_unique hψ hψ'

open Gauge.IsReidemeisterTorsion in
/-- **It exists for theories whose vertices have at least three legs**, as then finitely many graphs
contribute at every power of `ħ`. -/
theorem exists_isSummedState {K : TriangulationB P.M} (hK : K.IsOfClass (𝓡∂ (n + 1)) 1)
    (hcov : ∀ x ∈ P.incl '' P.aPart,
      ∃ s ∈ faces K, x ∈ K.simplex s ∧ K.simplex s ⊆ P.incl '' P.aPart)
    (hV : ∀ t, 3 ≤ V.arity t) : ∃ ψ, W.IsSummedState V ψ :=
  (exists_isNormalisedState (fun _ h => exists_isRelativeTorsion hK hcov (periodsAgree hK) h)
    V.toInteraction hV W).imp fun _ => isSummedState_iff.2

/-- **There is at most one pushforward** for given coordinates and a given Lagrangian subspace. -/
theorem isPushforwardState_unique {M : Bool → W'.Res → W.Res → ℝ}
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)} {φ φ' : List (W'.fields ι).Point → LaurentSeries ℂ}
    (h : W.IsPushforwardState V W' M L φ) (h' : W.IsPushforwardState V W' M L φ') : φ = φ' := by
  obtain ⟨Ψ, Φ, hΨ, hΦ, hφ⟩ := h
  obtain ⟨Ψ', Φ', hΨ', hΦ', hφ'⟩ := h'
  obtain rfl := isState_unique hΨ hΨ'
  obtain rfl := SeriesPushforwardSanity.isSeriesPushforward_unique (coeff_isState_nil hΨ) hΦ.2 hΦ'.2
  exact VertexSumSanity.isValueAtOne_unique hφ hφ'

open Gauge.IsReidemeisterTorsion in
/-- **It exists along every reduction**, over some Lagrangian subspace. -/
theorem exists_isPushforwardState {K : TriangulationB P.M} (hK : K.IsOfClass (𝓡∂ (n + 1)) 1)
    (hcov : ∀ x ∈ P.incl '' P.aPart,
      ∃ s ∈ faces K, x ∈ K.simplex s ∧ K.simplex s ⊆ P.incl '' P.aPart)
    (hV : ∀ t, 3 ≤ V.arity t) {M : Bool → W'.Res → W.Res → ℝ} (hM : IsResidualReduction W W' M) :
    ∃ L φ, W.IsPushforwardState V W' M L φ := by
  obtain ⟨φ, h⟩ := QuantisationTheory.BVBFV.exists_isPushforwardState
    (fun _ h => exists_isRelativeTorsion hK hcov (periodsAgree hK) h) V.toInteraction hV hM
  exact (isPushforwardState_iff.2 h).imp fun _ h => ⟨φ, h⟩

open Classical in
/-- **Along the identity the state is pushed forward to itself.** -/
theorem isPushforwardState_refl {φ : List (W.fields ι).Point → LaurentSeries ℂ} :
    W.IsPushforwardState V W (fun _ t r => if t = r then 1 else 0) ⊥ φ ↔ W.IsSummedState V φ := by
  constructor
  · rintro ⟨Ψ, Φ, hΨ, hΦ, hφ⟩
    obtain rfl := (SeriesPushforwardSanity.isPushforward_refl W (isState_mem hΨ)
      (coeff_isState_nil hΨ)).1 hΦ
    exact ⟨_, hΨ, hφ⟩
  · rintro ⟨Ψ, hΨ, hφ⟩
    exact ⟨Ψ, Ψ, hΨ, (SeriesPushforwardSanity.isPushforward_refl W (isState_mem hΨ)
      (coeff_isState_nil hΨ)).2 rfl, hφ⟩

/-- **Pushforwards compose:** the pushforward of the state, pushed forward along a further
reduction, is the pushforward of the state along the composite. -/
theorem isPushforwardState_trans {M : Bool → W'.Res → W.Res → ℝ} {M' : Bool → W''.Res → W'.Res → ℝ}
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)} {L' : Submodule ℝ (Bool × ι × W'.Res → ℝ)}
    {Ψ : List (W.fields ι).Point → StateRing} {Φ : List (W'.fields ι).Point → StateRing}
    {Φ' : List (W''.fields ι).Point → StateRing} {φ : List (W''.fields ι).Point → LaurentSeries ℂ}
    (hΨ : W.IsState V Ψ) (h : W.IsPushforward W' M L Ψ Φ) (h' : W'.IsPushforward W'' M' L' Φ Φ')
    (hφ : IsValueAtOne Φ' φ) :
    ∃ L'', W.IsPushforwardState V W'' (composeReduction M M') L'' φ := by
  obtain ⟨z, e, hz, rfl⟩ := isState_iff.1 hΨ
  have hz0 := ne_zero_of_isTorsionFactor hz
  obtain ⟨hM, hF, Ψ₀, z₀, d₀, hL, rfl⟩ := isPushforward_iff.1 h
  obtain ⟨hM', -, Ψ₁, z₁, d₁, hL', rfl⟩ := isPushforward_iff.1 h'
  have hz₀ : z₀ ≠ 0 := by
    rintro rfl
    refine fibreConstant_ne_zero (fun x y hy => ?_) ⟨L, hL⟩ (map_zero _)
    rw [componentMatrix_eq]
    exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hM.1 x.1 x.2.2 r hr) y hy
  have h₁ := GluedState.isFibreIntegral_smul ⟨L, hL⟩ (hbarMonomial z⁻¹ (-e))
  rw [monomial_smul_cancel hz0] at h₁
  have h₂ := GluedState.isFibreIntegral_smul ⟨L', hL'⟩ (hbarMonomial z₀⁻¹ (-d₀))
  rw [monomial_smul_cancel hz₀] at h₂
  obtain ⟨L₃, h₃⟩ := GluedState.isFibreIntegral_smul (isFibreIntegral_composeReduction hM hM' h₁
    (GluedState.isFibreIntegral_smul h₂ (hbarMonomial z⁻¹ (-e)))) (hbarMonomial z e)
  rw [HahnSeries.single_mul_single] at h₃
  refine ⟨L₃, _, _, hΨ, isPushforward_iff.2 ⟨isResidualReduction_composeReduction hM hM', hF, _, _,
    _, h₃, ?_⟩, hφ⟩
  simp only [monomial_smul_smul]
  congr 3
  · field_simp
  · ring

/-- The value at one of a monomial in `ħ`. -/
theorem value_eq_single {G : GradedSpace.{0}} {F : List G.Point → StateRing}
    {f : List G.Point → LaurentSeries ℂ} (h : IsValueAtOne F f) {l : List G.Point} {z : ℂ} {e : ℤ}
    (hl : F l = PowerSeries.C (hbarMonomial z e)) : f l = HahnSeries.single e z := by
  ext d
  rw [(h l d).2, finsum_eq_single _ 0 fun K hK => by simp [hl, PowerSeries.coeff_C, hK], hl]
  simp [coeff_hbarMonomial, HahnSeries.coeff_single, eq_comm]

end Summed

section Closed

variable {ι 𝔤 : Type} [Fintype ι] [DecidableEq ι] [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **Pushforwards are closed:** in BF theory of a unimodular Lie algebra the pushforward of the
state solves the modified quantum master equation, with the BV Laplacian of the smaller space and
the boundary operator of the larger one. -/
theorem isFormalImage_isPushforwardState (hn : 1 ≤ n) (b : Basis ι ℝ 𝔤)
    (h𝔤 : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) {M : Bool → W'.Res → W.Res → ℝ}
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)} {φ : List (W'.fields ι).Point → LaurentSeries ℂ}
    (h : W.IsPushforwardState (BFLikeTheory.bf n P.M b) W' M L φ) :
    IsFormalImage (_root_.BVBFV.masterOperator (BFLikeTheory.bf n P.M b).toInteraction
      { W'.gaugeData with eta := W.propagator } P.boundaryOrientation) φ 0 := by
  have hmodel : IsBFOrSplitChernSimons
      (fun P : PolarisedManifold n => (BFLikeTheory.bf n P.M b).toInteraction)
      (fun _ => Set.univ) signConstants := .bf hn b h𝔤
  have hhidden : HiddenFacesVanish (BFLikeTheory.bf n P.M b).toInteraction W.gaugeData :=
    hiddenFacesVanish_bf W.smooth_propagator b
  have h2 := isPushforwardState_iff.1 ⟨L, h⟩
  obtain ⟨Ψ, Φ, hΨ, ⟨hM, hΦ⟩, hφ⟩ := h
  have h1 := isFormalImage_master_pushforwardState hmodel hhidden hM h2
  exact h1

end Closed

section Interval

open IntervalModel IntervalPropagator FreeInterval

variable (β : sideForms 0 (interval leftEnd).N leftEndᶜ 0)
  (α : sideForms 0 (interval leftEnd).N leftEnd 0)

/-- **Example:** the summed state of the free theory on the interval. -/
theorem exists_isSummedState_interval : ∃ ψ, fields.IsSummedState (free _) ψ ∧
    ψ [] = HahnSeries.single 1 (-Complex.I) ∧ ψ coordinates = 1 ∧
      ψ (ends fields β α) = HahnSeries.single 0
        (-((β.1 (Sum.inr 0 : Ends) ![] : ℂ) * (α.1 (Sum.inl 0 : Ends) ![] : ℂ))) := by
  obtain ⟨ψ, h⟩ := exists_isNormalisedState FreeInterval.exists_isRelativeTorsion
    (free _).toInteraction (fun t => isEmptyElim t) fields
  obtain ⟨Ψ, hΨ, hψ⟩ := isSummedState_iff.2 h
  obtain ⟨Ψ', hΨ', h0, h1, h2⟩ := exists_isState_interval β α
  obtain rfl := isState_unique hΨ hΨ'
  exact ⟨ψ, ⟨Ψ, hΨ, hψ⟩, value_eq_single hψ h0,
    (value_eq_single hψ (h1.trans (by simp [hbarMonomial]))).trans HahnSeries.single_zero_one,
    value_eq_single hψ h2⟩

/-- **Example:** when `t` and `dt` are integrated out, the state becomes one without fields and
`(i/ħ) β α` on fields `β` and `α` at the ends. -/
theorem exists_isPushforwardState_interval :
    ∃ L φ, fields.IsPushforwardState (free _) nothing IntervalWitness.acyclicMatrix L φ ∧
      φ [] = 1 ∧ φ (ends nothing β α) = HahnSeries.single (-1)
        (Complex.I * ((β.1 (Sum.inr 0 : Ends) ![] : ℂ) * (α.1 (Sum.inl 0 : Ends) ![] : ℂ))) := by
  obtain ⟨L, φ, h⟩ := FreeInterval.exists_isPushforwardState
  exact ⟨L, φ, h, isPushforwardState_values h β α⟩

end Interval

end FieldTheoryResults.BVBFV.StateSanity

namespace Supplements.StateTests

open BVBFV FieldTheoryResults.BVBFV FieldTheoryResults.BVBFV.ResidualSpace FieldTheoryResults.BVBFV.StateSanity
  QuantisationTheory.BVBFV

open IntervalModel IntervalEdge in
/-- **Example:** for the constant function on the interval, with both ends in `∂₂M`, it is
`(2π) ^ (-1/4) (-i) ^ (1/4)`. -/
theorem hasTorsion_constant {T : LaurentPolynomial ℂ} :
    (IntervalWitness.space 1).HasTorsion T ↔ T = hbarMonomial
      (((2 * Real.pi : ℝ) : ℂ) ^ (-(1 / 4) : ℂ) * (-Complex.I) ^ (1 / 4 : ℂ)) 0 := by
  have hz : phase 1 1 bettiNone =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 / 4) : ℂ) * (-Complex.I) ^ (1 / 4 : ℂ) := by
    simp [phase, phaseExponent, bettiNone, Finset.sum_range_succ]
  have h : (IntervalWitness.space 1).HasTorsion (hbarMonomial (phase 1 1 bettiNone) 0) :=
    hasTorsion_iff.2 ⟨_, _, rfl, IntervalWitness.isTorsionFactor_space 1⟩
  rw [← hz]
  exact ⟨fun h' => hasTorsion_unique h' h, fun h' => h' ▸ h⟩

variable {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P} {ι : Type} [Fintype ι]
  [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **Its value without fields** is at order zero in the vertices the torsion half-density, with one
factor for each component. -/
theorem coeff_isState_nil_eq {T : LaurentPolynomial ℂ} {Ψ : List (W.fields ι).Point → StateRing}
    (h : W.IsState V Ψ) (hT : W.HasTorsion T) :
    PowerSeries.coeff 0 (Ψ []) = T ^ Fintype.card ι := by
  obtain ⟨T', hT', rfl⟩ := h
  obtain rfl := hasTorsion_unique hT hT'
  rw [Pi.smul_apply, mul_nil, exponential_eq_exp, exp_nil, one_mul, smul_eq_mul,
    PowerSeries.coeff_C_mul, graphSum_eq_feynmanState, coeff_zero_feynmanState_empty, mul_one]

section Length

open IntervalEdge IntervalModel IntervalPropagator IntervalWitness Manifold.IntervalForms
  SecondGauge

open private converges_of_bases from Canon.Lemmas.QuantisationTheory.BVBFV.SecondGauge

/-- The theory with the interaction `∫ dt B A`. -/
abbrev lengthTheory : BFLikeTheory 0 (interval Set.univ).M (1 : Unit → ℤ) where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 2
  field _ := ![Sum.inr (), Sum.inl ()]
  coeffDegree _ := 1
  coeff _ := dt
  degree_eq _ := by simp [Fin.sum_univ_two, shiftedDegree]
  isSmooth _ := isSmoothForm_dt
  closed _ := extDeriv_dt
  masterEquation w x q v := by
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    split_ifs
    · refine mul_eq_zero_of_right _ ?_
      have h := wedgeValue_swap ⟨1, dt x⟩ ⟨1, dt x⟩ [] v
      simp only [mul_one, pow_one] at h
      show wedgeValue [⟨1, dt x⟩, ⟨1, dt x⟩] v = 0
      linarith
    · rfl

/-- The boundary field `𝔸` with the values `0` and `1` at the ends, and the coordinate one of the
constant residual field. -/
abbrev endFields : List ((ofBases basesTwo).fields Unit).Point :=
  [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), IntervalBoundary.endFun 0 1,
      IntervalBoundary.isSmoothForm_endFun 0 1, fun _ hy => absurd (Set.mem_univ _) hy⟩,
    ⟨Sum.inl (false, (), ⟨1, (0 : Fin 1)⟩), (1 : ℝ)⟩]

/-- **Example with an interaction:** on the interval with both ends in `∂₁M` and with the vertex
`∫ dt B A` the state is `T_M = (2π) ^ (1/4) (-i) ^ (3/4) ħ` without fields and vertices.  The
boundary field with the values `0` and `1` is `t` at the vertex, where it meets the constant
residual field: at first order the state is `-i/ħ ∫ t dt = -i/(2ħ)` times `T_M`. -/
theorem exists_isState_length : ∃ Ψ, (ofBases basesTwo).IsState lengthTheory Ψ ∧
    PowerSeries.coeff 0 (Ψ []) = hbarMonomial
      (((2 * Real.pi : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (-Complex.I) ^ (3 / 4 : ℂ)) 1 ∧
    PowerSeries.coeff 1 (Ψ endFields) =
      hbarMonomial (-(Complex.I / 2)) (-1) * PowerSeries.coeff 0 (Ψ []) := by
  have h : phase 1 1 bettiBoth =
      ((2 * Real.pi : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (-Complex.I) ^ (3 / 4 : ℂ) := by
    norm_num [phase, phaseExponent, bettiBoth, Finset.sum_range_succ]
  obtain ⟨T, hT⟩ : ∃ T, T = hbarMonomial (phase 1 1 bettiBoth) 1 := ⟨_, rfl⟩
  have hW : (ofBases basesTwo).HasTorsion T := by
    have h' := TorsionFactorSanity.isTorsionFactor_two_ends 1
    rw [pow_one] at h'
    exact hasTorsion_iff.2 ⟨_, 1, hT, (isTorsionFactor_ofBases_iff Unit).2 h'⟩
  obtain ⟨z, e, hz, rfl⟩ := hasTorsion_ofBases_iff.1 hW
  have hΨ := (isState_ofBases_iff (V := lengthTheory)).2 ⟨z, e, hz, rfl⟩
  have h0 := (coeff_isState_nil_eq hΨ hW).trans (pow_one _)
  have hc : FeynmanStateConverges lengthVertex
      (rules basesTwo.gaugeData.chi basesTwo.gaugeData.chiDual gaugeA.propagator)
      (interval Set.univ).orientation (interval Set.univ).boundaryOrientation :=
    converges_of_bases basesTwo lengthVertex
  have h1 := coeff_one_feynmanState basesTwo.gaugeData.chi basesTwo.gaugeData.chiDual
    gaugeA.propagator chiDual_basesTwo fun τ => by
      first
        | (apply hc <;> simp [isGraph_iff]; done)
        | (apply hc; exact (isGraph_iff ..).2 rfl)
  rw [integral_vertexForm 1 gaugeA_right] at h1
  have h2 : (ofBases basesTwo).graphSum lengthTheory endFields = feynmanState lengthVertex
      (rules basesTwo.gaugeData.chi basesTwo.gaugeData.chiDual gaugeA.propagator)
      (interval Set.univ).orientation (interval Set.univ).boundaryOrientation endPair := by
    rw [graphSum_eq_feynmanState]
    rfl
  refine ⟨_, hΨ, h0.trans (hT.trans (by rw [h])), (congrArg (fun t => PowerSeries.coeff 1
    (PowerSeries.C (hbarMonomial z e ^ Fintype.card Unit) * t)) h2).trans ?_⟩
  rw [PowerSeries.coeff_C_mul, h1, h0, Fintype.card_unit, pow_one, mul_comm]
  congr 2
  push_cast
  ring

end Length

end Supplements.StateTests

namespace Supplements.StateTests

open BVBFV BVBFV.FeynmanGraph FieldTheoryResults.BVBFV FieldTheoryResults.BVBFV.ResidualSpace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold (n + 1)} (W : ResidualSpace P) {ι : Type}
  (V : BFLikeTheory (n + 1) P.M (1 : ι → ℤ))

open Classical in
/-- The sum over the connected Feynman graphs. -/
def connectedSum (l : List (W.fields ι).Point) : StateRing :=
  PowerSeries.mk fun k => (k.factorial : ℂ)⁻¹ • ∑ Γ : FeynmanGraph V k (boundaryWord l),
    if Γ.IsConnected then ∑ δ : Γ.Decoration, W.graphWeight Γ δ else 0

/-- The exponent of the state, for one or more fields: the free action of the residual fields and
the connected Feynman graphs. -/
def exponent [DecidableEq ι] : List (W.fields ι).Point → StateRing
  | [] => 0
  | a :: l => W.freeAction ι (a :: l) + connectedSum W V (a :: l)

variable {W V} [Fintype ι] [DecidableEq ι] {Ψ : List (W.fields ι).Point → StateRing}

/-- **The state is an exponential** of the free action and the sum over connected graphs, times its
value without fields. -/
theorem isState_eq_exponential (h : W.IsState V Ψ) (l : List (W.fields ι).Point) :
    Ψ l = Ψ [] * exponential (exponent W V) rfl l := by
  obtain ⟨T, -, rfl⟩ := h
  have hF (b : ℤ) : twist b (W.freeAction ι) = W.freeAction ι := by
    rw [freeAction_eq, twist_of_hasDegree (hasDegree_residualAction W), koszulSign_zero_right,
      one_smul]
  have hC (b : ℤ) : twist b (connectedSum W V) = connectedSum W V := by
    rw [show connectedSum W V = _ from connectedGraphSum_eq W V,
      twist_of_hasDegree (hasDegree_graphClassState W.deg_le _), koszulSign_zero_right, one_smul]
  have h1 : W.graphSum V = W.graphSum V [] • exp (connectedSum W V) :=
    funext (graphSum_eq_mul_exponential W V)
  have h2 : exponential (exponent W V) rfl = exp (W.freeAction ι + connectedSum W V) := by
    refine congrArg (fun f : List (W.fields ι).Point → StateRing => fun l =>
      ∑ m ∈ Finset.range (l.length + 1), ((m.factorial : ℝ)⁻¹) • pow f m l) (funext fun l => ?_)
    rcases l with _ | ⟨a, l⟩ <;> rfl
  rw [h2, exp_add hF hC, exponential_eq_exp, h1, mul_smul', smul_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_nil, exp_nil, mul_one]

/-- **Without fields** it is the exponential of the connected graphs in the variable that counts
vertices. -/
theorem derivative_isState_nil (h : W.IsState V Ψ) :
    PowerSeries.derivative (LaurentPolynomial ℂ) (Ψ []) =
      Ψ [] * PowerSeries.derivative (LaurentPolynomial ℂ) (connectedSum W V []) := by
  obtain ⟨T, -, rfl⟩ := h
  have h2 : mul (exponential _ (W.freeAction_nil ι)) (W.graphSum V) [] = W.graphSum V [] := by
    rw [mul_nil, exponential_eq_exp, exp_nil, one_mul]
  rw [Pi.smul_apply, h2, smul_eq_mul, Derivation.leibniz, derivative_graphSum_nil,
    PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, mul_assoc]
  rfl

end Supplements.StateTests

end
