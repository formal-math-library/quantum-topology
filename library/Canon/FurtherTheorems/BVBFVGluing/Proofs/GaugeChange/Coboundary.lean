/-
A smooth change of the propagator adds a coboundary to the sum over graphs.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SmoothGaugeChange
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.AllHiddenFaces
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.ClosedFunctions
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.FlowPrimitive

/-!
# A smooth change of the propagator adds a coboundary

If the propagators of two gauge fixings differ by a form smooth on all pairs of points, their sums
over graphs, in transported bases, differ by a value of the operator of the master equation.  On a
manifold of dimension one the propagators differ by the products that go with the change of the
representatives and by a closed function, which is such a product, too.

## Main results

* `FurtherTheorems.BVBFVGluing.exists_coboundary_of_smooth`
* `FurtherTheorems.BVBFVGluing.exists_isNormalisedFeynmanState_add`: the normalised states.
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open _root_.BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV StatementNotions.BVBFV

section Points

variable {P : PolarisedManifold 0} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}
  (h : IsSameComplex W W' e) {γ : P.PairForm 0}
  (hγ : IsSmoothForm ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) γ)
  (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → W'.propagator z = W.propagator z + γ z)

include h hγ he in
/-- **The forms of two spaces on one complex over a boundary of points** differ by primitives, if
the propagators differ by a smooth function. -/
theorem exists_primitives_eq_of_points : ∃ (a : PrimitivesA W) (b : PrimitivesB W),
    (∀ r, degreeCast (W.deg r) (W'.chi (e r)).1 = (W.chi r).1 + (changeFormA a r).1) ∧
      (∀ r, degreeCast (0 + 1 - W.deg r) (W'.chiDual (e r)).1 =
        (W.chiDual r).1 + (changeFormB b r).1) ∧
      W.propagator + γ = W.propagator + firstSum W a W.chiDual +
        secondSum W (fun r => W.chi r + changeFormA a r) b := by
  obtain ⟨a, ha₀⟩ := exists_primitivesA h
  obtain ⟨b, hb₀⟩ := exists_primitivesB h
  have ha : ∀ r, degreeCast (W.deg r) (W'.chi (e r)).1 = (W.chi r).1 + (changeFormA a r).1 :=
    fun r => (ha₀ r).trans (add_assoc _ _ _)
  have hb : ∀ s, degreeCast (0 + 1 - W.deg s) (W'.chiDual (e s)).1 =
      (W.chiDual s).1 + (changeFormB b s).1 :=
    fun s => (hb₀ s).trans (add_assoc _ _ _)
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = W.propagator + firstSum W a W.chiDual +
      secondSum W (fun r => W.chi r + changeFormA a r) b := ⟨_, rfl⟩
  have h₁ : IsComplexForms W η₁ (fun r => degreeCast (W.deg r) (W'.chi (e r)).1)
      fun r => degreeCast (0 + 1 - W.deg r) (W'.chiDual (e r)).1 := by
    have := isComplexForms_secondSide W a b (extDeriv_changeFormB h hb) 1
    simp only [one_smul] at this
    rwa [funext ha, funext hb, hη₁]
  have hγr : IsRegular P univ γ := ⟨hγ.isSmoothFormOn univ,
    ((isAdmissible_propagator W').vanishes.sub (isAdmissible_propagator W).vanishes).congr
      fun z _ hz => eq_sub_of_add_eq' (he z hz).symm⟩
  have hμ : IsRegular P univ (W.propagator + γ - η₁) := by
    rw [← sub_sub_sub_cancel_right _ η₁ W.propagator, add_sub_cancel_left]
    exact hγr.sub h₁.isRegular_sub
  have hμs := hμ.smooth.isSmoothForm
  obtain ⟨a₁, h0, e₁⟩ := exists_closedPrimitives_eq_of_points W hμ.mem_pairForms
    (extDeriv_eq_zero_of_offDiagonal hμs fun x hx => ContinuousAlternatingMap.ext fun w => by
      have := extDeriv_add_smul_eq h₁.smooth_eta hμs 1 hx w
      rw [one_smul, add_sub_cancel, one_mul, h₁.extDeriv_eta x hx w] at this
      exact left_eq_add.1 (((DFunLike.congr_fun (extDeriv_congr_of_eqOn (η' := W'.propagator)
        (isOpen_ne_fun continuous_fst continuous_snd) (fun z hz => (he z hz).symm) hx) w).trans
          (extDeriv_propagator_eq h x hx w)).symm.trans this))
  have hchange : ∀ r, changeFormA (a + a₁) r = changeFormA a r := fun r => by
    rw [changeFormA_add, h0, add_zero]
  refine ⟨a + a₁, b, fun r => (ha r).trans (by rw [hchange]), hb, ?_⟩
  have hsum : firstSum W (a + a₁) W.chiDual =
      firstSum W a W.chiDual + firstSum W a₁ W.chiDual := productSum_add_left _ _ _ _ _
  rw [hsum, show (fun r => W.chi r + changeFormA (a + a₁) r) =
    fun r => W.chi r + changeFormA a r from funext fun r => by rw [hchange],
    eq_add_of_sub_eq' e₁, hη₁]
  abel

end Points

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P} {ι : Type} [Fintype ι]
  [DecidableEq ι] {V : Interaction n P.M ι} {c : ResidualBases gf} {γ : P.PairForm n}

/-- A smooth change of the propagator changes the sum over graphs by a value of the operator of the
master equation with the derivation by the differential. -/
theorem exists_primitive_of_smooth (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanishBeyondTwo V c.gaugeData)
    (h0 : n = 0 → TwoVertexFacesVanish V c.gaugeData)
    (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → gf'.propagator z = gf.propagator z + γ z) :
    let W := ResidualSpace.ofBases c
    let W' := ResidualSpace.ofBases (transportedBases c gf')
    ∃ ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing, ∀ l,
      masterOperator V W.gaugeData P.boundaryOrientation ζ l +
          constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
            derivation (residualDifferential W ι) ζ l =
        feynmanState V (W.gaugeData.withForms (W.propagator + γ)
            (fun r => degreeCast (W.deg r) (W'.chi r).1)
            fun r => degreeCast (n + 1 - W.deg r) (W'.chiDual r).1)
            P.orientation P.boundaryOrientation l -
          feynmanState V W.gaugeData P.orientation P.boundaryOrientation l := by
  classical
  intro W W'
  have hc := isSameComplex_transportedBases c gf'
  have hh : ∀ μ : P.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ → ∀ χ χd,
      HiddenFacesVanish V (W.gaugeData.withForms (W.propagator + μ) χ χd) := fun μ hμ χ χd =>
    hiddenFacesVanish_add_smooth (G := c.gaugeData) rfl gf.isPropagator.1 hcme hV hhidden h0 hμ χ χd
  cases n with
  | zero =>
    obtain ⟨a, b, ha, hb, e⟩ := exists_primitives_eq_of_points hc hγ he
    obtain ⟨ζ, h₁, h₂⟩ := exists_primitive_changeForms_of_all W a b hcme hV
      (extDeriv_changeFormB hc hb) hh
    exact ⟨ζ, h₁, fun l => (h₂ l).trans (congrArg (· - _) (feynmanState_withForms_congr
      (G := W.gaugeData) V e.symm (funext fun r => (ha r).symm) (funext fun r => (hb r).symm) l))⟩
  | succ m =>
    obtain ⟨D⟩ := nonempty_spaceChange hc
    obtain ⟨ζ, h₁, -, -, -, h₂⟩ := (isComplexForms_of_propagator_eq_add hc D hγ
      he).exists_primitive_sub_state (V := V) (a := D.a) (b := D.b) D.chi_eq D.chiDual_eq hcme hV
        fun μ χ χd hμ => hh μ hμ χ χd
    exact ⟨ζ, h₁, h₂⟩

/-- **A smooth change of the propagator** adds a coboundary to the sum over graphs. -/
theorem exists_coboundary_of_smooth (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanishBeyondTwo V c.gaugeData)
    (h0 : n = 0 → TwoVertexFacesVanish V c.gaugeData)
    (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → gf'.propagator z = gf.propagator z + γ z) :
    ∃ ζ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing, ∀ l,
      masterOperator V c.gaugeData P.boundaryOrientation ζ l =
        feynmanState V (transportedBases c gf').gaugeData P.orientation P.boundaryOrientation l -
          feynmanState V c.gaugeData P.orientation P.boundaryOrientation l := by
  classical
  obtain ⟨ζ, h₁, h₂⟩ := exists_primitive_of_smooth hcme hV hhidden h0 hγ he
  refine ⟨ζ, h₁, fun l => ?_⟩
  have hD : derivation (residualDifferential (ResidualSpace.ofBases c) ι) ζ l = 0 :=
    congrFun (MasterEquationFree.derivation_eq_zero_of_apply _
      (apply_residualDifferential_eq_zero (ResidualSpace.ofBases c) fun _ _ => rfl) h₁) l
  have h₃ := h₂ l
  rw [hD, mul_zero, add_zero] at h₃
  refine h₃.trans (congrArg (· - feynmanState V c.gaugeData P.orientation
    P.boundaryOrientation l) ?_)
  exact ((feynmanState_withForms_congr (G := c.gaugeData) V rfl
    (funext fun r => degreeCast_self _) (funext fun r => degreeCast_self _) l).symm.trans
      (feynmanState_withForms_offDiagonal (G := c.gaugeData) rfl _ _ _ _ he l)).symm

omit [DecidableEq ι] in
/-- **States that differ by a coboundary**: if the sums over graphs do, so do the normalised
states. -/
theorem exists_isNormalisedFeynmanState_add (c' : ResidualBases gf')
    {ζ : List (c.gaugeData.variables ι).Point → StateRing}
    (hζ : ζ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    (h : ∀ l, masterOperator V c.gaugeData P.boundaryOrientation ζ l =
      feynmanState V (transportedBases c gf').gaugeData P.orientation P.boundaryOrientation l -
        feynmanState V c.gaugeData P.orientation P.boundaryOrientation l)
    {ψ : List (c.gaugeData.variables ι).Point → StateRing} (hψ : IsNormalisedFeynmanState V c c ψ) :
    ∃ φ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing,
      IsNormalisedFeynmanState V c c'
        (ψ + masterOperator V c.gaugeData P.boundaryOrientation φ) := by
  obtain ⟨e, z, ht, rfl⟩ := hψ
  rw [comap_transition_feynmanState c c rfl rfl rfl
    (feynmanStateConverges (ResidualSpace.ofBases c) V)]
  refine ⟨constantCoefficient z e • ζ, Submodule.smul_mem _ _ hζ, e, z, ht, ?_⟩
  rw [comap_transition_feynmanState_transported c c' V, StateScaling.masterOperator_smul,
    ← smul_add]
  refine congrArg _ (funext fun l => ?_)
  rw [Pi.add_apply, h l, add_sub_cancel]

end FurtherTheorems.BVBFVGluing

end
