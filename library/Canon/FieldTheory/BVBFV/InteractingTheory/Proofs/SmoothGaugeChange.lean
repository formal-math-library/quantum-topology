/-
Smooth changes of the propagator keep the normalised state up to an exact term.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.Coordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.SmoothChange
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.GaugeFixings

/-!
# Smooth changes of the propagator

A change of the propagator by a smooth form keeps the normalised state up to an exact term, without
a constant and without conjugation.

## Main results

* `StatementNotions.BVBFV.areEquivalentThrough_id_of_smooth`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Spaces

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}
  {γ : P.PairForm (m + 1)}

/-- The difference of two propagators, if it is a smooth form, meets the conditions on the parts. -/
theorem isRegular_of_propagator_eq_add
    (hγ : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → W'.propagator z = W.propagator z + γ z) :
    IsRegular P univ γ :=
  ⟨hγ.isSmoothFormOn univ, ((isAdmissible_propagator W').vanishes.sub
    (isAdmissible_propagator W).vanishes).congr fun z _ hz => eq_sub_of_add_eq' (he z hz).symm⟩

/-- **The forms of a space whose propagator is moved by a smooth form.** -/
theorem isComplexForms_of_propagator_eq_add (h : IsSameComplex W W' e) (D : SpaceChange W W' e)
    (hγ : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → W'.propagator z = W.propagator z + γ z) :
    IsComplexForms W (W.propagator + γ) (fun r => degreeCast (W.deg r) (W'.chi (e r)).1)
      (fun r => degreeCast (m + 1 + 1 - W.deg r) (W'.chiDual (e r)).1) := by
  have h₁ := isComplexForms_secondSide W D.a D.b (extDeriv_changeFormB h D.chiDual_eq) 1
  have hA : (fun r => (W.chi r + changeFormA D.a r).1) =
      fun r => degreeCast (W.deg r) (W'.chi (e r)).1 := funext fun r => (D.chi_eq r).symm
  have hB : (fun r => (W.chiDual r + (1 : ℝ) • changeFormB D.b r).1) =
      fun r => degreeCast (m + 1 + 1 - W.deg r) (W'.chiDual (e r)).1 :=
    funext fun r => by rw [one_smul]; exact (D.chiDual_eq r).symm
  rw [hA, hB] at h₁
  refine ⟨?_, h₁.chi_mem, h₁.chiDual_mem, h₁.extDeriv_chi, h₁.extDeriv_chiDual, fun x hx w => ?_⟩
  · rw [add_sub_cancel_left]
    exact isRegular_of_propagator_eq_add hγ he
  · exact (DFunLike.congr_fun (extDeriv_congr_of_eqOn (η' := W'.propagator)
      (isOpen_ne_fun continuous_fst continuous_snd) (fun z hz => (he z hz).symm) hx) w).trans
        (extDeriv_propagator_eq h x hx w)

variable {ι : Type} [Fintype ι] {V : Interaction (m + 1) P.M ι}

/-- **The operators of the master equation** of two propagators that differ by a smooth form
agree. -/
theorem masterOperator_eq_of_propagator_eq_add
    (hγ : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → W'.propagator z = W.propagator z + γ z)
    {G : GaugeData (m + 1) P.M P.N} (hG : G.incl = P.incl)
    (F : List (G.variables ι).Point → StateRing) :
    masterOperator V { G with eta := W'.propagator } P.boundaryOrientation F =
      masterOperator V { G with eta := W.propagator } P.boundaryOrientation F := by
  refine masterOperator_withEta_of_negligible hG W.smooth_propagator W'.smooth_propagator
    (fun y => ?_) P.boundaryOrientation F
  have hc := conditions_of_mem_pairForms (isRegular_of_propagator_eq_add hγ he).mem_pairForms
  obtain ⟨γ', h₁, h₂, h₃⟩ := isNegligibleAt_of_boundaryConditions hγ hc.1 hc.2 y
  exact ⟨γ', h₁, h₂, h₃.mono fun z hz hne => by
    rw [Pi.sub_apply, he z hne, add_sub_cancel_left, hz hne]⟩

end Spaces

section Identity

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}
  {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

/-- The identity extends to the identity on formal functionals. -/
theorem extendToResidual_id {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) : extendToResidual G η id F = F := by
  funext l
  refine Eq.trans ?_ (apply_eq_sortingSign_mul_filter hF
    (fun x => (boundaryPart? G η x).isSome) l).symm
  show _ * F (_ ++ _) = _
  rw [map_boundaryInclusion_filterMap]
  simp

end Identity

section GaugeFixings

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {gf gf' : GaugeFixing P} {ι : Type} [Fintype ι]
  [DecidableEq ι] {V : Interaction (m + 1) P.M ι} {c : ResidualBases gf} {γ : P.PairForm (m + 1)}

/-- **A smooth change of the propagator keeps the state up to an exact term**, without a constant
and without conjugation. -/
theorem areEquivalentThrough_id_of_smooth (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hγ : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → gf'.propagator z = gf.propagator z + γ z)
    (hhidden : ∀ (μ : P.PairForm (m + 1)) χ χd,
      IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) μ →
        HiddenFacesVanish V (c.gaugeData.withForms (gf.propagator + μ) χ χd)) :
    AreEquivalentThrough c gf' V id (sumOverGraphs V c gf) (sumOverGraphs V c gf') := by
  classical
  have hc := isSameComplex_transportedBases c gf'
  obtain ⟨D⟩ := nonempty_spaceChange hc
  have hforms := isComplexForms_of_propagator_eq_add hc D hγ he
  obtain ⟨ζ, h₁, h₂, h₃, -, h₅⟩ := hforms.exists_primitive_sub_state (V := V) (a := D.a) (b := D.b)
    D.chi_eq D.chiDual_eq hcme hV hhidden
  have hmaster := fun {G : GaugeData (m + 1) P.M P.N} (hG : G.incl = P.incl) F =>
    masterOperator_eq_of_propagator_eq_add (V := V) (W := ResidualSpace.ofBases c)
      (W' := ResidualSpace.ofBases (transportedBases c gf')) hγ he hG F
  refine ⟨fun F hF hFw => ⟨hF, hFw, fun _ _ _ => rfl, fun _ => rfl,
    fun _ h => h, fun _ => rfl, ?_⟩, ζ, ⟨h₁, h₂⟩, h₃, ?_⟩
  · exact funext fun l => add_left_cancel (congrFun (hmaster
      (G := c.gaugeData.boundaryData gf.propagator) rfl F) l).symm
  · refine (congrArg (_ - ·) (extendToResidual_id
      (isSymmetricFunctional_sumOverGraphs (V := V) c gf).1)).trans
        (Eq.trans ?_ (hmaster (G := c.gaugeData) rfl ζ).symm)
    funext l
    have hD : derivation (residualDifferential (ResidualSpace.ofBases c) ι) ζ l = 0 :=
      congrFun (MasterEquationFree.derivation_eq_zero_of_apply _
        (apply_residualDifferential_eq_zero (ResidualSpace.ofBases c) fun _ _ => rfl) h₁) l
    have h₆ := h₅ l
    rw [hD, mul_zero, add_zero] at h₆
    refine Eq.trans (congrArg (· - feynmanState V c.gaugeData P.orientation
      P.boundaryOrientation l) ?_) h₆.symm
    exact (feynmanState_withForms_congr (G := c.gaugeData) V rfl
      (funext fun r => degreeCast_self _) (funext fun r => degreeCast_self _) l).symm.trans
        (feynmanState_withForms_offDiagonal (G := c.gaugeData) rfl _ _ _ _ he l)

end GaugeFixings

end StatementNotions.BVBFV
