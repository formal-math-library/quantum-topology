/-
Changes of the singularity of the propagator.
-/
import Canon.Lemmas.StatementNotions.BVBFV.ConstantTerm.Proofs.Shift
import Canon.Lemmas.StatementNotions.BVBFV.LocalInterior
import Canon.Lemmas.StatementNotions.BVBFV.OffDiagonalFaces
import Canon.Lemmas.StatementNotions.BVBFV.ShiftedFaces
import Canon.FieldTheoryResults.BVBFV.Proofs.ModelChange

/-!
# Changes of the singularity of the propagator

Let the propagator `η` of a residual space change by `d θ`, where `θ` is singular on the diagonal,
and let the hidden faces of all localised changes `η + d (f θ)` contribute zero.  Then the states
along the segment `η + t d θ` satisfy a linear equation, whose constants are the clusters with `θ`
on one edge.  So the state at the end is that at the start up to a constant and a change of data.
With reductions of the residual fields and smooth changes this compares the states of all data that
such changes join.

## Main definitions

* `StatementNotions.BVBFV.AgreeUpToSmooth`: forms on pairs of points with the same singularity.
* `StatementNotions.BVBFV.ChangesTo`: changes of the singularity that can be localised.

## Main results

* `StatementNotions.BVBFV.areEquivalentUpTo_primitiveShift`: exact changes.
* `StatementNotions.BVBFV.areEquivalentUpTo_reducedSpace_of_change`: **states along a change.**
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Singularity

variable {n : ℕ} {P : PolarisedManifold n} {η η₁ η₂ : P.PairForm n}

/-- The forms differ by a smooth form off the diagonal: they have the same singularity. -/
def AgreeUpToSmooth (η η₁ : P.PairForm n) : Prop :=
  ∃ U ∈ 𝓝ˢ univ, ∃ γ : P.PairForm n, Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
    ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → η x = η₁ x + γ x

/-- Forms that agree up to smooth forms differ by one everywhere off the diagonal. -/
theorem AgreeUpToSmooth.exists_eq_add (h : AgreeUpToSmooth η η₁) : ∃ γ : P.PairForm n,
    Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      ∀ x : P.M × P.M, x.1 ≠ x.2 → η x = η₁ x + γ x := by
  obtain ⟨U, hU, γ, hγ, he⟩ := h
  obtain rfl := univ_subset_iff.1 (subset_of_mem_nhdsSet hU)
  exact ⟨γ, hγ, fun x hx => he x ⟨trivial, trivial⟩ hx⟩

theorem AgreeUpToSmooth.refl (η : P.PairForm n) : AgreeUpToSmooth η η :=
  ⟨univ, univ_mem, 0, Manifold.isSmoothForm_zero, fun _ _ _ => (add_zero _).symm⟩

theorem AgreeUpToSmooth.symm (h : AgreeUpToSmooth η η₁) : AgreeUpToSmooth η₁ η := by
  obtain ⟨γ, hγ, he⟩ := h.exists_eq_add
  exact ⟨univ, univ_mem, -γ, hγ.neg, fun x _ hx => eq_add_neg_of_add_eq (he x hx).symm⟩

theorem AgreeUpToSmooth.trans (h : AgreeUpToSmooth η η₁) (h' : AgreeUpToSmooth η₁ η₂) :
    AgreeUpToSmooth η η₂ := by
  obtain ⟨γ, hγ, he⟩ := h.exists_eq_add
  obtain ⟨γ', hγ', he'⟩ := h'.exists_eq_add
  exact ⟨univ, univ_mem, γ' + γ, hγ'.add hγ, fun x _ hx => by
    rw [he x hx, he' x hx, Pi.add_apply, add_assoc]⟩

/-- The same form added to both. -/
theorem AgreeUpToSmooth.add_right (h : AgreeUpToSmooth η η₁) (μ : P.PairForm n) :
    AgreeUpToSmooth (η + μ) (η₁ + μ) := by
  obtain ⟨U, hU, γ, hγ, he⟩ := h
  exact ⟨U, hU, γ, hγ, fun x hx hne => by
    rw [Pi.add_apply, Pi.add_apply, he x hx hne, add_right_comm]⟩

end Singularity

section Shift

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [hι : Fintype ι]
  {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}
  (R : ResidualSpace P) {θ : P.PairForm m}

open Classical in
/-- The propagator itself has no hidden faces. -/
theorem hiddenFacesVanish_of_localised (hlocal : LocalFacesVanish (V P) R.gaugeData θ) :
    HiddenFacesVanish (V P) R.gaugeData := by
  obtain ⟨η, hη, hV⟩ := hlocal (fun _ => 0) contMDiff_const
  refine hiddenFacesVanish_of_boundaryData (η := η) (fun x hx => ?_) hV
  refine ((hη x hx).trans ?_).symm
  exact (congrArg (R.propagator x + ·) ((congrFun (Manifold.extDeriv_smul (0 : ℝ) θ) x).trans
    (zero_smul ℝ _))).trans (add_zero _)

open Classical in
/-- The faces inside with the mark are multiples of the states. -/
theorem markedInteriorSum_of_localised (h : IsBFOrSplitChernSimons V S C)
    {G : GaugeData (m + 1) P.M P.N} (hG : IsStokesGaugeData P G) (hθ : IsSmoothOnTwoPoints P θ)
    (hlocal : LocalFacesVanish (V P) G θ) (K : ℕ) (l : List (G.variables ι).Point) :
    markedInteriorSum (V P) G θ K l = PowerSeries.coeff K (closedClusterSeries (V P) G θ *
      feynmanState (V P) G P.orientation P.boundaryOrientation l) := by
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons h P
  have hU := isUnimodular_of_isBFOrSplitChernSimons h P
  cases h with
  | @bf _ _ i₁ hn 𝔤 _ _ b htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    exact markedInteriorSum_bf b hG hθ rfl K l
  | @splitChernSimons _ i₁ i₂ 𝔤 _ _ B b hB hb htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    obtain rfl : i₂ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    exact markedInteriorSum_splitChernSimons_of_localised B b hcme hU hG hθ hlocal K l

/-- The torsion factor does not depend on the propagator. -/
theorem isTorsionFactor_of_primitiveShift {hθ : IsSmoothOnTwoPoints P θ}
    {hparts : VanishesOnParts P univ θ} {t : ℝ} {κ : LaurentSeries ℂ}
    (h : (primitiveShift R hθ hparts t).IsTorsionFactor ι κ) : R.IsTorsionFactor ι κ := by
  classical
  obtain ⟨R', e, D, rfl⟩ := exists_exactPrimitive_eq R hθ hparts
  obtain ⟨gf, c, M, Ψ₀, κ₀, hM, hΨ, hκ⟩ := h
  refine ⟨gf, c, M, Ψ₀, κ₀, hM, ?_, hκ⟩
  rw [← D.residualAction_exactSpace t]
  exact hΨ

open Classical in
/-- **An exact change of the propagator** all of whose localised versions have no hidden faces
keeps the state up to a constant and a change of data.  On closed manifolds the constant is given by
the closed clusters. -/
theorem areEquivalentUpTo_primitiveShift (h : IsBFOrSplitChernSimons V S C)
    (hθ : IsSmoothOnTwoPoints P θ) (hparts : VanishesOnParts P univ θ)
    (hlocal : LocalFacesVanish (V P) R.gaugeData θ)
    {φ ψ : List (R.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsNormalisedState (V P) R φ)
    (hψ : IsNormalisedState (V P) (primitiveShift R hθ hparts 1) ψ) :
    AreEquivalentUpTo (V P) R.propagator (primitiveShift R hθ hparts 1)
      {z ∈ C ∩ {z | z.coeff 0 = 1} | IsEmpty P.N → IsTimeConstant (fun t =>
        closedClusterSeries (V P) (primitiveShift R hθ hparts t).gaugeData θ) z} φ ψ := by
  have hn := m.succ_ne_zero
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons h P
  have hU := isUnimodular_of_isBFOrSplitChernSimons h P
  have hwords := fun G => hasBoundedWords_of_isBFOrSplitChernSimons h P G
  have hhidden := hiddenFacesVanish_primitiveShift R hθ hparts hlocal
  have hR := hiddenFacesVanish_of_localised R hlocal
  obtain ⟨Φ, ζ, z, w, z₀, hz, hzw, hne, hc, hT, hζ, hζs, hζd, hΦ, heq, hflow⟩ :=
    exists_series_shift h R hθ hparts hhidden fun t G hG hA hη K l =>
      markedInteriorSum_of_localised h hG hθ (hlocal.segment hθ t (fun η => by
        unfold GaugeData.boundaryData
        rw [hG.incl_eq, hA]) hη) K l
  obtain ⟨κ₁, f, hκ₁, hf, rfl⟩ := hφ
  obtain ⟨κ, f', hκ, hf', rfl⟩ := hψ
  obtain rfl : κ = κ₁ := isTorsionFactor_unique (isTorsionFactor_of_primitiveShift R hκ) hκ₁
  have hfb := mem_boundedOrderStates_of_hiddenFacesVanish h hR hf
  have hfb' := mem_boundedOrderStates_of_hiddenFacesVanish h (hhidden 1) hf'
  -- values at one of states are closed
  have hclosed : ∀ {X : ResidualSpace P}, HiddenFacesVanish (V P) X.gaugeData →
      ∀ {g : List (X.gaugeData.variables ι).Point → LaurentSeries ℂ},
        IsValueAtOne (X.state (V P)) g → ∀ c : LaurentSeries ℂ,
          IsFormalImage (masterOperator (V P) X.gaugeData P.boundaryOrientation) (c • g) 0 :=
    fun {X} hX _ hg => isFormalImage_masterOperator_smul_zero P.boundaryOrientation hn
      P.isClopen_aPart h3 (hwords _) (state_mem_formalFunctionals (V P) X)
      (hasWeightBound_state (V P) h3 X) hg (master_state_eq_zero X hn hcme hU hX)
  obtain ⟨f₁, hf₁, hch, hval⟩ := hflow f hfb hf
  replace hch := hch (by simpa using hclosed hR hf 1)
  have h₁ : IsStateChange (V P) (primitiveShift R hθ hparts 1) R.propagator
      (primitiveShift R hθ hparts 1).propagator f f₁ := ⟨hch.1, fun hN => by
    obtain ⟨ξ, hξ, hξd, he⟩ := hch.2 hN
    exact ⟨ξ, hξ, hξd, (BoundaryGerm.isFormalImage_congr (masterOperator_eta_eq_of_isEmpty (W := R)
      (primitiveShift R hθ hparts 1).propagator) ξ _).2 he⟩⟩
  obtain ⟨x, hx, hxd, himage⟩ := exists_isFormalImage_sub_valueAtOne
    (G := (primitiveShift R hθ hparts 1).gaugeData) hn P.isClopen_aPart
    (arity_eq_three_of_isBFOrSplitChernSimons h P) (hwords _) hz hzw
    (hasWeightBound_state (V P) h3 _) hΦ hf' hval hζ hζs hζd heq
  obtain ⟨ξ, hξ, hξd, himage'⟩ := RegularPrimitive.exists_mem_boundedOrderStates_primitive
    (primitiveShift R hθ hparts 1) hn hcme hU (hhidden 1) h3 hx hxd
    (Submodule.sub_mem _ (Submodule.smul_mem _ w hfb') (Submodule.smul_mem _ z₀ hf₁)) himage
  have hexact := isFormalImage_masterOperator_series_smul (primitiveShift R hθ hparts 1)
    (primitiveShift R hθ hparts 1).propagator hn h3 (hwords _) hξ himage' z₀⁻¹
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, mul_comm] at hexact
  obtain ⟨Ω, hΩ⟩ := exists_boundaryEndomorphism_model h (hhidden 1)
  have h₂ := isStateChange_of_exact hn h3 hΩ hf₁ h₁.closed.2 (Submodule.smul_mem _ _ hfb')
    (hclosed (hhidden 1) hf' (w * z₀⁻¹)) (Submodule.smul_mem _ _ hξ)
    (fun l hl => by rw [Pi.smul_apply, hξd l hl, smul_zero]) hexact
  refine ⟨w * z₀⁻¹, ⟨⟨hc.1, hT⟩, hc.2⟩, ?_⟩
  rw [smul_comm]
  exact (h₁.trans hn h3 (hwords _) h₂).series_smul hn h3 (hwords _) κ

end Shift

section Reduced

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [hι : Fintype ι]
  {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}
  {θ : P.PairForm m}

open Classical in
/-- The condition on the localised changes passes to propagators that differ by a smooth form. -/
theorem LocalFacesVanish.of_smooth (h : IsBFOrSplitChernSimons V S C)
    {G G' : GaugeData (m + 1) P.M P.N} (hincl : G.incl = P.incl)
    (hη : IsSmoothOnTwoPoints P G.eta) (hθ : IsSmoothOnTwoPoints P θ)
    (hlocal : LocalFacesVanish (V P) G θ) {γ : P.PairForm (m + 1)}
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (hG : ∀ η, G'.boundaryData η = G.boundaryData η)
    (he : ∀ x : P.M × P.M, x.1 ≠ x.2 → G'.eta x = G.eta x + γ x) :
    LocalFacesVanish (V P) G' θ := fun f hf => by
  obtain ⟨η, hη', hV⟩ := hlocal f hf
  have hs : IsSmoothOnTwoPoints P η := isSmoothOnTwoPointsIn_univ_iff.1
    (((isSmoothOnTwoPointsIn_univ_iff.2 hη).add (((isSmoothOnTwoPointsIn_univ_iff.2 hθ).fun_smul
      (hf.comp contMDiff_fst)).extDeriv isOpen_univ)).congr isOpen_univ fun z _ hz => hη' z hz)
  refine ⟨η + γ, fun x hx => ?_, ?_⟩
  · exact (congrArg (· + γ x) (hη' x hx)).trans ((add_right_comm _ _ _).trans
      (congrArg (· + _) (he x hx).symm))
  · rw [hG]
    exact hiddenFacesVanish_add_smooth h (G := G.boundaryData η) hincl hs hV γ (fun r => r.elim)
      (fun r => r.elim) hγ

variable {W W₀ W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}
  {η : P.PairForm (m + 1)}

/-- **A change of the singularity** of the propagator of `W` to that of `η`: up to smooth forms it
is an exact form, all of whose localised versions have no hidden faces. -/
def ChangesTo [DecidableEq ι] (V : Interaction (m + 1) P.M ι) (W : ResidualSpace P)
    (η : P.PairForm (m + 1)) : Prop :=
  ∃ θ : P.PairForm m, IsSmoothOnTwoPoints P θ ∧ VanishesOnParts P univ θ ∧
    LocalFacesVanish V W.gaugeData θ ∧ AgreeUpToSmooth η
      (W.propagator + Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ)

/-- The end of an exact change has the singularity of the propagator with the exact form added. -/
theorem agreeUpToSmooth_primitiveShift (h : AgreeUpToSmooth η W.propagator)
    (hθ : IsSmoothOnTwoPoints P θ) (hparts : VanishesOnParts P univ θ) :
    AgreeUpToSmooth (η + Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ)
      (primitiveShift W hθ hparts 1).propagator :=
  (h.add_right _).trans (by
    rw [← one_smul ℝ (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ)]
    exact .refl _)

open Classical in
/-- The condition on localised changes sees the singularity only. -/
theorem LocalFacesVanish.of_agree (h : IsBFOrSplitChernSimons V S C)
    (hθ : IsSmoothOnTwoPoints P θ) (hlocal : LocalFacesVanish (V P) W.gaugeData θ)
    (hη : AgreeUpToSmooth W₀.propagator W.propagator) :
    LocalFacesVanish (V P) W₀.gaugeData θ := by
  obtain ⟨γ, hγ, he⟩ := hη.exists_eq_add
  exact hlocal.of_smooth h rfl W.smooth_propagator hθ hγ (fun _ => rfl) he

open Classical in
/-- Hidden faces see the singularity only. -/
theorem hiddenFacesVanish_of_agree (h : IsBFOrSplitChernSimons V S C)
    (hW : HiddenFacesVanish (V P) W.gaugeData)
    (hη : AgreeUpToSmooth W₀.propagator W.propagator) :
    HiddenFacesVanish (V P) W₀.gaugeData := by
  obtain ⟨γ, hγ, he⟩ := hη.exists_eq_add
  exact hiddenFacesVanish_of_boundaryData he (hiddenFacesVanish_add_smooth h
    (G := W.gaugeData.boundaryData W.propagator) rfl W.smooth_propagator
    ((hiddenFacesVanish_boundaryData_iff _).2 hW) γ (fun r => r.elim) (fun r => r.elim) hγ)

/-- The kernel of a reduction does not see the propagator. -/
theorem isReducedKernel_primitiveShift (hK : IsReducedKernel W W' M K)
    (hθ : IsSmoothOnTwoPoints P θ) (hparts : VanishesOnParts P univ θ) :
    IsReducedKernel (primitiveShift W hθ hparts 1) W' M K :=
  ⟨hK.deg_eq, hK.homotopy, hK.image_true, hK.image_false⟩

open Classical in
/-- **An exact change of a reduced space** keeps the state up to a constant and a change of data. -/
theorem areEquivalentUpTo_reducedSpace_primitiveShift (h : IsBFOrSplitChernSimons V S C)
    (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K)
    (hθ : IsSmoothOnTwoPoints P θ) (hparts : VanishesOnParts P univ θ)
    (hlocal : LocalFacesVanish (V P) W.gaugeData θ)
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsNormalisedState (V P) (reducedSpace hM hK) φ)
    (hψ : IsNormalisedState (V P) (reducedSpace (W := primitiveShift W hθ hparts 1) hM
      (isReducedKernel_primitiveShift hK hθ hparts)) ψ) :
    AreEquivalentUpTo (V P) (reducedSpace hM hK).propagator
      (reducedSpace (W := primitiveShift W hθ hparts 1) hM
        (isReducedKernel_primitiveShift hK hθ hparts))
      {z ∈ C ∩ {z | z.coeff 0 = 1} | IsEmpty P.N → IsTimeConstant (fun t => closedClusterSeries
        (V P) (primitiveShift (reducedSpace hM hK) hθ hparts t).gaugeData θ) z} φ ψ := by
  have key : ∀ η : P.PairForm (m + 1), η = (reducedSpace hM hK).propagator +
      (1 : ℝ) • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ →
      ∀ h₁ h₂ h₃ h₄ h₅, IsNormalisedState (V P) { reducedSpace hM hK with
        propagator := η
        smooth_propagator := h₁
        propagator_aPart := h₂
        propagator_bPart := h₃
        extDeriv_propagator := h₄
        propagator_sphere := h₅ } ψ →
      AreEquivalentUpTo (V P) (reducedSpace hM hK).propagator { reducedSpace hM hK with
        propagator := η
        smooth_propagator := h₁
        propagator_aPart := h₂
        propagator_bPart := h₃
        extDeriv_propagator := h₄
        propagator_sphere := h₅ } {z ∈ C ∩ {z | z.coeff 0 = 1} | IsEmpty P.N → IsTimeConstant
          (fun t => closedClusterSeries (V P)
            (primitiveShift (reducedSpace hM hK) hθ hparts t).gaugeData θ) z} φ ψ := by
    rintro _ rfl _ _ _ _ _ hψ
    exact areEquivalentUpTo_primitiveShift (reducedSpace hM hK) h hθ hparts
      (hlocal.of_smooth h rfl W.smooth_propagator hθ (isSmoothForm_kernelShift W K) (fun η => rfl)
        fun _ _ => rfl) hφ hψ
  exact key _ (add_right_comm _ _ _) _ _ _ _ _ hψ

open Classical in
/-- **States along a change of the singularity of the propagator**: the state of a reduced space is
the state there up to a constant and a change of data. -/
theorem areEquivalentUpTo_reducedSpace_of_change (h : IsBFOrSplitChernSimons V S C)
    (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K)
    (hW' : HiddenFacesVanish (V P) W'.gaugeData) (hchange : ChangesTo (V P) W W'.propagator)
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsNormalisedState (V P) (reducedSpace hM hK) φ) (hψ : IsNormalisedState (V P) W' ψ) :
    AreEquivalentUpTo (V P) (reducedSpace hM hK).propagator W' (C ∩ {z | z.coeff 0 = 1}) φ ψ := by
  obtain ⟨θ, hθ, hparts, hlocal, hη⟩ := hchange
  obtain ⟨γ, hγ, he⟩ :=
    (hη.trans (agreeUpToSmooth_primitiveShift (.refl _) hθ hparts)).exists_eq_add
  have hK' := isReducedKernel_primitiveShift hK hθ hparts
  obtain ⟨φ₁, hφ₁⟩ := exists_isNormalisedState_model
    (reducedSpace (W := primitiveShift W hθ hparts 1) hM hK') h
  obtain ⟨z, ⟨hz, hzf⟩, h₁⟩ :=
    areEquivalentUpTo_reducedSpace_primitiveShift h hM hK hθ hparts hlocal hφ hφ₁
  have h₂ := (isStateChange_of_smooth (W := primitiveShift W hθ hparts 1) hM hK' h
    (hiddenFacesVanish_primitiveShift W hθ hparts hlocal 1) hW' hγ he hφ₁ hψ).2
  have hn := m.succ_ne_zero
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  have hwords := hasBoundedWords_of_isBFOrSplitChernSimons h P W'.gaugeData
  exact ⟨z, ⟨hz.1, hzf⟩, (isStateChange_of_reducedSpace (W := primitiveShift W hθ hparts 1) hM hK'
    h₁).trans hn h3 hwords (h₂.series_smul hn h3 hwords z)⟩

end Reduced

end StatementNotions.BVBFV
