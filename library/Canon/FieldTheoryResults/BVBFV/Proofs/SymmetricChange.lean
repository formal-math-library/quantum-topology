/-
The data between two propagators, and their hidden faces in BF and split Chern–Simons theory.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.LocalisedGaugeFixing
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TestVariation.ShiftedSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Proofs.Class
import Canon.Lemmas.FieldTheoryResults.BVBFV.HiddenFaces

/-!
# The data between two propagators

The propagators of two spaces of residual fields differ by a smooth form and an exact form `dθ`,
singular at the diagonal, and for every function `f` of the first point there is a space with the
propagator `η + d (f θ)`.  In BF theory and, between admissible data, in split Chern–Simons theory
these have no hidden faces.  So the clause on changes of data in the theorem on theories of
Atiyah–Segal type applies to any two admissible data.

## Main results

* `StatementNotions.BVBFV.exists_localised`
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Complex

variable {n : ℕ} {P : PolarisedManifold n} {W₁ W₂ : ResidualSpace P} {g : GaugeFixing P}
  {c : ResidualBases g} {M₁ : Bool → (ResidualSpace.ofBases c).Res → W₁.Res → ℝ}
  {M₂ : Bool → (ResidualSpace.ofBases c).Res → W₂.Res → ℝ} {K₁ : W₁.Res → W₁.Res → ℝ}
  {K₂ : W₂.Res → W₂.Res → ℝ}

/-- **Two reductions to the same cohomological fields** have one complex. -/
theorem isSameComplex_reducedSpace_ofBases
    (hM₁ : IsResidualReduction W₁ (ResidualSpace.ofBases c) M₁)
    (hK₁ : IsReducedKernel W₁ (ResidualSpace.ofBases c) M₁ K₁)
    (hM₂ : IsResidualReduction W₂ (ResidualSpace.ofBases c) M₂)
    (hK₂ : IsReducedKernel W₂ (ResidualSpace.ofBases c) M₂ K₂) :
    IsSameComplex (reducedSpace hM₁ hK₁) (reducedSpace hM₂ hK₂) (Equiv.refl _) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun q a β' β ha hval => ?_⟩
  have hcyc : a ∈ cycles (ResidualSpace.ofBases c) q := ⟨ha, funext fun s =>
    (differentialA_apply _ a s).trans (Finset.sum_eq_zero fun r _ => mul_zero _)⟩
  let γ := cycleForm (ResidualSpace.ofBases c) q ⟨a, hcyc⟩
  have hγ := formA_apply (ResidualSpace.ofBases c) q a
  exact ((isSameComplex_reducedSpace hM₁ hK₁).class_eq q a γ β ha fun x w =>
    ⟨hγ x w, (hval x w).2⟩).trans ((isSameComplex_reducedSpace hM₂ hK₂).class_eq q a γ β' ha
      fun x w => ⟨hγ x w, (hval x w).1⟩).symm

end Complex

section Models

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type}
  {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}

/-- **The data between two propagators**: up to smooth forms these differ by a form `dθ`, and for
all functions `f` of the first point there are data with the propagator `η + d (f θ)`.  Between
admissible data their faces of more than two vertices contribute zero. -/
theorem exists_localised [hd : DecidableEq ι] (h : IsBFOrSplitChernSimons V S C)
    (W W' : ResidualSpace P) :
    ∃ θ : P.PairForm m, IsSmoothOnTwoPoints P θ ∧
      (∃ U ∈ 𝓝ˢ univ, ∃ γ : P.PairForm (m + 1),
        Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
          ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → W'.propagator x = (W.propagator +
            Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ) x + γ x) ∧
      ∀ f : P.M → ℝ, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f → ∃ U : ResidualSpace P,
        (W ∈ S P → W' ∈ S P → HiddenFacesVanishBeyondTwo (V P) U.gaugeData) ∧
          U.propagator = W.propagator +
            Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) fun x => f x.1 • θ x := by
  obtain ⟨g⟩ := nonempty_gaugeFixing P
  obtain ⟨c⟩ := nonempty_residualBases g
  obtain ⟨M, hM⟩ := exists_isResidualReduction_ofBases W c
  obtain ⟨M', hM'⟩ := exists_isResidualReduction_ofBases W' c
  obtain ⟨K, hK⟩ := exists_isReducedKernel hM
  obtain ⟨K', hK'⟩ := exists_isReducedKernel hM'
  obtain ⟨D, hsymm⟩ := exists_spaceChange_symmetricPrimitive
    (isSameComplex_reducedSpace_ofBases hM hK hM' hK')
  have hθ : IsSmoothOnTwoPoints P D.exactPrimitive :=
    isSmoothOnTwoPointsIn_univ_iff.1 D.isAdmissible_exactPrimitive.smooth
  set R := reducedSpace hM hK
  let M₀ : P.PairForm (m + 1) :=
    firstSum R D.a R.chiDual + secondSum R (fun r => R.chi r + changeFormA D.a r) D.b
  have hγ : Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
      (kernelShift W K + M₀ - kernelShift W' K') :=
    ((isSmoothForm_kernelShift W K).add ((isSmoothForm_productSum _ _ _ _).add
      (isSmoothForm_productSum _ _ _ _))).sub (isSmoothForm_kernelShift W' K')
  have he : ∀ x : P.M × P.M, x.1 ≠ x.2 → W'.propagator x = (W.propagator +
      Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.exactPrimitive) x +
        (kernelShift W K + M₀ - kernelShift W' K') x := fun x hx => by
    have h₀ : W'.propagator x + kernelShift W' K' x - (W.propagator x + kernelShift W K x) = M₀ x +
        Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.exactPrimitive x :=
      D.propagator_sub_eq hx
    show _ = W.propagator x + _ + (kernelShift W K x + M₀ x - kernelShift W' K' x)
    rw [← sub_eq_zero] at h₀ ⊢
    rw [← h₀]
    abel
  refine ⟨D.exactPrimitive, hθ, ⟨univ, univ_mem, _, hγ, fun x _ hx => he x hx⟩, fun f hf => ?_⟩
  let U := primitiveShift W (isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2
    hθ).fun_smul (hf.comp contMDiff_fst)))
    (D.isAdmissible_exactPrimitive.vanishes.fun_smul fun x => f x.1) 1
  have hU : U.propagator = W.propagator + Manifold.extDeriv
      ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) fun x => f x.1 • D.exactPrimitive x :=
    congrArg (W.propagator + ·) (one_smul ℝ _)
  refine ⟨U, fun hW hW' => ?_, hU⟩
  cases h with
  | @bf _ _ _ hn 𝔤 _ _ b htr =>
    exact (U.hiddenFacesVanishBeyondTwo_iff_bulkFace (BFLikeTheory.bf (m + 1) P.M b)).2
      fun j E w place x q v => U.bulkFace_bf b E w place x v
  | @splitChernSimons _ _ i₂ 𝔤 _ _ B e hB hb htr =>
    obtain rfl := Subsingleton.elim i₂ hd
    obtain ⟨Q, hQ, hQe⟩ := hsymm rfl (isSymmetricUpToSmooth_add hW (isSmoothForm_kernelShift W K))
      (isSymmetricUpToSmooth_add hW' (isSmoothForm_kernelShift W' K'))
    refine hiddenFacesVanishBeyondTwo_of_edgeLimit even_two two_ne_zero U.smooth_propagator
      (fun _ _ => rfl) fun x hx => ?_
    rw [show U.gaugeData.eta = _ from hU]
    exact exists_symmetricEdgeLimit_localised even_two W.smooth_propagator hW
      hθ (isSymmetricUpToSmooth_congr (isSymmetricUpToSmooth_add hW' hγ.neg) fun x hx =>
        eq_add_neg_of_add_eq (he x hx).symm) hQ hQe hf hx

end Models

end StatementNotions.BVBFV
