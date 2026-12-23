/-
Singular changes of the propagator keep the state of split Chern-Simons theory up to equivalence.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.FramingFactor
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.LocalisedGaugeFixing
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Proofs.Solution
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Proofs.GaugeFixings
import Canon.Lemmas.StatementNotions.BVBFV.LocalConditions
import Canon.Lemmas.StatementNotions.BVBFV.LocalFaces
import Canon.Lemmas.StatementNotions.BVBFV.LocalInterior
import Canon.Lemmas.StatementNotions.BVBFV.ShiftedFaces

/-!
# Singular changes of the propagator

Two gauge fixings whose propagators differ by `d θ` and a smooth form, where `θ` may be singular on
the diagonal, give equivalent states of split Chern–Simons theory, if the hidden faces stay zero
under all changes `d (f θ)` with `f` a smooth function of the first point.

## Main results

* `StatementNotions.BVBFV.exists_spaceChange_of_primitive`
* `StatementNotions.BVBFV.haveEquivalentStates_of_isFreeChange`: **the states along a change.**
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- **A change with a given singularity**: if two propagators differ by `dθ` and a smooth form,
then there is a change between their spaces whose exact part has the primitive `θ` up to a smooth
form. -/
theorem exists_spaceChange_of_primitive {m : ℕ} {P : PolarisedManifold (m + 1)}
    {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res} (h : IsSameComplex W W' e) {θ : P.PairForm m}
    (hθ : IsSmoothOnTwoPoints P θ) (hparts : VanishesOnParts P univ θ) {γ : P.PairForm (m + 1)}
    (hγ : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → W'.propagator z = (W.propagator +
      extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ) z + γ z) :
    ∃ (D : SpaceChange W W' e) (μ : P.PairForm m),
      IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) μ ∧ D.exactPrimitive = θ + μ := by
  obtain ⟨a₀, ha₀⟩ := exists_primitivesA h
  obtain ⟨b, hb₀⟩ := exists_primitivesB h
  have ha : ∀ r, degreeCast (W.deg r) (W'.chi (e r)).1 = (W.chi r).1 + (changeFormA a₀ r).1 :=
    fun r => (ha₀ r).trans (add_assoc _ _ _)
  have hb : ∀ s, degreeCast (m + 1 + 1 - W.deg s) (W'.chiDual (e s)).1 =
      (W.chiDual s).1 + (changeFormB b s).1 :=
    fun s => (hb₀ s).trans (add_assoc _ _ _)
  have hθa : IsAdmissible P univ θ := ⟨isSmoothOnTwoPointsIn_univ_iff.2 hθ, hparts⟩
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : P.PairForm (m + 1), S₀ =
    firstSum W a₀ W.chiDual + secondSum W W.chi b + firstSum W a₀ (changeFormB b) := ⟨_, rfl⟩
  have hS : S₀ ∈ pairForms P (m + 1) := hS₀ ▸ Submodule.add_mem _ (Submodule.add_mem _
    (productSum_mem _ _ _ _) (productSum_mem _ _ _ _)) (productSum_mem _ _ _ _)
  -- the smooth part satisfies the conditions and, less the products, is closed
  have hγr : IsRegular P univ γ := isRegular_of_propagator_eq_add
    (W := primitiveShift W hθ hparts 1) hγ fun z hz => (he z hz).trans
      (congrArg (fun μ => W.propagator z + μ + γ z) (one_smul ℝ _).symm)
  have hσ : γ - S₀ ∈ pairForms P (m + 1) := Submodule.sub_mem _ hγr.mem_pairForms hS
  have hσs : IsSmoothFormOn ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) univ (γ - S₀) :=
    (isRegular_of_mem_pairForms hσ).smooth
  have hσd : extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (γ - S₀) = 0 := funext fun z => by
    refine eq_of_eq_offDiagonal isOpen_univ (hσs.extDeriv isOpen_univ) isSmoothFormOn_zero
      (fun z _ hne => ?_) (mem_univ z)
    have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
    have hU : IsOpen ((univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2}) :=
      isOpen_inter_offDiagonal isOpen_univ
    have h₁ := extDeriv_spaceDifference_eq_zero h ha hb hS₀ z hne
    rw [extDeriv_congr_of_eqOn
        (η' := γ - S₀ + extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ) hU (fun y hy => ?_) hz,
      (hσs.mono inter_subset_left).extDeriv_add (hθa.smooth.1.extDeriv hU) hz,
      extDeriv_extDeriv_apply hU hθa.smooth.1 hz, add_zero] at h₁
    · exact h₁
    · rw [Pi.sub_apply, Pi.sub_apply, he y hy.2]
      simp only [Pi.sub_apply, Pi.add_apply]
      abel
  obtain ⟨a₁, h0, ν, hν, hσν⟩ := exists_closedPrimitives_eq W hσ hσd
  have hmidr := isRegular_of_mem_pairForms
    (productSum_mem (fun r => kernelSign W r * (-1) ^ W.deg r) a₁ b m)
  have hνr := isRegular_of_mem_pairForms hν
  have hchange : ∀ r, changeFormA (a₀ + a₁) r = changeFormA a₀ r := fun r => by
    rw [changeFormA_add, h0, add_zero]
  refine ⟨⟨a₀ + a₁, b, θ + (ν + middleSum W a₁ b), hθa.add (hνr.add hmidr).isAdmissible,
    fun r => (ha r).trans (by rw [hchange]), hb, fun z hne => ?_⟩, ν - middleSum W a₀ b, ?_, ?_⟩
  · have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
    rw [(hθa.smooth.1.extDeriv_add ((hνr.add hmidr).smooth.mono inter_subset_left) hz).trans
      (congrArg₂ (· + ·) rfl (hνr.smooth.extDeriv_add hmidr.smooth (mem_univ z)))]
    refine spaceDifference_eq a₀ hσν (extDeriv_middleSum_closed W h0 b z) ?_
    rw [← hS₀, Pi.sub_apply, Pi.sub_apply, he z hne]
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  · exact ((isRegular_of_mem_pairForms hν).smooth.sub (isRegular_of_mem_pairForms
      (productSum_mem (fun r => kernelSign W r * (-1) ^ W.deg r) a₀ b m)).smooth).isSmoothForm
  · show θ + (ν + middleSum W a₁ b) - middleSum W (a₀ + a₁) b = θ + (ν - middleSum W a₀ b)
    rw [show middleSum W (a₀ + a₁) b = middleSum W a₀ b + middleSum W a₁ b from
      productSum_add_left _ _ _ _ _]
    abel

/-- At the start of a change free of anomalies smooth forms create no hidden faces, if this is so
for all gauge fixings without hidden faces. -/
theorem IsFreeChange.hasSmoothShifts {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι]
    [DecidableEq ι] {V : Interaction (m + 1) P.M ι} {g g' : GaugeFixing P} (h : IsFreeChange V g g')
    (hV : ∀ U : GaugeFixing P, (∀ c : ResidualBases U, HiddenFacesVanish V c.gaugeData) →
      HasSmoothShifts V U) : HasSmoothShifts V g := by
  obtain ⟨θ, -, -, hf⟩ := h
  obtain ⟨U, hU, hc⟩ := hf (fun _ => 0) contMDiff_const
  have h0 : U.propagator = g.propagator := hU.trans ((congrArg (g.propagator + ·)
    ((Manifold.extDeriv_smul (0 : ℝ) θ).trans (zero_smul ℝ _))).trans (add_zero _))
  exact fun c μ χ χd hμ => (congrArg (fun η => HiddenFacesVanish V (c.gaugeData.withForms (η + μ) χ
    χd)) h0).mp (hV U hc (transportedBases c U) μ χ χd hμ)

section ChernSimons

variable {ι : Type} [Fintype ι] [hd : DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {P : PolarisedManifold 2} (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
  (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
  (htr : ∀ z : 𝔤, ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), z⁆ = 0)
  (hcme : (Interaction.splitChernSimons P.M B e).SatisfiesCME)
  (hU : (Interaction.splitChernSimons P.M B e).IsUnimodular) {θ : P.PairForm 1}
  (hθ : IsSmoothOnTwoPoints P θ)

include hB htr hcme hU hθ

/-- The condition on the localised changes does not see smooth forms. -/
theorem LocalFacesVanish.add_smooth {G : GaugeData 2 P.M P.N} (hG : G.incl = P.incl)
    (hη : IsSmoothOnTwoPoints P G.eta)
    (hlocal : LocalFacesVanish (Interaction.splitChernSimons P.M B e) G θ) {μ : P.PairForm 1}
    (hμ : IsSmoothForm ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) μ) :
    LocalFacesVanish (Interaction.splitChernSimons P.M B e) G (θ + μ) := fun f hf => by
  obtain ⟨η, hη', hV⟩ := hlocal f hf
  have hθ' := isSmoothOnTwoPointsIn_univ_iff.2 hθ
  have hf' : ContMDiff ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) 𝓘(ℝ) ∞ fun x : P.M × P.M => f x.1 :=
    hf.comp contMDiff_fst
  have hμ' : IsSmoothForm ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1)))
      (fun x => f x.1 • μ x : P.PairForm 1) :=
    ((hμ.isSmoothFormOn _).fun_smul hf' (subset_univ _)).isSmoothForm
  have hs : IsSmoothOnTwoPoints P η := isSmoothOnTwoPointsIn_univ_iff.1
    (((isSmoothOnTwoPointsIn_univ_iff.2 hη).add ((hθ'.fun_smul hf').extDeriv isOpen_univ)).congr
      isOpen_univ fun z _ hz => hη' z hz)
  refine ⟨η + extDeriv ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) (fun x => f x.1 • μ x : P.PairForm 1),
    fun x hx => ?_, ?_⟩
  · have hz : x ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ x, hx⟩
    have hsum := (hθ'.fun_smul hf').1.extDeriv_add
      ((hμ'.isSmoothFormOn univ).mono inter_subset_left) hz
    refine (congrArg (· + _) (hη' x hx)).trans ((add_assoc _ _ _).trans
      (congrArg (G.eta x + ·) (hsum.symm.trans ?_)))
    exact congrArg (fun θ' : P.PairForm 1 => extDeriv ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) θ' x)
      (funext fun y => (smul_add _ _ _).symm)
  · exact hiddenFacesVanish_splitChernSimons_add_smooth B e hB htr hcme hU
      (G := G.boundaryData η) hG hs hV hμ'.extDeriv (fun r => r.elim) (fun r => r.elim)

/-- **The states of split Chern–Simons theory in two gauge fixings are equivalent** if the
propagator changes by `dθ` and a smooth form, and all localised changes `d (f θ)` keep the hidden
faces zero. -/
theorem haveEquivalentStates_of_change {g g' : GaugeFixing P} (c : ResidualBases g)
    (hparts : VanishesOnParts P univ θ)
    (hlocal : LocalFacesVanish (Interaction.splitChernSimons P.M B e) c.gaugeData θ)
    {γ : P.PairForm 2} (hγ : IsSmoothForm ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) γ)
    (he : ∀ z : P.M × P.M, z.1 ≠ z.2 → g'.propagator z =
      (g.propagator + extDeriv ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) θ) z + γ z) :
    HaveEquivalentStates (m := 1) (Interaction.splitChernSimons P.M B e) g g' := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨D, μ, hμ, hD⟩ := exists_spaceChange_of_primitive (m := 1) (W := ResidualSpace.ofBases c)
    (W' := ResidualSpace.ofBases (transportedBases c g')) (isSameComplex_transportedBases c g')
    hθ hparts hγ he
  have hL : IsSmoothOnTwoPoints P D.exactPrimitive :=
    isSmoothOnTwoPointsIn_univ_iff.1 D.isAdmissible_exactPrimitive.smooth
  have hlocal' : LocalFacesVanish (Interaction.splitChernSimons P.M B e) c.gaugeData
      D.exactPrimitive := hD ▸ LocalFacesVanish.add_smooth B e hB htr hcme hU hθ rfl
        g.isPropagator.1 hlocal hμ
  have hhidden := hiddenFacesVanish_primitiveShift
    (V := fun P => Interaction.splitChernSimons P.M B e) (ResidualSpace.ofBases c) hL
    D.isAdmissible_exactPrimitive.vanishes hlocal'
  obtain ⟨Z, z, -, -, -, hu, hz, -, ξ, hξ, hξs, hξd, heq⟩ :=
    exists_conjugation_transportedBases c g' D hcme hU hhidden
      (fun μ hμ χ χd => hiddenFacesVanish_splitChernSimons_add_smooth B e hB htr hcme hU rfl
        (D.exactSpace 1).smooth_propagator (hhidden 1) hμ χ χd)
      (fun r K l => markedInteriorSum_splitChernSimons_of_localised B e hcme hU
        (isStokesGaugeData (D.exactSpace (r : ℝ))) hL
        (hlocal'.segment hL r (fun _ => rfl) rfl) K l)
      (fun r T _ d inA hd β hβ _ => ⟨_, fun K l =>
        markedInteriorSum_splitChernSimons_of_localised B e hcme hU
          (isStokesGaugeData_withTests (D.exactSpace (r : ℝ)) hβ) hL
          (hlocal'.segment hL r (fun _ => rfl) rfl) K l⟩)
  obtain ⟨a, -, h⟩ := exists_areEquivalentThrough_of_unit
    (Ψ := sumOverGraphs (Interaction.splitChernSimons P.M B e) c g)
    (Ψ' := sumOverGraphs (Interaction.splitChernSimons P.M B e) c g') hu hz ⟨hξ, hξs⟩ hξd heq
  exact ⟨_, areEquivalentUpToFactor_of_bases (m := 1) h⟩

omit htr hθ in
/-- **The states of split Chern–Simons theory** before and after a change of gauge fixing free of
anomalies are equivalent. -/
theorem haveEquivalentStates_of_isFreeChange {g g' : GaugeFixing P}
    (h : IsFreeChange (Interaction.splitChernSimons P.M B e) g g') :
    HaveEquivalentStates (m := 1) (Interaction.splitChernSimons P.M B e) g g' := by
  obtain ⟨c⟩ := nonempty_residualBases g
  rcases isEmpty_or_nonempty P.M with _ | _
  · exact ⟨_, areEquivalentUpToFactor_of_bases (m := 1) (areEquivalentThrough_id_of_smooth (c := c)
      hcme hU isSmoothForm_zero (fun z => isEmptyElim z.1) fun _ _ _ _ _ _ x => isEmptyElim x)⟩
  obtain ⟨θ, hθ, ⟨γ, hγ, hη⟩, hloc⟩ := h
  have hW : ∀ f : P.M → ℝ, ContMDiff (𝓡∂ (1 + 1 + 1)) 𝓘(ℝ) ∞ f → ∃ W : ResidualSpace P,
      HiddenFacesVanish (Interaction.splitChernSimons P.M B e) W.gaugeData ∧
        W.propagator = (ResidualSpace.ofBases c).propagator +
          extDeriv ((𝓡∂ (1 + 1 + 1)).prod (𝓡∂ (1 + 1 + 1))) fun x => f x.1 • θ x := fun f hf => by
    obtain ⟨U, hU', h⟩ := hloc f hf
    obtain ⟨d⟩ := nonempty_residualBases U
    exact ⟨ResidualSpace.ofBases d, h d, hU'⟩
  exact haveEquivalentStates_of_change B e hB
    (sum_bilin_lie_eq_zero_of_isUnimodular B e hB hU) hcme hU hθ c
    (vanishesOnParts_of_localised (W := ResidualSpace.ofBases c) hθ fun f hf =>
      (hW f hf).imp fun _ h => h.2) (localFacesVanish_of_exists hW) hγ hη

omit htr hθ in
/-- At the start of a change free of anomalies smooth forms create no hidden faces. -/
theorem hasSmoothShifts_of_isFreeChange {g g' : GaugeFixing P}
    (h : IsFreeChange (Interaction.splitChernSimons P.M B e) g g') :
    HasSmoothShifts (Interaction.splitChernSimons P.M B e) g :=
  h.hasSmoothShifts fun _ hV => hasSmoothShifts_splitChernSimons B e hB hcme hU hV

omit htr hθ in
/-- **The states of split Chern–Simons theory** are equivalent for all gauge fixings with changes
free of anomalies to ones symmetric up to smooth forms. -/
theorem haveEquivalentStates_splitChernSimons {g g' k k' : GaugeFixing P}
    (hk : IsSymmetricUpToSmooth k.propagator) (hk' : IsSymmetricUpToSmooth k'.propagator)
    (h : IsFreeChange (Interaction.splitChernSimons P.M B e) g k)
    (h' : IsFreeChange (Interaction.splitChernSimons P.M B e) g' k') :
    HaveEquivalentStates (m := 1) (Interaction.splitChernSimons P.M B e) g g' :=
  ((haveEquivalentStates_of_isFreeChange B e hB hcme hU h).trans
    (haveEquivalentStates_of_isFreeChange B e hB hcme hU
      (isFreeChange_of_isSymmetricUpToSmooth B e hcme hU hk hk'))).trans
        ((haveEquivalentStates_of_isFreeChange B e hB hcme hU h').symm hcme hU
          (hasSmoothShifts_of_isFreeChange B e hB hcme hU h'))

end ChernSimons

end StatementNotions.BVBFV
