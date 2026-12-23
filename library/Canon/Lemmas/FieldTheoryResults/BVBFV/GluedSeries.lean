/-
Glued series of functionals in the words of fibre integrals.
-/
import Canon.Lemmas.Supplements.BVBFV.RedshirtFrame
import Canon.Lemmas.Supplements.BVBFV.ZeroSection
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPushforward
import Canon.FieldTheoryResults.BVBFV.GluedSeries

/-!
# Glued series as fibre integrals

The states of two pieces can be glued, and a glued series of them is a fibre integral of their
pairing along the seam.  The redshirt fields over which the integral runs are the zero section of
every splitting of the residual fields along the seam.

## Main results

* `FieldTheoryResults.BVBFV.componentMatrix_reductionMatrix`: the matrix of the reduced space.
* `Supplements.redshirtFields_eq`: Lagrangian subspaces of redshirt fields.
* `Supplements.mem_redshirtFields_iff`: the redshirt fields of a splitting.
* `FieldTheoryResults.BVBFV.exists_isFibreIntegral_of_isGluedSeries`, `FieldTheoryResults.BVBFV.exists_isGluedSeries`
-/

open scoped Manifold ContDiff
open QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV ResidualSpace

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}
  {gf₁ : GaugeFixing M₁} {gf₂ : GaugeFixing M₂} {gf : GaugeFixing M}
  {c₂ : ResidualBases gf₂} {c₁ : ResidualBases gf₁} {c : ResidualBases gf} {ι : Type}

/-- The matrix of an identification of the residual fields is the same for every component. -/
theorem componentMatrix_reductionMatrix (Φ : ∀ g, ResidualFields M g →ₗ[ℝ] PairResidual M₂ M₁ g) :
    componentMatrix ι (reductionMatrix c₂ c₁ c Φ) = identificationMatrix c₂ c₁ c ι Φ := by
  classical
  funext ⟨b, i, p, j⟩ ⟨b', i', r⟩
  by_cases hi : b = b' ∧ i = i'
  swap
  · refine (if_neg hi).trans ?_
    cases b <;> cases b' <;> rcases r with ⟨p', j'⟩ | ⟨p', j'⟩ <;> simp_all [identificationMatrix]
  obtain ⟨rfl, rfl⟩ := hi
  refine (if_pos ⟨rfl, rfl⟩).trans ?_
  cases b <;> rcases r with ⟨p', j'⟩ | ⟨p', j'⟩ <;> by_cases hp : p' = p
  all_goals
    simp only [reductionMatrix, identificationMatrix]
    first
    | (subst hp
       rw [dif_pos (by omega), dif_pos ⟨trivial, rfl⟩]
       rfl)
    | rw [dif_neg (fun h => hp (Fin.ext (by omega))), dif_neg fun h => hp h.2]

variable [Fintype ι]

/-- **A Lagrangian subspace of fields `a₂` and `b₁`** consists of all redshirt fields. -/
theorem _root_.Supplements.redshirtFields_eq {ρ₂ ρ₁ ρ : Type} [Fintype ρ₂] [Fintype ρ₁]
    {deg : ρ₂ ⊕ ρ₁ → ℕ} {R : Bool × ι × ρ → Bool × ι × (ρ₂ ⊕ ρ₁) → ℝ}
    {L : Submodule ℝ (Bool × ι × (ρ₂ ⊕ ρ₁) → ℝ)} {m : ℕ} {de : Fin m → ℤ}
    {e f : Fin m → Bool × ι × (ρ₂ ⊕ ρ₁) → ℝ} (h : IsLagrangianFrame n deg R L de e f)
    (hL : ∀ v ∈ L, (∀ i r, v (true, i, Sum.inr r) = 0) ∧ ∀ i r, v (false, i, Sum.inl r) = 0) :
    Supplements.redshirtFields n deg R = L :=
  le_antisymm (Submodule.span_le.2 fun _ => (Supplements.mem_iff_of_isLagrangianFrame h hL).2)
    fun _ hv => Submodule.subset_span ((Supplements.mem_iff_of_isLagrangianFrame h hL).1 hv)

section Splitting

variable {C : SeamSplitting G} (f₂ : GaugeFixing M₂) (f₁ : GaugeFixing M₁)

/-- **The redshirt fields are the zero section** of the splitting. -/
theorem _root_.Supplements.redshirtFields_eq_iSup {L : ∀ g, Submodule ℝ (PairResidual M₂ M₁ g)}
    (hL : ∀ g v, v ∈ L g ↔ v.1.2 = 0 ∧ v.2.1 = 0 ∧
      (∀ k, v.1.1 k ∈ (C.crossA k.1).map (C.sectionA k.1)) ∧
        ∀ k, v.2.2 k ∈ (C.crossB k.1).map (C.sectionB k.1)) :
    Supplements.redshirtFields n (Sum.elim (ofBases c₂).deg (ofBases c₁).deg)
        (componentMatrix ι (reductionMatrix c₂ c₁ c (C.embedding f₂ f₁))) =
      ⨆ (i : ι) (g : ℤ), (L g).map (componentCoordinates (c₁ := c₂) (c₂ := c₁)
        (residualPairing M₂) (residualPairing M₁) i g) := by
  have hb := fun P : PolarisedManifold n => isResidualPairing_residualPairing P
  have hC : IsReducedEmbedding G (C.embedding f₂ f₁) := ⟨C, f₂, f₁, rfl⟩
  obtain ⟨m, de, e, f, q, h₁, h₂, h₃, h₄, h₅, -⟩ :=
    Supplements.exists_frame_of_isLagrangianIn G c₂ c₁ c ι (hb M₂) (hb M₁) (hb M)
      (hC.isCompatibleIdentification (hb M₂) (hb M₁) (hb M))
      (Supplements.ZeroSection.isLagrangianIn hL f₂ f₁) fun g v hv =>
        Supplements.ZeroSection.eq_zero_of_seamForm hL gf₂ gf₁ hv
  rw [componentMatrix_reductionMatrix]
  refine Supplements.redshirtFields_eq ⟨h₁, h₂, h₃, h₄, h₅⟩ fun v hv => ?_
  have h := Supplements.ZeroSection.mem_iSup_map_componentCoordinates hL |>.1 hv
  exact ⟨fun i => (h i).2.1, fun i => (h i).1⟩

/-- **The redshirt fields in coordinates:** in every component the `a₂` are in `σ₂(L₂^×)` and the
`b₁` in `σ₁(L₁^×)`, and all other coordinates are zero. -/
theorem _root_.Supplements.mem_redshirtFields_iff
    {x : Bool × ι × ((ofBases c₂).Res ⊕ (ofBases c₁).Res) → ℝ} :
    x ∈ Supplements.redshirtFields n (Sum.elim (ofBases c₂).deg (ofBases c₁).deg)
        (componentMatrix ι (reductionMatrix c₂ c₁ c (C.embedding f₂ f₁))) ↔
      ∀ i, (∀ r, x (false, i, Sum.inl r) = 0) ∧ (∀ r, x (true, i, Sum.inr r) = 0) ∧
        (∀ p : Fin (n + 2), ∑ j, x (true, i, Sum.inl ⟨p, j⟩) • c₂.basisA p j ∈
          (C.crossA p).map (C.sectionA p)) ∧
        ∀ p : Fin (n + 2), ∑ j, x (false, i, Sum.inr ⟨p, j⟩) • c₁.basisB p j ∈
          (C.crossB (n + 1 - p)).map (C.sectionB (n + 1 - p)) := by
  obtain ⟨L, hL⟩ := Supplements.ZeroSection.exists_submodule C
  rw [Supplements.redshirtFields_eq_iSup f₂ f₁ hL]
  exact Supplements.ZeroSection.mem_iSup_map_componentCoordinates hL

end Splitting

variable {V₂ : Interaction n M₂.M ι} {V₁ : Interaction n M₁.M ι} {z₂ z₁ : ℂ}
  {e₂ e₁ : ℤ}

/-- **A glued series of two states is a fibre integral** of their pairing along the seam, for a
compatible identification of the residual fields. -/
theorem exists_isFibreIntegral_of_isGluedSeries (hz₂ : z₂ ≠ 0) (hz₁ : z₁ ≠ 0)
    {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsGluedSeries G c₂ c₁ c
      (constantCoefficient z₂ e₂ •
        feynmanState V₂ c₂.gaugeData M₂.orientation M₂.boundaryOrientation)
      (constantCoefficient z₁ e₁ •
        feynmanState V₁ c₁.gaugeData M₁.orientation M₁.boundaryOrientation) Ψ) :
    ∃ Φ F Ψ₀ e z, IsCompatibleIdentification G (residualPairing M₂) (residualPairing M₁)
        (residualPairing M) Φ ∧
      IsCompositeSeamPairing G
        (constantCoefficient z₂ e₂ •
          feynmanState V₂ c₂.gaugeData M₂.orientation M₂.boundaryOrientation)
        (constantCoefficient z₁ e₁ •
          feynmanState V₁ c₁.gaugeData M₁.orientation M₁.boundaryOrientation) F ∧
      (∃ L, IsFibreIntegral n M.aPart (Sum.elim c₂.gaugeData.deg c₁.gaugeData.deg) c.gaugeData.deg
        (identificationMatrix c₂ c₁ c ι Φ) L F Ψ₀ (HahnSeries.single e z)) ∧
      Ψ = constantCoefficient z e • Ψ₀ := by
  obtain ⟨Φ, F, hΦ, hF, hΨ⟩ := h
  rw [componentMatrix_reductionMatrix] at hΨ
  obtain ⟨-, Ψ₀, z, e, hint, rfl⟩ := (isSeriesPushforward_identificationMatrix_iff hΦ).1 hΨ
  exact ⟨Φ, F, Ψ₀, e, z, hΦ.isCompatibleIdentification (isResidualPairing_residualPairing M₂)
    (isResidualPairing_residualPairing M₁) (isResidualPairing_residualPairing M),
    (isSeriesSeamPairing_feynmanState_iff hz₂ hz₁).1 hF, ⟨_, hint⟩, rfl⟩

/-- **The states of two pieces can be glued.** -/
theorem exists_isGluedSeries (hn : n ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁ : z₁ ≠ 0) :
    ∃ Ψ : List (c.gaugeData.variables ι).Point → StateRing, IsGluedSeries G c₂ c₁ c
      (constantCoefficient z₂ e₂ •
        feynmanState V₂ c₂.gaugeData M₂.orientation M₂.boundaryOrientation)
      (constantCoefficient z₁ e₁ •
        feynmanState V₁ c₁.gaugeData M₁.orientation M₁.boundaryOrientation) Ψ := by
  obtain ⟨_, C, f₂, f₁, rfl⟩ := exists_isReducedEmbedding G
  have hΦ : IsReducedEmbedding G (C.embedding f₂ f₁) := ⟨C, f₂, f₁, rfl⟩
  obtain ⟨L, hL⟩ := Supplements.ZeroSection.exists_submodule C
  obtain ⟨F, Ψ, hF, hΨ⟩ := Supplements.exists_isSeriesPushforward_of_isLagrangianIn (c := c)
    (V₂ := V₂) (V₁ := V₁) (e₂ := e₂) (e₁ := e₁) hn hz₂ hz₁ hΦ
    (Supplements.ZeroSection.isLagrangianIn hL f₂ f₁) fun g v hv =>
      Supplements.ZeroSection.eq_zero_of_seamForm hL gf₂ gf₁ hv
  refine ⟨Ψ, C.embedding f₂ f₁, F, hΦ, hF, ?_⟩
  intro deg R
  rw [show Supplements.redshirtFields n deg R = _ from
    Supplements.redshirtFields_eq_iSup f₂ f₁ hL]
  rwa [← componentMatrix_reductionMatrix] at hΨ

end FieldTheoryResults.BVBFV
