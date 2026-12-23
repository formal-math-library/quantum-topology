/-
The form of a level and the Chern–Weil homomorphism.
-/
import Canon.Lemmas.ChernSimons.ChernWeil.Basic
import Canon.Lemmas.ChernSimons.FormUnique
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.SingularCohomology.CoefficientMap

/-!
# The form of a level and the Chern–Weil homomorphism

The invariant form of an integral class `λ` on the base of a universal bundle is defined by periods
over closed four-manifolds. For a compact Lie group it is the form that the Chern–Weil homomorphism
takes to the real image of `λ`, that is, the periods agree on all cycles of all manifolds: every
real image is the Chern–Weil class of some form, and the form of a level is unique.

## Main results

* `ChernSimons.isFormOfLevel_iff_isChernWeilClass`: the form of a level is the one whose Chern–Weil
  class is the real image of the level.
-/

open Bundle MulOpposite AlgebraicTopology Manifold ChernSimons.Universal
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- The value of a cocycle for the real image of an integral class on the image of a smooth
cycle. -/
theorem sum_eq_pulledCochain {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X]
    [ChartedSpace HX X] [IsManifold IX ∞ X] (γ : C(X, BG)) {α : singularCocyclesB ℝ BG ℝ 4}
    {β : singularCocyclesB ℤ BG ℤ 4}
    (h : (Submodule.Quotient.mk α : singularCohomologyB ℝ BG ℝ 4) =
      coefficientClassMap (Int.castRingHom ℝ) 4 (Submodule.Quotient.mk β))
    {z : SmoothSimplex IX X 4 →₀ ℤ} (hz : chainBoundary 3 z = 0) :
    (z.sum fun σ m => (m : ℝ) * singularCochainMap ℝ ℝ 4 γ α.1 σ.toSingular) =
      (pulledCochain IX γ β.1 z : ℝ) := by
  obtain ⟨η, hη⟩ : α.1 - (coefficientCocycleMap (Int.castRingHom ℝ) 4 β).1 ∈
      singularCoboundariesB ℝ BG ℝ 4 :=
    (Submodule.Quotient.eq
      ((singularCoboundariesB ℝ BG ℝ 4).submoduleOf (singularCocyclesB ℝ BG ℝ 4))).1 h
  have h0 : Finsupp.linearCombination ℤ (singularCochainMap ℝ ℝ 4 γ
      (α.1 - (coefficientCocycleMap (Int.castRingHom ℝ) 4 β).1)) (toSingularChain 4 z) = 0 := by
    rw [← hη, singularCochainMap_singularCoboundary, linearCombination_singularCoboundary_eq,
      singularChainBoundary_toSingularChain, hz, map_zero, map_zero]
  rw [toSingularChain, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, map_sub] at h0
  rw [pulledCochain_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h0
  simp only [Function.comp_apply, Pi.sub_apply, zsmul_eq_mul, mul_sub, Int.cast_mul]
  rfl

/-- A form whose Chern–Weil class is the real image of `λ` is the form of the level `λ`. -/
theorem IsChernWeilClass.isFormOfLevel (hξ : IsUniversalPrincipalBundle G ξ)
    {lam : singularCohomologyB ℤ BG ℤ 4} {pol : LieGroup.InvariantQuadraticForm I G}
    (h : IsChernWeilClass I G ξ pol (coefficientClassMap (Int.castRingHom ℝ) 4 lam)) :
    IsFormOfLevel I G ξ lam pol := by
  refine ⟨hξ, ?_⟩
  intro X _ _ _ _ _ o EP HP _ _ _ IP P _ _ hP Θ hΘ Ω hΩ γ hγ z hz β hβ
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) X
  have hz0 := CircleLevel.chainBoundary_eq_zero_of_isFundamentalCycle hz
  rw [← pulledCochain_apply, h (𝓡 4) IP P hP Θ hΘ Ω hΩ γ hγ
    (coefficientCocycleMap (Int.castRingHom ℝ) 4 β) (by rw [← hβ]; rfl) z hz0]
  exact sum_eq_pulledCochain γ rfl hz0

variable [CompactSpace G] [T2Space G]

/-- **The real image of an integral class is a Chern–Weil class.** -/
theorem exists_isChernWeilClass_coefficientClassMap (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : singularCohomologyB ℤ BG ℤ 4) :
    ∃ pol : LieGroup.InvariantQuadraticForm I G,
      IsChernWeilClass I G ξ pol (coefficientClassMap (Int.castRingHom ℝ) 4 lam) := by
  obtain ⟨R⟩ := exists_frameRep I G
  obtain ⟨pol, hpol⟩ := exists_form_periods R hξ lam
  refine ⟨pol, ?_⟩
  intro EX HX _ _ _ _ IX X _ _ _ _ _ EQ HQ _ _ _ IQ Q _ _ hQ A hA ΩX hΩX γX hγX α hα z hz
  obtain ⟨F, hF⟩ := connectionMaps_frameBundle_nonempty (IX := IX) R hA
  have := secondCountableTopology_ellTwo
  have : RegularSpace (frameBundle R EllTwo).E :=
    (FrameSpace.isOpenEmbedding_coe (R := R) (K := EllTwo)).isInducing.regularSpace
  have : SecondCountableTopology (frameBundle R EllTwo).E :=
    inferInstanceAs (SecondCountableTopology (FrameSpace R EllTwo))
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional IX
  obtain ⟨Ω, hΩs, hΩ⟩ := (isConnection_frameConnection R EllTwo).exists_baseForm pol
  obtain ⟨γ, hγ⟩ := (frameBundle R EllTwo).exists_isClassifyingMap_inv hξ
  obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ lam
  rw [sum_eq_pulledCochain γX hα hz]
  exact chainIntegral_eq_pulledCochain (isConnection_frameConnection R EllTwo)
    hQ hF pol hΩ hΩX hγ hγX β (hpol γ hγ β rfl Ω hΩs hΩ) hz

/-- **The form of a level and the Chern–Weil homomorphism.** The invariant form `⟨ ⟩` belongs to the
integral class `λ` exactly when the Chern–Weil homomorphism takes it to the real image of `λ`. -/
theorem isFormOfLevel_iff_isChernWeilClass (hξ : IsUniversalPrincipalBundle G ξ)
    {lam : singularCohomologyB ℤ BG ℤ 4} {pol : LieGroup.InvariantQuadraticForm I G} :
    IsFormOfLevel I G ξ lam pol ↔
      IsChernWeilClass I G ξ pol (coefficientClassMap (Int.castRingHom ℝ) 4 lam) := by
  refine ⟨fun h => ?_, fun h => h.isFormOfLevel hξ⟩
  obtain ⟨q, hq⟩ := exists_isChernWeilClass_coefficientClassMap (I := I) hξ lam
  rwa [h.eq (hq.isFormOfLevel hξ)]

end ChernSimons

end
