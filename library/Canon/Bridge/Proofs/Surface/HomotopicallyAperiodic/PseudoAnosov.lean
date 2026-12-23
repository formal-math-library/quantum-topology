/-
Homotopically aperiodic and pseudo-Anosov diffeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.ModClass
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.SmoothReducible
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.Stretched
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.Transfer
import Canon.Bridge.Proofs.Surface.PunctureNormal.SmoothClass
import Canon.Lemmas.Surface.SpaceImmersion
import Canon.Surface.NielsenThurstonTypes.Proofs.Classification

/-!
# Homotopically aperiodic means pseudo-Anosov

On a punctured surface of negative Euler characteristic a diffeomorphism is homotopically
aperiodic exactly when its mapping class is pseudo-Anosov, in the sense of exclusion.

Route: the Nielsen–Thurston trichotomy for classes of homeomorphisms.  A stretched representative
is aperiodic; a periodic or reducible class of homeomorphisms is a periodic or reducible class of
diffeomorphisms, by smoothing.

## Main results

* `Surface.IsPuncturedSurface.isHomotopicallyAperiodic_iff_isPseudoAnosov`
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {ι : S → Sbar} {g n : ℕ}

/-- A diffeomorphism with a periodic class of homeomorphisms has a periodic class: the power
homotopic to the identity is smoothly isotopic to it. -/
theorem IsPuncturedSurface.isPeriodic_of_isPeriodicClass (hS : IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) (ψ : diffeoGroup o (∅ : Set S))
    (h : IsPeriodicClass (toHomeoMod o (QuotientGroup.mk ψ))) :
    Mod.IsPeriodic (QuotientGroup.mk ψ : Mod o (∅ : Set S)) := by
  obtain ⟨φ, hφ, m, hm, hφm⟩ := h
  rw [toHomeoMod_mk] at hφ
  refine Mod.isPeriodic_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩)
  have hpow := Homeomorph.homotopic_pow (HomeoMod.mk_eq_mk_iff.1 hφ).homotopic m
  rw [← SubgroupClass.coe_pow, hφm] at hpow
  refine (hS.isOfType.mk_eq_mk_of_homotopic hgn (f := ψ ^ m) (h := 1) ?_).trans rfl
  rw [SubgroupClass.coe_pow]
  exact hpow.symm

/-- On a punctured surface a class is pseudo-Anosov exactly when the diffeomorphism is
homotopically aperiodic, given that topological reductions can be smoothed. -/
theorem IsPuncturedSurface.isPseudoAnosov_iff_isHomotopicallyAperiodic
    (hS : IsPuncturedSurface ι g n) (hn : 0 < n) (hgn : 2 < 2 * g + n)
    (ψ : diffeoGroup o (∅ : Set S))
    (hred : IsReducibleClass (toHomeoMod o (QuotientGroup.mk ψ)) →
      Mod.IsReducible (QuotientGroup.mk ψ : Mod o (∅ : Set S))) :
    Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Mod o (∅ : Set S)) ↔
      (ψ : S ≃ₜ S).IsHomotopicallyAperiodic := by
  refine ⟨fun ⟨_, _, _, hnred, hnper⟩ => ?_,
    hS.isPseudoAnosov_of_isHomotopicallyAperiodic hn hgn ψ⟩
  rcases isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass_proved o ι g n hS
    (toHomeoMod o (QuotientGroup.mk ψ)) with h | h | h
  · exact absurd (hS.isPeriodic_of_isPeriodicClass hgn ψ h) hnper
  · exact absurd (hred h) hnred
  obtain ⟨-, φ, hφ, -, c, F, hc, hst⟩ := h
  rw [toHomeoMod_mk] at hφ
  exact (Homeomorph.isHomotopicallyAperiodic_congr (HomeoMod.mk_eq_mk_iff.1 hφ).homotopic).1
    (hS.isHomotopicallyAperiodic_of_isStretchedBy hgn hc hst)

/-- **Homotopically aperiodic means pseudo-Anosov.**  On a surface with punctures, of negative
Euler characteristic, an orientation-preserving diffeomorphism is homotopically aperiodic exactly
when its mapping class is neither periodic nor reducible. -/
theorem IsPuncturedSurface.isHomotopicallyAperiodic_iff_isPseudoAnosov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace H S]
    [IsManifold I ∞ S] [BoundarylessManifold I S] {o : Manifold.Orientation I S}
    {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n) (hn : 0 < n) (hgn : 2 < 2 * g + n)
    (ψ : diffeoGroup o (∅ : Set S)) :
    (ψ : S ≃ₜ S).IsHomotopicallyAperiodic ↔
      Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Mod o (∅ : Set S)) := by
  have hT : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hT.compactSpace
  obtain ⟨P, U, Φ, hP, hU, hΦ⟩ := hS.isOfType.exists_diffeomorph_opens_standard o
  have hUc : (U : Set (standard g))ᶜ = P := by rw [hU, compl_compl]
  have hUS : IsPuncturedSurface (Subtype.val : U → standard g) g n := by
    refine ⟨hT, U.2.isOpenEmbedding_subtypeVal, ?_, ?_⟩
    · rw [Subtype.range_coe_subtype]
      exact hUc ▸ P.finite_toSet
    · rw [Subtype.range_coe_subtype]
      show ((U : Set (standard g))ᶜ).ncard = n
      rw [hUc, ncard_coe_finset, hP]
  let ψU := diffeoGroupCongr Φ hΦ ψ
  have h := hUS.isPseudoAnosov_iff_isHomotopicallyAperiodic hn hgn ψU
    (isReducible_of_isReducibleClass _ ψU)
  have e1 : (ψU : U ≃ₜ U).IsHomotopicallyAperiodic ↔ (ψ : S ≃ₜ S).IsHomotopicallyAperiodic :=
    Homeomorph.isHomotopicallyAperiodic_conjHomeo_iff Φ.symm.toHomeomorph (ψ : S ≃ₜ S)
  rw [← e1, ← h]
  unfold Mod.IsPseudoAnosov
  rw [show (QuotientGroup.mk ψU : Mod _ (∅ : Set U)) = modCongr Φ hΦ (QuotientGroup.mk ψ) from
    (modCongr_mk Φ hΦ ψ).symm, Mod.isPeriodic_modCongr_iff, Mod.isReducible_modCongr_iff]
  exact ⟨fun ⟨_, _, _, h3, h4⟩ => ⟨⟨g, 0, n, hS.isOfType⟩, finite_empty, empty_subset _, h3, h4⟩,
    fun ⟨_, _, _, h3, h4⟩ => ⟨⟨g, 0, n, hUS.isOfType⟩, finite_empty, empty_subset _, h3, h4⟩⟩

end Surface
