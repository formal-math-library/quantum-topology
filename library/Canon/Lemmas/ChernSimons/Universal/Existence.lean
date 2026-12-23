/-
Universal Chern–Simons data exist at every level.
-/
import Canon.Lemmas.ChernSimons.Universal.FrameData
import Canon.Lemmas.ChernSimons.Universal.Periods
import Canon.Lemmas.ChernSimons.Universal.RepresentationExists

/-!
# Existence of universal Chern–Simons data

A compact Lie group has a framing representation, and the orbit space of the frames of `ℓ²` with
its connection carries universal data at every level.

## Main results

* `ChernSimons.Universal.nonempty_universalData`: universal data of a level exist.
-/

open Bundle MulOpposite AlgebraicTopology Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- **Universal data exist.** For every universal bundle and every class of degree four of its
base there are universal Chern–Simons data. -/
theorem nonempty_universalData (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : singularCohomologyB ℤ BG ℤ 4) : Nonempty (UniversalData I G ξ lam) := by
  obtain ⟨R⟩ := exists_frameRep I G
  obtain ⟨pol, hpol⟩ := exists_form_periods R hξ lam
  refine nonempty_universalData_frameBundle hξ lam R ?_ pol
    fun Ω hΩs hΩ γ hγ α hα => hpol γ hγ α hα Ω hΩs hΩ
  intro EX HX _ _ _ _ IX X _ _ _ _ _ _ EQ HQ _ _ _ IQ Q _ _ hQ A _ F₀ hF₀ F₁ hF₁
  exact exists_connectionFamily_frameBundle (IX := IX) (IQ := IQ) (Q := Q) R hF₀ hF₁

end ChernSimons.Universal
