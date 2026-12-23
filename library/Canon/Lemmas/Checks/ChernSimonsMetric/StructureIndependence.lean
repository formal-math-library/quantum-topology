/-
One gauge of one structure of finite volume computes the Chern–Simons invariant.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.FiniteVolume
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.GaugeExistence
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Lift
import Canon.Lemmas.FurtherTheory.ChernSimons.WhiteheadRigidity
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient

/-!
# Independence of the structure, the gauge and the fundamental domain

Let `S` be a positive structure of finite volume on an oriented manifold.  By rigidity the group of
every other such structure is the conjugate of that of `S` by an isometry, and this isometry is a
Möbius transformation, because the identity of the manifold lifts to a map of degree one.  So one
gauge of `S` and one fundamental domain compute the Chern–Simons invariant, and it exists.

## Main results

* `Checks.ChernSimonsMetric.exists_moebius_conj_of_isPositive`: the Möbius transformation.
* `Checks.ChernSimonsMetric.isChernSimonsInvariant_iff_chernSimonsClass_eq`: one choice suffices.
* `Checks.ChernSimonsMetric.exists_isChernSimonsInvariant`: the invariant exists.
-/

noncomputable section

open Hyperbolic MeasureTheory
open scoped MatrixGroups Manifold Real

namespace Checks.ChernSimonsMetric

/-- An oriented structure of finite volume has a gauge. -/
theorem exists_isGauge {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hΓ : S.IsOriented) (hS : S.volume ≠ ⊤) : ∃ g, S.IsGauge g := by
  obtain ⟨k, m, l, A, a, b, h⟩ := exists_isCuspCoordinates hΓ hS
  obtain ⟨ρ, hρ⟩ := FiniteTypeFoundations.SpinLift.exists_lift_SL2 hΓ h
  exact FiniteTypeFoundations.exists_isGauge hΓ h hρ

/-- The group of a structure has a measurable fundamental domain that meets every orbit exactly
once. -/
theorem exists_fundamentalDomain {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    ∃ F : Set UpperHalfSpace, MeasurableSet F ∧ (∀ p, ∃! γ : S.Γ, γ • p ∈ F) ∧
      IsFundamentalDomain S.Γ F := by
  obtain ⟨F, hFm, hF, hFd, -⟩ := S.exists_fundamentalDomain MeasurableSet.univ
    fun p => ⟨1, one_mem _, trivial⟩
  exact ⟨F, hFm, hF, hFd⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S S' : CompleteStructure M}

/-- **The groups of two positive structures of finite volume on an oriented manifold are conjugate
by a Möbius transformation.** -/
theorem exists_moebius_conj_of_isPositive (hS : S.IsPositive o) (hS' : S'.IsPositive o)
    (hv : S.volume ≠ ⊤) (hv' : S'.volume ≠ ⊤) :
    ∃ A : SL(2, ℂ), S'.Γ = S.Γ.map (MulAut.conj (moebius A)).toMonoidHom := by
  obtain ⟨k, m, l, g, a, b, h⟩ := exists_isCuspCoordinates hS.isOriented hv
  obtain ⟨θ, F, hproj, hF⟩ := FurtherTheory.ChernSimons.exists_mulEquiv_lift_id S S'
  obtain ⟨K, hK⟩ := exists_isometry_conj hv hv' θ
  obtain ⟨A, rfl⟩ := FurtherTheory.ChernSimons.exists_moebius_eq hS.isOriented h F K
    (fun γ hγ x => by rw [hF ⟨γ, hγ⟩ x, hK ⟨γ, hγ⟩]; rfl)
    (CompleteStructure.preservesStandardOrientation_of_isPositive hS hS' F hproj)
  refine ⟨A, ?_⟩
  ext δ
  rw [Subgroup.mem_map]
  refine ⟨fun hδ => ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := θ.surjective ⟨δ, hδ⟩
    exact ⟨γ.1, γ.2, (hK γ).symm.trans (congrArg Subtype.val hγ)⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact (congrArg (· ∈ S'.Γ) (hK ⟨γ, hγ⟩)).mp (θ ⟨γ, hγ⟩).2

/-- **One gauge and one fundamental domain of one positive structure of finite volume compute the
Chern–Simons invariant.** -/
theorem isChernSimonsInvariant_iff_chernSimonsClass_eq (hS : S.IsPositive o) (hv : S.volume ≠ ⊤)
    {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g) {F : Set UpperHalfSpace}
    (hF : IsFundamentalDomain S.Γ F) {c : ℝ} :
    IsChernSimonsInvariant o c ↔ (c : AddCircle (π ^ 2)) = chernSimonsClass g F := by
  refine ⟨fun h => h.2 S g F hS hv hg hF, fun h =>
    ⟨⟨S, g, F, hS, hv, hg, hF⟩, fun S' g' F' hS' hv' hg' hF' => h.trans ?_⟩⟩
  obtain ⟨k, m, l, A, a, b, hA⟩ := exists_isCuspCoordinates hS.isOriented hv
  obtain ⟨B, hB⟩ := exists_moebius_conj_of_isPositive hS hS' hv hv'
  exact FurtherTheory.ChernSimons.chernSimonsClass_eq_of_map hS.isOriented hA hv hv' hB hg hF hg'
    hF'

/-- **Every oriented manifold with a positive structure of finite volume has a Chern–Simons
invariant.** -/
theorem exists_isChernSimonsInvariant (hS : S.IsPositive o) (hv : S.volume ≠ ⊤) :
    ∃ c, IsChernSimonsInvariant o c := by
  obtain ⟨g, hg⟩ := exists_isGauge hS.isOriented hv
  obtain ⟨F, -, -, hF⟩ := exists_fundamentalDomain S
  exact ⟨_, (isChernSimonsInvariant_iff_chernSimonsClass_eq hS hv hg hF).2 rfl⟩

end Checks.ChernSimonsMetric

end
