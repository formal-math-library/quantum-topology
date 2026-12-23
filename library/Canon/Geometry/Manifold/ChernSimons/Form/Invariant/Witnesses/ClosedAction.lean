/-
The Chern–Simons invariant and the action of universal Chern–Simons data.
-/
import Canon.ChernSimons.Classical.Action
import Canon.Geometry.Manifold.ChernSimons.Form.Invariant.Witnesses.Uniqueness
import Canon.Lemmas.ChernSimons.UniversalClass.Cocycle

/-!
# Closed three-manifolds

Over a closed three-manifold the Chern–Simons invariant is the value of the action of universal
Chern–Simons data.

## Main results

* `PrincipalBundle.IsChernSimonsInvariant.isClosedActionValue`: the comparison.
-/

open Bundle MulOpposite Manifold AlgebraicTopology ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : singularCohomologyB ℤ BG ℤ 4} (D : ChernSimons.UniversalData I G ξ lam)
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * 1 + 1))) M] [IsManifold (𝓡 (2 * 1 + 1)) ∞ M]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {Q : PrincipalBundle.{0} G M} [ChartedSpace HP Q.E]
  [IsManifold IP ∞ Q.E] {hQ : Q.IsSmooth (𝓡 (2 * 1 + 1)) I IP}

/-- Over a closed three-manifold the invariant is that of the universal Chern–Simons data. -/
theorem IsChernSimonsInvariant.isClosedActionValue {o : Manifold.Orientation (𝓡 (2 * 1 + 1)) M}
    {Θ : Q.connections I IP hQ} {S : AddCircle (1 : ℝ)}
    (h : Q.IsChernSimonsInvariant
      ((FurtherTheory.UniversalCocycle.ofLevel D).universalClass (k := 1) rfl) o Θ S) :
    D.IsClosedActionValue o Θ.1 S := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 * 1 + 1))) M
  have hΘ : Q.IsConnection I IP hQ Θ.1 := Θ.2
  obtain ⟨-, -, -, -, -, z, -, -, hz⟩ := UniversalClass.exists_data
    ((FurtherTheory.UniversalCocycle.ofLevel D).universalClass (k := 1) rfl) o Θ
  obtain ⟨F, hF⟩ := D.exists_connectionMap _ (show Module.finrank ℝ _ ≤ 4 by simp) IP Q hQ Θ.1 hΘ
  obtain ⟨f, hf, hfF⟩ := hQ.exists_baseMap D.isSmooth hF.1 hF.2.1
  refine ⟨ModelWithCorners.Boundaryless.boundary_eq_empty, ⟨⟨F, hF⟩, ⟨z, hz⟩, f, hf, hfF⟩,
    fun F x f hf hfF => ?_⟩
  have e := h.eq_coe (c := D.cocycle) rfl D.cochain_boundary (γ := F.1) ⟨F.2.1, F.2.2.1⟩ hf hfF
    (α := 0) ?_ x.isFundamentalCycle
  · rw [← chainIntegral_eq_integral x.isFundamentalCycle isSmoothForm_zero, chainIntegral_zero,
      add_zero] at e
    exact e.symm
  · refine (pullback_zero _).trans ((FurtherTheory.Transgression.chernSimonsForm_self hΘ D.form).symm.trans
      ?_)
    congr 2
    exact (funext F.2.2.2).symm

end PrincipalBundle
