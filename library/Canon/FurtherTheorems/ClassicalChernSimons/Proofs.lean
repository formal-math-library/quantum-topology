/-
Proof of the reversal of orientation of the Chern–Simons action.
-/
import Canon.ChernSimons.Classical.Action.Proofs
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.Reversal
import Canon.FurtherTheorems.ClassicalChernSimons.Statements

/-!
# Reversal of orientation of the Chern–Simons action: proof

* `FurtherTheorems.ClassicalChernSimons.exponentiatedAction_neg_proved`: the action of `-X` is the
  complex conjugate of the action of `X`.
-/

open ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- Proof of `FurtherTheorems.ClassicalChernSimons.exponentiatedAction_neg`.

Route: as in the source, the isometry of the lines is written in the trivialisations of a
classifying map and a fundamental cycle (`ChernSimons.exists_isReversal`, natural by
`ChernSimons.IsReversal.natural`), and the rule for the actions is that of the integral under a
change of orientation: a fundamental chain of `-X` is minus one of `X`
(`isReversal_apply_action`, and `isClosedActionValue_neg` for closed `X`). Departures: the group is
compact, not finite, so the universal connection and cochain take the place of the cocycle; they
exist by `ChernSimons.Universal.nonempty_universalData`, and each field has exactly one action by
`ChernSimons.chernSimons_exponentiatedAction_of_data`. -/
theorem exponentiatedAction_neg_proved (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) ∧ ∀ D : UniversalData I G ξ lam,
    let L := fun S : SurfaceField I G => D.line S.surface.orientation S.connection
    (∀ S : SurfaceField I G,
      (∃ Φ : L S.reverse →ₛₗ[starRingEnd ℂ] L S, IsReversal D S Φ ∧ IsIsometry D Φ) ∧
      ∀ (S' : SurfaceField I G) (h : S'.Iso S) (Ψ : L S' →ₗ[ℂ] L S)
        (Ψr : L S'.reverse →ₗ[ℂ] L S.reverse) (Φ : L S.reverse →ₛₗ[starRingEnd ℂ] L S)
        (Φ' : L S'.reverse →ₛₗ[starRingEnd ℂ] L S'),
        IsPushforwardOf D h Ψ → IsPushforwardOf D h.reverse Ψr →
        IsReversal D S Φ → IsReversal D S' Φ' → ∀ s : L S'.reverse, Φ (Ψr s) = Ψ (Φ' s)) ∧
    ∀ W : ThreeManifoldField I G,
      (∃! s : L W.boundary, IsActionOf D W s) ∧
      (∃! s : L W.boundary.reverse, IsActionOf D W.reverse s) ∧
      (∀ (Φ : L W.boundary.reverse →ₛₗ[starRingEnd ℂ] L W.boundary) (s : L W.boundary)
        (s' : L W.boundary.reverse), IsReversal D W.boundary Φ →
        IsActionOf D W s → IsActionOf D W.reverse s' → Φ s' = s) ∧
      ((𝓡∂ 3).boundary W.carrier = ∅ → ∃ CS : AddCircle (1 : ℝ),
        D.IsClosedActionValue W.orientation W.connection CS ∧
        D.IsClosedActionValue W.reverse.orientation W.reverse.connection (-CS)) := by
  refine ⟨Universal.nonempty_universalData I hξ lam, fun D => ⟨fun S => ⟨exists_isReversal D S,
    fun S' h Ψ Ψr Φ Φ' hΨ hΨr hΦ hΦ' => hΦ.natural hΦ' hΨ hΨr⟩, fun W => ?_⟩⟩
  have h := chernSimons_exponentiatedAction_of_data I D W.carrier W.orientation
    W.boundary.surface.carrier W.boundary.surface.orientation W.incl W.contMDiff_incl W.isBoundary
    W.IP W.bundle W.isSmooth W.connection W.isConnection W.boundary.IQ W.boundary.bundle
    W.boundary.isSmooth W.boundary.connection W.boundary.isConnection W.restriction
    W.mem_connectionMaps W.proj_restriction
  have h' := chernSimons_exponentiatedAction_of_data I D W.carrier (-W.orientation)
    W.boundary.surface.carrier (-W.boundary.surface.orientation) W.incl W.contMDiff_incl
    W.isBoundary.neg W.IP W.bundle W.isSmooth W.connection W.isConnection W.boundary.IQ
    W.boundary.bundle W.boundary.isSmooth W.boundary.connection W.boundary.isConnection
    W.restriction W.mem_connectionMaps W.proj_restriction
  refine ⟨h.2.1, h'.2.1, fun Φ s s' hΦ hs hs' => isReversal_apply_action hΦ hs hs', fun hW => ?_⟩
  have he : IsEmpty W.boundary.surface.carrier := by
    rw [← Set.range_eq_empty_iff (f := W.incl), W.isBoundary.2.2.1, hW]
  obtain ⟨CS, hCS, -⟩ := h.2.2.2 he
  exact ⟨CS, hCS, isClosedActionValue_neg hCS⟩

end FurtherTheorems.ClassicalChernSimons
