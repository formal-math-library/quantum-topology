/-
A deck transformation that fixes a cusp comes from a curve around a puncture.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.DeckLift
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Cusp
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Essential
import Canon.Lemmas.Surface.CurveGraph.Uniformization
import Canon.Lemmas.Surface.FlatCover.StarLine

/-!
# Deck transformations of curves and cusps

A deck transformation fixing a cusp has equivariant lines which project outside any given compact
set.  In a uniformisation by the modular group their deck matrix is then not hyperbolic, since
every line of a hyperbolic matrix meets the thick part; so the curve is peripheral or bounds a
disc, and an essential curve fixes no cusp.

* `Surface.IsDeckLift.isPeripheralLoop_or_boundsDisk`.
* `Surface.IsDeckLift.not_fixes`.
-/

open scoped MatrixGroups UpperHalfPlane
open Set Function Topology

namespace Surface.IsDeckLift

variable {G X S Sbar : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace S]
  [TopologicalSpace Sbar] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {p : X → S}
  {ι : S → Sbar} {g n : ℕ} {C : Set S} {L : ℝ → X} {γ : G}

/-- **A curve whose deck transformation has lines outside every compact set is peripheral or
bounds a disc.** -/
theorem isPeripheralLoop_or_boundsDisk (h : IsDeckLift G p C L γ)
    (hp : IsQuotientCoveringMap p G) (hS : IsPuncturedSurface ι g n) (hn : 0 < n)
    (h3 : 3 ≤ 2 * g + n) (hfar : ∀ K : Set S, IsCompact K →
      ∃ L' : ℝ → X, Continuous L' ∧ (∀ t, L' (t + 1) = γ • L' t) ∧ ∀ t, p (L' t) ∉ K) :
    IsPeripheralLoop C ∨ BoundsDisk C := by
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  obtain ⟨Γ, q, hq, -, -⟩ := exists_isModularUniformization hS hn h3
  obtain ⟨z₀, hz₀⟩ := hq.surjective (p (L 0))
  obtain ⟨Ψ, ⟨-, hΨ⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨p, hp.isCoveringMap.continuous⟩ : C(X, S)) (L 0) z₀ hz₀
  have hΨp : ∀ x, q (Ψ x) = p x := congrFun hΨ
  obtain ⟨k, hk, hk0⟩ := (hq.eq_iff (Ψ (L 0)) (Ψ (γ • L 0))).1
    (by rw [hΨp, hΨp, hp.map_smul])
  have hγk : ∀ x, Ψ (γ • x) = k • Ψ x := congrFun (hq.isCoveringMap.eq_of_comp_eq
    (Ψ.continuous.comp (hp.toContinuousConstSMul.continuous_const_smul γ))
    ((continuous_modular_smul k).comp Ψ.continuous)
    (funext fun x => by simp only [Function.comp_apply, hΨp, hp.map_smul, hq.map_smul hk])
    (L 0) hk0.symm)
  have hlift : IsCurveLift Γ q C (Ψ ∘ L) k := by
    refine ⟨hk, Ψ.continuous.comp h.continuous,
      fun t => by simp only [Function.comp_apply, h.map_add_one, hγk], ?_, fun t t' e => ?_⟩
    · rw [← h.range_eq]
      exact congrArg range (funext fun t => hΨp _)
    · exact h.eq_imp t t' (by simpa only [Function.comp_apply, hΨp] using e)
  rcases (hq.isSurfaceGroup.two_le_abs_trace k hk).lt_or_eq with hlt | heq
  · obtain ⟨K, hK, hmeet⟩ := hq.exists_isCompact_meets
    obtain ⟨L', hL', hL'γ, hout⟩ := hfar K hK
    obtain ⟨t, ht⟩ := hmeet k hlt (Ψ ∘ L') (Ψ.continuous.comp hL') fun t => by
      simp only [Function.comp_apply, hL'γ, hγk]
    simp only [Function.comp_apply, hΨp] at ht
    exact absurd ht (hout t)
  · by_cases hne : k ≠ 1 ∧ k ≠ -1
    · exact Or.inl (hlift.isPeripheralLoop hq heq.symm hne)
    · rw [not_and_or, not_not, not_not] at hne
      exact Or.inr (hlift.boundsDisk hq hne)

/-- **An essential curve fixes no cusp.** -/
theorem not_fixes (h : IsDeckLift G p C L γ) (hp : IsQuotientCoveringMap p G)
    (hS : IsPuncturedSurface ι g n) (h3 : 3 ≤ 2 * g + n) (hC : IsEssentialCurve C)
    {D : FlatCover G X} {q : D.Special}
    (hcusp : ∀ K : Set S, IsCompact K →
      ∃ s > 0, ∀ k, ∀ z ∈ quarterDisc s, p (D.quarter q k z) ∉ K) : ¬ D.Fixes γ q := by
  intro hfix
  have hfar : ∀ K : Set S, IsCompact K →
      ∃ L' : ℝ → X, Continuous L' ∧ (∀ t, L' (t + 1) = γ • L' t) ∧ ∀ t, p (L' t) ∉ K := by
    intro K hK
    obtain ⟨s, hs, hout⟩ := hcusp K hK
    have hr : 0 < min (s / 2) (D.radius / 2) := lt_min (half_pos hs) (half_pos D.radius_pos)
    obtain ⟨L', hL', hL'γ, hval⟩ := hfix.exists_line hr
      ((min_le_right _ _).trans_lt (half_lt_self D.radius_pos))
    refine ⟨L', hL', hL'γ, fun t => ?_⟩
    obtain ⟨k, z, hz, hnorm, e⟩ := hval t
    rw [e]
    exact hout k z ⟨hz.1, hz.2.1, hz.2.2.1,
      hnorm.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hs))⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- a closed surface leaves no room outside its compact sets
    obtain ⟨hbar, hι, hfin, hcard⟩ := hS
    have := hbar.compactSpace
    have hr : range ι = univ := compl_empty_iff.1 ((Set.ncard_eq_zero hfin).1 hcard)
    have hK : IsCompact (univ : Set S) := by
      rw [hι.isEmbedding.isCompact_iff, image_univ, hr]
      exact isCompact_univ
    obtain ⟨L', -, -, hout⟩ := hfar univ hK
    exact hout 0 (mem_univ _)
  · exact (h.isPeripheralLoop_or_boundsDisk hp hS hn h3 hfar).elim hC.2.2 hC.2.1

end Surface.IsDeckLift
