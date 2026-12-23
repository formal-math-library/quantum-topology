import Canon.CyclicExpansion.Proofs.Existence.CircleRule
import Canon.CyclicExpansion.Proofs.Existence.LiftValue
import Canon.CyclicExpansion.Proofs.Existence.SaddleRule

/-!
# The values of coloured curve systems in a surface times the circle

The value of the pair functional of the product on a coloured curve system, the curves in one
slice beside coloured fibres in the regions, obeys the rules of the colours, sums to the value
on the empty link without curves, and gives the values of all lifts.

## Main results

* `Canon.exists_colourRule`: the rule.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- The pair functional of the product of a surface and the circle gives values to coloured curve
systems which obey the rules of the colours and compute the values of lifts. -/
theorem exists_colourRule {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : ManifoldOrientation (𝓡 2) X) (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    (e : (X × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (o.prod TQFT.circleOrientation) N.orientation e)
    {r : ℕ} (hr : 3 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (Φ : SkeinModule N.orientation ℂ A →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) A K v →
      v = Φ (SkeinModule.mk N.orientation ℂ A K)) :
    ∃ val : CurveSystem X → (X → ℤ) → ℂ, IsColourRule A r val ∧
      (∀ C : CurveSystem X, C.numCurves = 0 →
        ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), val C (fun _ => s) =
          Φ (SkeinModule.mk N.orientation ℂ A (FramedLink.emptyLink (𝓡 3) N.carrier))) ∧
      ∀ (C : CurveSystem X) (b : Fin C.numCurves → ℤ)
        (L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)), C.IsLift b L →
        ∀ (l rt : (X → ℤ) → Fin C.numCurves → ℤ),
          (∀ σ ∈ C.colourings r, ∀ i, C.IsSideColours o σ i (l σ i) (rt σ i)) →
        Φ (SkeinModule.mk N.orientation ℂ A (L.map e.contMDiff e.injective
            fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)) =
          ∑ᶠ σ ∈ C.colourings r, (∏ i, windingPhase A (b i) (l σ i) (rt σ i)) * val C σ := by
  obtain ⟨Ψ, hΨ, hmap, hempty⟩ := CurveSystem.exists_sectorForm (o := o) N e he hr hA Φ hΦ
  refine ⟨CurveSystem.sectorValue r Ψ,
    ⟨fun C C' σ σ' h h' => CurveSystem.sectorValue_congr h h',
      fun C σ _ x hx hd => CurveSystem.sectorValue_eq_zero hx hd,
      fun C C' σ σ' f hf hfi hσ hσ' hsupp hdisj heq =>
        CurveSystem.sectorValue_circle hA (by omega) hΨ C C' σ σ' f hf hfi hσ hσ' hsupp hdisj heq,
      fun C C' σ σ' w hwo hws hwi hσ hσ' hC hC' hout heq hl hrt =>
        CurveSystem.sectorValue_saddle hA (by omega) hΨ hwo hws hwi hσ hσ' hC hC' hout heq hl hrt⟩,
    fun C hC => (CurveSystem.sum_sectorValue_of_numCurves_eq_zero hA (by omega) hΨ hC).trans
      hempty.symm,
    fun C b L hL l rt hside =>
      (hmap L).trans (CurveSystem.apply_mk_eq_finsum hA (by omega) hΨ hL l rt hside)⟩

end Canon

end
