/-
The handles of a surgery with both orientations reversed.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.ExtensionReverse
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleGerm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# Reversed handles

With both orientations reversed, a surgery has the tubes with conjugated discs and the new tubes
with reversed cores, and its handles are the reversed handles with the second coordinate
conjugated.

## Main results

* `BordismPresentation.Signature.isFramedSurgeryGluing_reverse`.
* `BordismPresentation.Signature.IsHandleModel.reverse`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Canon (IsFramedSurgeryGluing coreCircle circleDir exchangeCircles discConj coreReversalDiffeo)
open Canon.RokhlinTrace (handleTube)

noncomputable section

namespace BordismPresentation.Signature

open BordismB

variable {N N' : ClosedOrientedManifold 3} {ι : Type*} {τ : ι → Circle × ℂ → N.carrier}
  {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}

/-- Conjugating the disc keeps the core. -/
theorem coreCircle_conj_disc (f : Circle × ℂ → N.carrier) :
    coreCircle (fun q : Circle × ℂ => f (q.1, conj q.2)) = coreCircle f :=
  congrArg range (funext fun z => congrArg (fun w => f (z, w)) (map_zero conj))

/-- **A surgery with both orientations reversed.** -/
theorem isFramedSurgeryGluing_reverse
    (g : IsFramedSurgeryGluing N.orientation.toOther N'.orientation.toOther τ σ ψ) :
    IsFramedSurgeryGluing N.reverse.orientation.toOther N'.reverse.orientation.toOther
      (fun i q => τ i (q.1, conj q.2)) (fun i q => σ i (q.1⁻¹, q.2)) ψ := by
  have hc : ∀ i, coreCircle (fun q : Circle × ℂ => τ i (q.1, conj q.2)) = coreCircle (τ i) :=
    fun i => coreCircle_conj_disc (τ i)
  have hc' : ∀ i, coreCircle (fun q : Circle × ℂ => σ i (q.1⁻¹, q.2)) = coreCircle (σ i) :=
    fun i => Subset.antisymm (range_subset_iff.2 fun z => ⟨z⁻¹, rfl⟩)
      (range_subset_iff.2 fun z => ⟨z⁻¹, by simp⟩)
  refine
    { link := ⟨fun i => ?_, fun i j hij => (g.link.disjoint hij).mono
        (range_comp_subset_range discConj (τ i)) (range_comp_subset_range discConj (τ j)),
        g.link.finite⟩
      newTube_isOpenEmbedding := fun i =>
        (g.newTube_isOpenEmbedding i).comp coreReversalDiffeo.toHomeomorph.isOpenEmbedding
      newTube_isLocalDiffeomorph := fun i q =>
        (coreReversalDiffeo.isLocalDiffeomorph q).comp _ _ (g.newTube_isLocalDiffeomorph i _)
      newTube_disjoint := fun i j hij =>
        (congrArg₂ (fun a b : Set N'.carrier => Disjoint a b) (hc' i) (hc' j)).mpr
          (g.newTube_disjoint hij)
      contMDiffOn := (iUnion_congr hc).symm ▸ g.contMDiffOn
      injOn := (iUnion_congr hc).symm ▸ g.injOn
      image_compl := (congrArg₂ (fun a b => ψ '' aᶜ = bᶜ) (iUnion_congr hc)
        (iUnion_congr hc')).mpr g.image_compl
      orientation := fun p hp => Canon.preservesOrientationAt_neg_neg_iff.2
        (g.orientation p fun i hi => hp i ((hc i).symm ▸ hi))
      gluing := fun i z x hx => ?_
      nhds_le_map := fun p _ h => absurd h (Canon.not_isBoundaryPoint p) }
  · have h := (g.link.tube i).comp_discConj
    rw [← hc i] at h
    exact h
  · have h := g.gluing i z (conj x) (by simpa using hx)
    have he := exchangeCircles_flip false true (q := (z, x)) hx
    simp only [circleFlip, Canon.Link.discFlip, Bool.false_eq_true, if_false, if_true] at he
    rw [h]
    exact congrArg (σ i) he

/-- **The reversed handles are the handles of the reversed surgery.** -/
theorem IsHandleModel.reverse {ρ : ℝ → ℝ} {H : EndCobordism N N'}
    {left : ℝ × N.carrier → H.carrier} {handle : ι → ℂ × ℂ → H.carrier}
    (hH : IsHandleModel ρ τ σ ψ H left handle) :
    IsHandleModel (N := N.reverse) (N' := N'.reverse) ρ (fun i q => τ i (q.1, conj q.2))
      (fun i q => σ i (q.1⁻¹, q.2)) ψ H.reverse left (fun i x => handle i (x.1, conj x.2)) := by
  have hC : (⋃ i, coreCircle (fun q : Circle × ℂ => τ i (q.1, conj q.2))) =
      ⋃ i, coreCircle (τ i) := iUnion_congr fun i => coreCircle_conj_disc (τ i)
  let P : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE
  refine
    { profile := hH.profile
      gluing := isFramedSurgeryGluing_reverse hH.gluing
      isLocalDiffeomorphAt_left := fun v p hp => hH.isLocalDiffeomorphAt_left v p (hC ▸ hp)
      injOn_left := hC ▸ hH.injOn_left
      preservesAt_left := fun v p hp => ?_
      isLocalDiffeomorph_handle := fun i x => (P.toDiffeomorph.isLocalDiffeomorph x).comp _ _
        (hH.isLocalDiffeomorph_handle i _)
      handle_eq_left := fun i x h1 h2 => ?_
      handle_eq_handle := fun i j x y hx he => ?_
      handle_ne_left := fun i x v p hx hp =>
        hH.handle_ne_left i _ v p (hx.imp_right fun h => by simp [h]) (hC ▸ hp)
      cover := fun z => ?_
      inMap_eq := fun t p hp => hH.inMap_eq t p (hC ▸ hp)
      outMap_eq := fun t p hp => hH.outMap_eq t p (hC ▸ hp)
      inMap_core := fun i t z => ?_
      outMap_core := fun i t z => ?_ }
  · show (Manifold.lineOrientation.prod (-N.orientation) :
      Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.carrier)).PreservesAt (-H.orientation)
        left (v, p)
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preservesAt_neg_neg_iff.2 (hH.preservesAt_left v p (hC ▸ hp))
  · show handle i (x.1, conj x.2) = left ((handleTube x).2, τ i ((handleTube x).1.1,
      conj (handleTube x).1.2))
    refine (hH.handle_eq_left i (x.1, conj x.2) h1 (by simpa using h2)).trans ?_
    simp [handleTube]
  · obtain ⟨rfl, hxy⟩ := hH.handle_eq_handle i j (x.1, conj x.2) (y.1, conj y.2)
      (hx.imp_right fun h => by simp [h]) he
    exact ⟨rfl, P.injective hxy⟩
  · rcases hH.cover z with ⟨v, p, hp, hz⟩ | ⟨i, x, hx, hz⟩
    · exact .inl ⟨v, p, hC.symm ▸ hp, hz⟩
    · refine .inr ⟨i, (x.1, conj x.2), hx.imp_right fun h => by simp [h], ?_⟩
      show handle i (x.1, conj (conj x.2)) = z
      rw [Complex.conj_conj]
      exact hz
  · show H.inMap (t, τ i (z, conj 0)) = handle i (_, conj 0)
    rw [map_zero]
    exact hH.inMap_core i t z
  · show H.outMap (t, σ i (z⁻¹, 0)) = handle i (0, conj _)
    rw [hH.outMap_core, map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]

end BordismPresentation.Signature

end
