/-
Isotopic admissible based diagrams are related by small translates and small fingers.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.SmallMoves
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings

/-!
# Isotopies of based diagrams from small moves

An isotopy between admissible based diagrams on one surface is replaced by four witnessed moves of
one family each.  A move of the lower circles is, by an ambient isotopy that carries them, a
diffeomorphism followed by a move of the upper circles.  So a relation that can be traced through
diffeomorphisms and holds for small translates and small fingers holds between the two diagrams.

## Main results

* `FarFloer.Based.Isotopy.IsMoveRelation.of_witnessedMove_lower`: a move of the lower circles.
* `FarFloer.Based.Isotopy.IsMoveRelation.of_isotopic`: isotopic admissible diagrams are related.
-/

noncomputable section

open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness disjoint_of_isotopy crosses_swap)
open scoped Manifold ContDiff

namespace FarFloer.Based.Isotopy

variable {R : BasedDiagram → BasedDiagram → Prop} {D : BasedDiagram}
  {a c c' : Fin D.d → Circle → D.Surface}

/-- A witnessed move of the upper circles keeps a relation, whatever the lower ones are. -/
theorem IsMoveRelation.of_witnessedMove_upper (hR : IsMoveRelation R)
    (htr : IsTranslateInvariant R) (hfi : IsFingerInvariant R) (ha : IsDiagramFamily D a)
    (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses a c)
    (hx' : CurveFamily.Crosses a c') (h : IsWitnessedMove D ∅ a c c') :
    R (withCircles ha hc hx) (withCircles ha hc' hx') :=
  hR.of_witnessedMove htr hfi (D := withCircles ha hc hx)
    ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩
    ⟨hc'.isSmoothEmbedding, hc'.disjoint, hc'.w_notMem, hc'.component⟩ hx hx' h

/-- **A witnessed move of the lower circles keeps a relation**: the ambient isotopy that carries
them moves the upper ones by a witnessed move. -/
theorem IsMoveRelation.of_witnessedMove_lower (hR : IsMoveRelation R)
    (htr : IsTranslateInvariant R) (hfi : IsFingerInvariant R) (ha : IsDiagramFamily D a)
    (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses c a)
    (hx' : CurveFamily.Crosses c' a) (h : IsWitnessedMove D ∅ a c c') :
    R (withCircles hc ha hx) (withCircles hc' ha hx') := by
  obtain ⟨Q, hQ, hwit, hiso⟩ := h
  rw [union_empty] at hiso
  set A : Set D.Surface := range D.w ∪ Q with hAdef
  have hA : IsClosed A := ((finite_range D.w).union hQ).isClosed
  obtain ⟨Φ, hΦ, -, hid, hfix, hcarry⟩ :=
    BP.exists_diffeotopy_of_isSmoothCircleIsotopy hA isCompact_univ (subset_univ _) hiso
  -- the circles carried by the ambient isotopy
  set u : Fin D.d → Circle → D.Surface := fun i => Φ 1 ∘ a i with hudef
  have haA : ∀ i, Disjoint (range (a i)) A := fun i =>
    ((disjoint_union_right.1 hwit.1).1.mono_right
      (subset_iUnion (fun i => range (a i)) i)).symm
  have hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (u i) := fun i =>
    (ha.isSmoothEmbedding i).diffeomorph_comp (Φ 1)
  have hdis : ∀ s, Pairwise fun i j =>
      Disjoint (range (⇑(Φ s) ∘ a i)) (range (⇑(Φ s) ∘ a j)) := fun s i j hij => by
    simp only [range_comp]
    exact disjoint_image_of_injective (Φ s).injective (ha.disjoint hij)
  have hau : IsSmoothCircleIsotopy A a u := by
    refine ⟨fun i p => Φ p.1 (a i p.2), fun i => hΦ.comp (contMDiff_fst.prodMk
      ((ha.isSmoothEmbedding i).contMDiff.comp contMDiff_snd)), ?_, rfl,
      fun t _ => ⟨fun i => ⟨(ha.isSmoothEmbedding i).diffeomorph_comp (Φ t), ?_⟩, hdis t⟩⟩
    · simp only [hid]
      rfl
    · refine disjoint_left.2 ?_
      rintro _ ⟨v, rfl⟩ hv
      exact disjoint_left.1 (haA i) (mem_range_self v)
        ((Φ t).injective (hfix t _ hv) ▸ hv)
  have hu : IsDiagramFamily D u := ha.move hA subset_union_left hau hemb (hdis 1)
  -- the carried families cross
  have hcu : CurveFamily.Crosses (fun i => Φ 1 ∘ c i) u := fun i j s t =>
    MOV.crosses_comp (Φ 1) (fun i => (hc.isSmoothEmbedding i).contMDiff)
      (fun i => (ha.isSmoothEmbedding i).contMDiff) hx i j s t
  have hlow : range (fun i => range (Φ 1 ∘ c i)) = range (range ∘ c') := by
    rw [← hcarry]
    exact congrArg range (funext fun i => range_comp (Φ 1) (c i))
  have hτ : ∀ i, ∃ k, range (c' i) = range (Φ 1 ∘ c k) := fun i => by
    obtain ⟨k, hk⟩ := hlow.symm.le (mem_range_self i)
    exact ⟨k, hk.symm⟩
  choose τ hτ using hτ
  have hx'' : CurveFamily.Crosses c' u := crosses_swap fun j i t s hts =>
    HS.transverse_of_range_eq (hemb j) ((hc.isSmoothEmbedding (τ i)).diffeomorph_comp (Φ 1))
      (hc'.isSmoothEmbedding i) (hτ i) (crosses_swap hcu j (τ i)) hts
  have hwc' : IsCircleWitness (range D.w) Q a c' := hwit.move hA subset_rfl hiso
  have hw'' : IsCircleWitness (range D.w) Q c' u :=
    (hwc'.symm).move hA subset_rfl hau
  have h₁ : R (withCircles hc ha hx) (withCircles hc' hu hx'') :=
    hR.diffeomorphism (P := withCircles hc ha hx) (Q := withCircles hc' hu hx'') (Φ 1)
      (isAdmissible_withCircles _ _ _ hwit.symm) (isAdmissible_withCircles _ _ _ hw'')
      ⟨Signs.isOrientationPreservingOn_of_diffeotopy Φ hΦ hid 1, hlow, rfl,
        (image_congr fun y hy => hfix 1 y (Or.inl hy)).trans (image_id' _)⟩
  refine hR.trans h₁ (hR.of_witnessedMove_upper htr hfi hc' hu ha hx'' hx' ?_)
  refine ⟨Q, hQ, hw'', ?_⟩
  rw [union_empty]
  exact MOV.isSmoothCircleIsotopy_symm hau

/-- **Isotopic admissible based diagrams on one surface are related** by a relation that holds
for diffeomorphisms, small translates and small fingers. -/
theorem IsMoveRelation.of_isotopic (hR : IsMoveRelation R) (htr : IsTranslateInvariant R)
    (hfi : IsFingerInvariant R) (hD : D.IsAdmissible) {a₁ c₁ : Fin D.d → Circle → D.Surface}
    (ha₁ : IsDiagramFamily D a₁) (hc₁ : IsDiagramFamily D c₁)
    (hx₁ : CurveFamily.Crosses a₁ c₁) (hD₁ : (withCircles ha₁ hc₁ hx₁).IsAdmissible)
    (Ha : IsSmoothCircleIsotopy (range D.w) D.lower a₁)
    (Hc : IsSmoothCircleIsotopy (range D.w) D.upper c₁) :
    R D (withCircles ha₁ hc₁ hx₁) := by
  obtain ⟨a', c', ha', hc', hxa, hxac, hxc, M₁, M₂, M₃, M₄⟩ :=
    exists_witnessed_segments (z := ∅) hD finite_empty (by simp) ha₁ hc₁ hx₁ hD₁
      (by rwa [union_empty]) (by rwa [union_empty])
  have h₀ : R D (withCircles (isDiagramFamily_lower D) (isDiagramFamily_upper D) D.transverse) :=
    hR.diffeomorphism (P := D)
      (Q := withCircles (isDiagramFamily_lower D) (isDiagramFamily_upper D) D.transverse)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) hD hD D.isPointedDiffeomorphism_refl
  have h₁ := hR.of_witnessedMove_lower htr hfi (isDiagramFamily_upper D)
    (isDiagramFamily_lower D) ha' D.transverse hxa M₁
  have h₂ := hR.of_witnessedMove_upper htr hfi ha' (isDiagramFamily_upper D) hc' hxa hxac M₂
  have h₃ := hR.of_witnessedMove_lower htr hfi hc' ha' ha₁ hxac hxc M₃
  have h₄ := hR.of_witnessedMove_upper htr hfi ha₁ hc' hc₁ hxc hx₁ M₄
  exact hR.trans (hR.trans (hR.trans (hR.trans h₀ h₁) h₂) h₃) h₄

end FarFloer.Based.Isotopy

end
