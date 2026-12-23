/-
Surgery inside the parts of gluings and disjoint unions of surface bordisms of this library.
-/
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Bridge.Proofs.BHMV.SumCopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryReverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySum
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryTarget

/-!
# Surgery inside a part of a gluing

Surgery inside one of two bordisms of this library, read in the other part of the library, is surgery inside
any gluing of the two and inside their disjoint union, by a map that is the surgery map on that
part and the identity on the other.

## Main results

* `Canon.Bordism.IsSurgeryAlong.map`: surgery read through diffeomorphisms.
* `BordismB.IsGluing.exists_isSurgeryAlong_left`, `BordismB.IsGluing.exists_isSurgeryAlong_right`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism.IsSurgeryAlong

variable {X Y : ClosedOrientedManifold 2} {A A' B B' : Bordism X Y} {ι : Type*}
  {τ : ι → Circle × ℂ → A.carrier} {σ : ι → Circle × ℂ → A'.carrier} {ψ : A.carrier → A'.carrier}

/-- Surgery read through diffeomorphisms that preserve orientation and keep the collars near the
boundary is surgery. -/
theorem map (h : A.IsSurgeryAlong A' τ σ ψ)
    (Φ : A.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier)
    (Φ' : A'.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B'.carrier)
    (hΦ : IsOrientationPreserving A.orientation B.orientation Φ)
    (hΦ' : IsOrientationPreserving A'.orientation B'.orientation Φ')
    (hin : ∀ x, Φ ∘ A.inCollar =ᶠ[𝓝 (x, 0)] B.inCollar)
    (hout : ∀ y, Φ ∘ A.outCollar =ᶠ[𝓝 (y, 0)] B.outCollar)
    (hin' : ∀ x, Φ' ∘ A'.inCollar =ᶠ[𝓝 (x, 0)] B'.inCollar)
    (hout' : ∀ y, Φ' ∘ A'.outCollar =ᶠ[𝓝 (y, 0)] B'.outCollar) :
    B.IsSurgeryAlong B' (fun i => Φ ∘ τ i) (fun i => Φ' ∘ σ i) (Φ' ∘ ψ ∘ Φ.symm) := by
  have h' := h.map_target Φ' hΦ' hin' hout'
  have hg := h'.gluing
  have hτ : ∀ i, coreCircle (Φ ∘ τ i) = Φ '' coreCircle (τ i) := fun i => range_comp Φ _
  have hC : ∀ p : A.carrier, Φ p ∈ (⋃ i, coreCircle (Φ ∘ τ i))ᶜ ↔
      p ∈ (⋃ i, coreCircle (τ i))ᶜ := fun p => by
    rw [iUnion_congr hτ, ← image_iUnion]
    exact not_congr Φ.injective.mem_set_image
  have hmem : ∀ y ∈ (⋃ i, coreCircle (Φ ∘ τ i))ᶜ,
      Φ.symm y ∈ (⋃ i, coreCircle (τ i))ᶜ := fun y hy =>
    (hC _).1 (by rw [Φ.apply_symm_apply]; exact hy)
  refine ⟨⟨⟨fun i => ?_, fun i j hij => ?_, hg.link.finite⟩, hg.newTube_isOpenEmbedding,
    hg.newTube_isLocalDiffeomorph, hg.newTube_disjoint,
    fun y hy => ?_, fun y hy y' hy' e => ?_, ?_, fun y hy => ?_,
    fun i z w hw => ?_, fun y hy _ => ?_⟩, fun i => ?_, h'.range_newTube_subset,
    fun x => ?_, fun y => ?_⟩
  · exact (hg.link.tube i).comp_of_range_subset (subset_univ _) Φ.injective.injOn
      (fun p _ => Φ.isLocalDiffeomorph p) fun p _ => hΦ p
  · exact disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1 (hg.link.disjoint hij)
      ⟨_, rfl⟩ ⟨_, Φ.injective (hq.trans hp.symm)⟩
  · exact (((h'.isLocalDiffeomorphAt (hmem y hy)).contMDiffAt).comp
      y Φ.symm.contMDiff.contMDiffAt).contMDiffWithinAt
  · exact Φ.symm.injective (hg.injOn (hmem y hy) (hmem y' hy') e)
  · have e : Φ.symm '' (⋃ i, coreCircle (Φ ∘ τ i))ᶜ = (⋃ i, coreCircle (τ i))ᶜ :=
      Subset.antisymm (image_subset_iff.2 hmem) fun p hp =>
        ⟨Φ p, (hC p).2 hp, Φ.symm_apply_apply p⟩
    rw [← hg.image_compl, ← e, ← image_comp]
    rfl
  · have hp := hmem y fun hm => (mem_iUnion.1 hm).elim hy
    obtain ⟨p, rfl⟩ : ∃ p, Φ p = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    rw [Φ.symm_apply_apply] at hp
    have hψ : PreservesOrientationAt A.orientation B'.orientation (Φ' ∘ ψ) p :=
      hg.orientation p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)
    have hd := h'.isLocalDiffeomorphAt hp
    exact PreservesOrientationAt.of_comp_right (hΦ p)
      (hψ.congr (Eventually.of_forall fun q =>
        congrArg (Φ' ∘ ψ) (Φ.symm_apply_apply q)))
      (MDifferentiableAt.comp (g := Φ' ∘ ψ) (Φ p)
        (by rw [Φ.symm_apply_apply]; exact hd.mdifferentiableAt (by simp))
        (Φ.symm.mdifferentiable (by simp) _))
      (Φ.mdifferentiable (by simp) p)
  · show Φ' (ψ (Φ.symm (Φ (τ i (z, w))))) = _
    rw [Φ.symm_apply_apply]
    exact hg.gluing i z w hw
  · have hp := hmem y fun hm => (mem_iUnion.1 hm).elim hy
    obtain ⟨Ψ, hΨy, hΨ⟩ := (Φ.symm.isLocalDiffeomorph y).comp _ _
      (h'.isLocalDiffeomorphAt hp)
    show 𝓝 (((Φ' ∘ ψ) ∘ Φ.symm) y) ≤ Filter.map ((Φ' ∘ ψ) ∘ Φ.symm) (𝓝 y)
    rw [Filter.map_congr (eventuallyEq_of_mem (Ψ.open_source.mem_nhds hΨy) hΨ), hΨ hΨy]
    exact (Ψ.toOpenPartialHomeomorph.map_nhds_eq hΨy).ge
  · rintro _ ⟨q, rfl⟩
    exact ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h.range_subset i (mem_range_self q))
        (((Φ.isLocalDiffeomorph (τ i q)).isBoundaryPoint_iff (by simp)).2 hb)
  · filter_upwards [h'.comp_inCollar x, hin x] with q h1 h2
    show Φ' (ψ (Φ.symm (B.inCollar q))) = B'.inCollar q
    rw [← h2]
    exact (congrArg (Φ' ∘ ψ) (Φ.symm_apply_apply _)).trans h1
  · filter_upwards [h'.comp_outCollar y, hout y] with q h1 h2
    show Φ' (ψ (Φ.symm (B.outCollar q))) = B'.outCollar q
    rw [← h2]
    exact (congrArg (Φ' ∘ ψ) (Φ.symm_apply_apply _)).trans h1

end Canon.Bordism.IsSurgeryAlong

namespace BordismB.IsGluing

variable {S T R : ClosedOrientedManifold 2} {ι : Type*}

/-- Surgery inside the first part of a gluing is surgery inside the gluing. -/
theorem exists_isSurgeryAlong_left {W W' : BordismB S T} {U : BordismB T R} {X X' : BordismB S R}
    {j₁ : W.carrier → X.carrier} {j₂ : U.carrier → X.carrier}
    {j₁' : W'.carrier → X'.carrier} {j₂' : U.carrier → X'.carrier}
    (g : IsGluing W U X j₁ j₂) (g' : IsGluing W' U X' j₁' j₂')
    {τ : ι → Circle × ℂ → W.toOther.carrier} {σ : ι → Circle × ℂ → W'.toOther.carrier}
    {ψ : W.toOther.carrier → W'.toOther.carrier}
    (h : W.toOther.IsSurgeryAlong W'.toOther τ σ ψ) :
    ∃ (φ : (W.toOther.comp U.toOther).carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯
          X.toOther.carrier)
      (σ' : ι → Circle × ℂ → X'.toOther.carrier) (ψ' : X.toOther.carrier → X'.toOther.carrier),
      Canon.IsOrientationPreserving (W.toOther.comp U.toOther).orientation
        X.toOther.orientation φ ∧
      (∀ i p, φ (W.toOther.compTubes U.toOther τ i p) =
        X.toOtherPoint (j₁ (W.toOtherPoint.symm (τ i p)))) ∧
      X.toOther.IsSurgeryAlong X'.toOther
        (fun i p => X.toOtherPoint (j₁ (W.toOtherPoint.symm (τ i p)))) σ' ψ' ∧
      (∀ w ∈ Canon.coresExterior τ, ψ' (X.toOtherPoint (j₁ (W.toOtherPoint.symm w))) =
        X'.toOtherPoint (j₁' (W'.toOtherPoint.symm (ψ w)))) ∧
      ∀ u, ψ' (X.toOtherPoint (j₂ u)) = X'.toOtherPoint (j₂' u) := by
  obtain ⟨φ, hφ, hin, hout, hl, hr⟩ := g.exists_toOtherDiffeomorph
  obtain ⟨φ', hφ', hin', hout', hl', hr'⟩ := g'.exists_toOtherDiffeomorph
  obtain ⟨ψ', hψ', hpl, hpr⟩ := h.exists_comp U.toOther
  have e : ∀ i p, φ (W.toOther.compTubes U.toOther τ i p) =
      X.toOtherPoint (j₁ (W.toOtherPoint.symm (τ i p))) := fun i p => by
    rw [← hl, Equiv.apply_symm_apply]
    rfl
  refine ⟨φ, fun i => φ' ∘ W'.toOther.compTubes U.toOther σ i, φ' ∘ ψ' ∘ φ.symm, hφ, e, ?_,
    fun w hw => ?_, fun u => ?_⟩
  · have := hψ'.map φ φ' hφ hφ' hin hout hin' hout'
    rwa [show (fun i => φ ∘ W.toOther.compTubes U.toOther τ i) =
      fun i p => X.toOtherPoint (j₁ (W.toOtherPoint.symm (τ i p))) from
      funext fun i => funext (e i)] at this
  · simp only [Function.comp_apply]
    rw [← hl]
    refine (congrArg (fun x => φ' (ψ' x)) (φ.symm_apply_apply _)).trans ?_
    rw [Equiv.apply_symm_apply]
    exact (congrArg φ' (hpl w hw)).trans
      ((congrArg (fun x => φ' ((W'.toOther.gluing U.toOther).inl x))
      (Equiv.apply_symm_apply _ _).symm).trans (hl' _))
  · simp only [Function.comp_apply]
    rw [← hr]
    exact (congrArg (fun x => φ' (ψ' x)) (φ.symm_apply_apply _)).trans
      ((congrArg φ' (hpr _)).trans (hr' u))

/-- Surgery inside the second part of a gluing is surgery inside the gluing. -/
theorem exists_isSurgeryAlong_right {U : BordismB S T} {W W' : BordismB T R}
    {X X' : BordismB S R}
    {j₁ : U.carrier → X.carrier} {j₂ : W.carrier → X.carrier}
    {j₁' : U.carrier → X'.carrier} {j₂' : W'.carrier → X'.carrier}
    (g : IsGluing U W X j₁ j₂) (g' : IsGluing U W' X' j₁' j₂')
    {τ : ι → Circle × ℂ → W.toOther.carrier} {σ : ι → Circle × ℂ → W'.toOther.carrier}
    {ψ : W.toOther.carrier → W'.toOther.carrier}
    (h : W.toOther.IsSurgeryAlong W'.toOther τ σ ψ) :
    ∃ (σ' : ι → Circle × ℂ → X'.toOther.carrier) (ψ' : X.toOther.carrier → X'.toOther.carrier),
      X.toOther.IsSurgeryAlong X'.toOther
        (fun i p => X.toOtherPoint (j₂ (W.toOtherPoint.symm (τ i p)))) σ' ψ' ∧
      (∀ w ∈ (⋃ i, Canon.coreCircle (τ i))ᶜ, ψ' (X.toOtherPoint (j₂ (W.toOtherPoint.symm w))) =
        X'.toOtherPoint (j₂' (W'.toOtherPoint.symm (ψ w)))) ∧
      ∀ u, ψ' (X.toOtherPoint (j₁ u)) = X'.toOtherPoint (j₁' u) := by
  obtain ⟨φ, hφ, hin, hout, hl, hr⟩ := g.exists_toOtherDiffeomorph
  obtain ⟨φ', hφ', hin', hout', hl', hr'⟩ := g'.exists_toOtherDiffeomorph
  obtain ⟨ψ', hψ', hpr, hpl⟩ := h.exists_comp_right U.toOther
  refine ⟨fun i => φ' ∘ (U.toOther.gluing W'.toOther).inr ∘ σ i, φ' ∘ ψ' ∘ φ.symm, ?_,
    fun w hw => ?_, fun u => ?_⟩
  · have := hψ'.map φ φ' hφ hφ' hin hout hin' hout'
    rwa [show (fun i => φ ∘ (U.toOther.gluing W.toOther).inr ∘ τ i) =
      fun i p => X.toOtherPoint (j₂ (W.toOtherPoint.symm (τ i p))) from
      funext fun i => funext fun p => by
        rw [← hr, Equiv.apply_symm_apply]
        rfl] at this
  · simp only [Function.comp_apply]
    rw [← hr]
    refine (congrArg (fun x => φ' (ψ' x)) (φ.symm_apply_apply _)).trans ?_
    rw [Equiv.apply_symm_apply]
    exact (congrArg φ' (hpr w hw)).trans
      ((congrArg (fun x => φ' ((U.toOther.gluing W'.toOther).inr x))
      (Equiv.apply_symm_apply _ _).symm).trans (hr' _))
  · simp only [Function.comp_apply]
    rw [← hl]
    exact (congrArg (fun x => φ' (ψ' x)) (φ.symm_apply_apply _)).trans
      ((congrArg φ' (hpl _)).trans (hl' u))

end BordismB.IsGluing

end
