/-
Extending by the handles of a surgery at once or in two stages.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.ExtensionIso
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleStages

/-!
# Extensions by handles in two stages

A filling extended by the handles of a surgery is the filling extended by the handles on some of
the tubes and then by those on the rest.

## Main results

* `BordismPresentation.Signature.IsHandleModel.nonempty_iso_extend_extend`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Canon (coreCircle)

noncomputable section

namespace BordismPresentation.Signature

open BordismB

namespace IsHandleModel

variable {ρ : ℝ → ℝ} {N₀ N₁ N₂ : ClosedOrientedManifold 3} {ι₁ ι₂ : Type*}
  {τ₁ : ι₁ → Circle × ℂ → N₀.carrier} {σ₁ : ι₁ → Circle × ℂ → N₁.carrier}
  {ψ₁ : N₀.carrier → N₁.carrier} {H₁ : EndCobordism N₀ N₁}
  {left₁ : ℝ × N₀.carrier → H₁.carrier} {handle₁ : ι₁ → ℂ × ℂ → H₁.carrier}
  {τ₂ : ι₂ → Circle × ℂ → N₁.carrier} {σ₂ : ι₂ → Circle × ℂ → N₂.carrier}
  {ψ₂ : N₁.carrier → N₂.carrier} {H₂ : EndCobordism N₁ N₂}
  {left₂ : ℝ × N₁.carrier → H₂.carrier} {handle₂ : ι₂ → ℂ × ℂ → H₂.carrier}
  {τ₁₂ : ι₂ → Circle × ℂ → N₀.carrier} {σ : ι₁ ⊕ ι₂ → Circle × ℂ → N₂.carrier}
  {ψ : N₀.carrier → N₂.carrier} {H : EndCobordism N₀ N₂}
  {left : ℝ × N₀.carrier → H.carrier} {handle : ι₁ ⊕ ι₂ → ℂ × ℂ → H.carrier}

/-- **Handles in two stages**: the extension by the handles of the whole surgery is the extension
by the handles of the first stage extended by those of the second. -/
theorem nonempty_iso_extend_extend [Nonempty N₀.carrier] [Nonempty N₁.carrier]
    (h₁ : IsHandleModel ρ τ₁ σ₁ ψ₁ H₁ left₁ handle₁)
    (h₂ : IsHandleModel ρ τ₂ σ₂ ψ₂ H₂ left₂ handle₂)
    (h : IsHandleModel ρ (Sum.elim τ₁ τ₁₂) σ ψ H left handle)
    (hτ : ∀ j, τ₂ j = ψ₁ ∘ τ₁₂ j)
    (hψ : ∀ p, p ∉ (⋃ c, coreCircle (Sum.elim τ₁ τ₁₂ c)) → ψ p = ψ₂ (ψ₁ p))
    (A : Filling N₀) :
    Nonempty (Filling.Iso (A.extend H) ((A.extend H₁).extend H₂)) := by
  classical
  set A₁ := A.extend H₁
  set C := A₁.extend H₂
  let i₁ : A.carrier → A₁.carrier := (A.extendGluing H₁).inl
  let k₁ : H₁.carrier → A₁.carrier := (A.extendGluing H₁).inr
  let i₂ : A₁.carrier → C.carrier := (A₁.extendGluing H₂).inl
  have hi₁ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ i₁ :=
    Manifold.OpenGluing.isLocalDiffeomorphAt_inl (A.isSmooth_extendGluing H₁)
  have hk₁ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ k₁ :=
    Manifold.OpenGluing.isLocalDiffeomorphAt_inr (A.isSmooth_extendGluing H₁)
  have hi₂ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ i₂ :=
    Manifold.OpenGluing.isLocalDiffeomorphAt_inl (A₁.isSmooth_extendGluing H₂)
  have hg₁ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (i₂ ∘ k₁) := fun z =>
    (hk₁ z).comp (𝓡 4) C.carrier (hi₂ _)
  have ha : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (i₂ ∘ i₁) := fun x =>
    (hi₁ x).comp (𝓡 4) C.carrier (hi₂ _)
  have hg₁p : H₁.orientation.Preserves C.orientation (i₂ ∘ k₁) := fun z =>
    (A₁.preserves_inl_extend H₂ _).comp (A.preserves_inr_extend H₁ z)
      ((hi₂ _).mdifferentiableAt (by simp)) ((hk₁ z).mdifferentiableAt (by simp))
  have hap : A.orientation.Preserves C.orientation (i₂ ∘ i₁) := fun x =>
    (A₁.preserves_inl_extend H₂ _).comp (A.preserves_inl_extend H₁ x)
      ((hi₂ _).mdifferentiableAt (by simp)) ((hi₁ x).mdifferentiableAt (by simp))
  obtain ⟨G, hGd, hGp, hGi, hGr, hGin, hGout⟩ := h₁.exists_stageMap h₂ h hτ hψ C.orientation
    (i₂ ∘ k₁) (A₁.extendGluing H₂).inr hg₁
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inr (A₁.isSmooth_extendGluing H₂))
    ((A₁.extendGluing H₂).inl_injective.comp (A.extendGluing H₁).inr_injective)
    (A₁.extendGluing H₂).inr_injective hg₁p (A₁.preserves_inr_extend H₂)
    (fun q => (A₁.inr_inMap H₂ q).symm) fun z z' e => by
      obtain ⟨p, hp, -⟩ := (A₁.inl_eq_inr_extend_iff H₂).1 e
      exact ⟨p, (A.extendGluing H₁).inr_injective hp⟩
  let f : A.carrier → C.carrier := fun x =>
    if x ∈ range A.endMap then G (H.inMap (A.coord x)) else i₂ (i₁ x)
  have hfend : ∀ p, f (A.endMap p) = G (H.inMap p) := fun p => by
    simp [f]
  have hmeet : ∀ x, x ∉ range A.endMap → ∀ z, i₂ (i₁ x) ≠ G z := fun x hx z e => by
    rcases hGr.subset (mem_range_self z) with ⟨z₁, h'⟩ | ⟨z₂, h'⟩
    · obtain ⟨p, hp, -⟩ := (A.inl_eq_inr_extend_iff H₁).1
        ((A₁.extendGluing H₂).inl_injective (h'.trans e.symm)).symm
      exact hx ⟨p, hp⟩
    · obtain ⟨q, hq, -⟩ := (A₁.inl_eq_inr_extend_iff H₂).1 (h'.trans e.symm).symm
      obtain ⟨p, hp, -⟩ := (A.inl_eq_inr_extend_iff H₁).1 hq.symm
      exact hx ⟨p, hp⟩
  have hev : ∀ x, x ∉ range A.endMap → i₂ ∘ i₁ =ᶠ[𝓝 x] f := fun x hx => by
    obtain ⟨s, hs, hxs, hst⟩ := A.exists_core_nhd hx (-5)
    filter_upwards [hs.mem_nhds hxs] with y hy
    by_cases hyr : y ∈ range A.endMap
    · obtain ⟨⟨t, p⟩, rfl⟩ := hyr
      rw [hfend, hGin t p (hst t p hy).le]
      show i₂ (i₁ _) = i₂ (k₁ _)
      exact congrArg i₂ (A.inr_inMap H₁ (t, p)).symm
    · exact (if_neg hyr).symm
  have hfd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := fun x => by
    by_cases hx : x ∈ range A.endMap
    · obtain ⟨p, rfl⟩ := hx
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (A.isLocalDiffeomorph_endMap p)
        ((H.isLocalDiffeomorph_inMap p).comp (𝓡 4) C.carrier (hGd _)) (Eventually.of_forall hfend)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (ha x) (hev x hx)
  have hfp : A.orientation.Preserves C.orientation f := fun x => by
    by_cases hx : x ∈ range A.endMap
    · obtain ⟨p, rfl⟩ := hx
      refine Manifold.Orientation.PreservesAt.of_comp_right (A.preserves_endMap p) ?_
        ((hfd _).mdifferentiableAt (by simp))
        ((A.isLocalDiffeomorph_endMap p).mdifferentiableAt (by simp))
      exact ((hGp _).comp (H.preserves_inMap p) ((hGd _).mdifferentiableAt (by simp))
        ((H.isLocalDiffeomorph_inMap p).mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun q => (hfend q).symm)
    · exact (hap x).congr_of_eventuallyEq (hev x hx)
  refine A.nonempty_iso_extend H C f G hfd hGd (fun x y e => ?_) hGi hfp hGp
    (fun p => (hfend p).symm) (fun x z e => ?_) (eq_univ_of_forall fun w => ?_)
    ⟨2, 0, fun t y ht => ?_⟩
  · by_cases hx : x ∈ range A.endMap <;> by_cases hy : y ∈ range A.endMap
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      rw [hfend, hfend] at e
      rw [H.injective_inMap (hGi e)]
    · simp only [f, if_pos hx, if_neg hy] at e
      exact absurd e.symm (hmeet y hy _)
    · simp only [f, if_neg hx, if_pos hy] at e
      exact absurd e (hmeet x hx _)
    · simp only [f, if_neg hx, if_neg hy] at e
      exact (A.extendGluing H₁).inl_injective ((A₁.extendGluing H₂).inl_injective e)
  · by_contra hx
    simp only [f, if_neg hx] at e
    exact hmeet x hx z e
  · obtain ⟨y | z, rfl⟩ := (A₁.extendGluing H₂).surjective_proj w
    · obtain ⟨x | z, rfl⟩ := (A.extendGluing H₁).surjective_proj y
      · by_cases hx : x ∈ range A.endMap
        · obtain ⟨p, rfl⟩ := hx
          exact .inr (hGr.ge (.inl ⟨H₁.inMap p, congrArg i₂ (A.inr_inMap H₁ p)⟩))
        · exact .inl ⟨x, if_neg hx⟩
      · exact .inr (hGr.ge (.inl ⟨z, rfl⟩))
    · exact .inr (hGr.ge (.inr ⟨z, rfl⟩))
  · rw [add_zero, hGout t y ht]
    rfl

end IsHandleModel

end BordismPresentation.Signature
