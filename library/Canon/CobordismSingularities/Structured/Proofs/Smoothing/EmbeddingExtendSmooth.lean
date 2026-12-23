import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedEmbeddingComp
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.EmbeddingExtend
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.EmbeddingLifted
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentCone

/-!
# Extending embeddings smooth along some of the parameters

An embedding of a banded family over the parameters of an open set of `V₂`, with images smooth
along `V₁`, extends from a neighbourhood of a closed subset to an embedding into more coordinates
over all parameters, with images smooth along `V₁`.

## Main results

* `CobordismSingularities.StrataSmoothing.IsSmoothAlongFst.image`: moved families.
* `StrataCoords.IsBanded.exists_embedding_extend_smoothAlongFst`.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E E' V₁ P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [NormedAddCommGroup V₁]
  [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [TopologicalSpace P] {n : ℕ}
  {S : Set (E × (V₁ × P))}

/-- A family smooth along `V₁`, moved by a linear map with a left inverse, is smooth along
`V₁`. -/
theorem IsSmoothAlongFst.image (h : IsSmoothAlongFst n S) (L : E →L[ℝ] E') (G : E' →L[ℝ] E)
    (hGL : ∀ e, G (L e) = e) : IsSmoothAlongFst n ((fun q ↦ (L q.1, q.2)) '' S) := by
  let L' : E × V₁ →L[ℝ] E' × V₁ := L.prodMap (ContinuousLinearMap.id ℝ V₁)
  have hset : overSnd ((fun q : E × (V₁ × P) ↦ (L q.1, q.2)) '' S) =
      Prod.map L' id '' overSnd S := by
    ext ⟨⟨e', v⟩, t⟩
    constructor
    · rintro ⟨⟨e, s⟩, hq, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨((e, v), t), hq, rfl⟩
    · rintro ⟨⟨⟨e, v₀⟩, t₀⟩, hq, he⟩
      obtain ⟨h₁, rfl⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      exact ⟨(e, (v₀, t₀)), hq, rfl⟩
  refine ⟨hset ▸ h.submanifold.image_of_retraction L'
    (G.prodMap (ContinuousLinearMap.id ℝ V₁)) (fun x ↦ Prod.ext (hGL x.1) rfl), fun q hq ↦ ?_⟩
  rw [hset] at hq ⊢
  obtain ⟨p, hp, rfl⟩ := hq
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨y, hy, hyv⟩ := (h.submersive p hp).symm ▸ Submodule.mem_top (x := v)
  refine ⟨L' y, ?_, hyv⟩
  refine (Submodule.span_le (p := (StrataCoords.tangent (Prod.map L' id '' overSnd S)
    (L' p.1, p.2)).comap L'.toLinearMap)).2 (fun z hz ↦ Submodule.subset_span ?_) hy
  exact Canon.Bordism.mapsTo_tangentConeAt L' (fun x hx ↦ by exact ⟨(x, p.2), hx, rfl⟩) p.1 hz

namespace StrataCoords

variable {V₂ : Type} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {k M r : ℕ} {hM : k ≤ M} {hr : k ≤ r} {hT hT' : ∀ p ∈ (∅ : Set ℕ), k ≤ p}
  {d : Fin (k + 1) → ℕ} {S : Fin (k + 1) → Set ((Fin M → ℝ) × (V₁ × V₂))}
  {D : Set (V₁ × V₂)} {ε w₀ : V₁ × V₂ → ℝ} {U H : Set V₂}
  {ι₀ : Fin (k + 1) → (Fin M → ℝ) × (V₁ × V₂) → (Fin r → ℝ)}

/-- **Extension of embeddings smooth along the first parameter.** An embedding over an open set
`U` of `V₂` whose images are smooth along `V₁` extends, from a neighbourhood of a closed set in
`U`, to one into more coordinates over all parameters whose images are smooth along `V₁`. -/
theorem IsBanded.exists_embedding_extend_smoothAlongFst
    (hS : (standardCoords hM ∅ hT).IsBanded d S D ε) (hU : IsOpen U) (hH : IsClosed H)
    (hHU : H ⊆ U)
    (h₀ : (standardCoords hM ∅ hT).IsBandedEmbedding (standardCoords hr ∅ hT')
      (fun j ↦ S j ∩ Prod.snd ⁻¹' (Prod.snd ⁻¹' U)) (D ∩ Prod.snd ⁻¹' U) w₀ ι₀)
    (hsm : ∀ j, IsSmoothAlongFst (d j)
      (embImage ι₀ (fun j ↦ S j ∩ Prod.snd ⁻¹' (Prod.snd ⁻¹' U)) j)) :
    ∃ R, ∃ hR : k ≤ R, r ≤ R ∧ ∃ w ι,
      (standardCoords hM ∅ hT).IsBandedEmbedding (standardCoords hR ∅ hT) S D w ι ∧
      (∀ s ∈ D, w s ≤ ε s) ∧ (∀ j, IsSmoothAlongFst (d j) (embImage ι S j)) ∧
      ∃ O, IsOpen O ∧ H ⊆ O ∧ ∀ j, ∀ q ∈ S j, q.2.2 ∈ O →
        extendZero R (ι j q) = extendZero r (ι₀ j q) := by
  obtain ⟨O₂, hO₂, hHO₂, hO₂U⟩ := normal_exists_closure_subset hH hU hHU
  obtain ⟨R, hR, hrR, w₁, ι₁, h₁, hw₁, O, hO, hFO, -, heq⟩ :=
    hS.exists_embedding_extend (hU.preimage continuous_snd) h₀
      (F := D ∩ Prod.snd ⁻¹' closure O₂) (fun s hs ↦ ⟨hs.1, hO₂U hs.2⟩)
      fun s hs ↦ ⟨hs.2, (isClosed_closure.preimage continuous_snd).closure_subset
        (closure_mono inter_subset_right hs.1)⟩
  have heq' : ∀ j, ∀ q ∈ S j, q.2.2 ∈ closure O₂ → ι₁ j q = widenCoords r R (ι₀ j q) :=
    fun j q hq h ↦ extendZero_injective R <| ((heq q (hFO ⟨hS.dom j q hq, h⟩)).2 j).trans
      (extendZero_widenCoords hrR _).symm
  have := FiniteDimensional.proper ℝ (V₁ × V₂)
  have hT₁ := h₁.isBanded_embImage hS hw₁
  have hsm₁ : ∀ j, IsSmoothAlongFst (d j)
      (embImage ι₁ S j ∩ Prod.snd ⁻¹' (D ∩ Prod.snd ⁻¹' O₂)) := fun j ↦ by
    convert ((hsm j).inter_open ((hS.isOpen_dom.inter (hO₂.preimage continuous_snd)).preimage
      continuous_snd)).image (widenCoords r R) (widenCoords R r) (fun e ↦
      extendZero_injective r (funext fun p ↦ ?_)) using 1
    · ext z
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hz⟩
        exact ⟨(ι₀ j q, q.2), ⟨⟨q, ⟨hq, hO₂U (subset_closure hz.2)⟩, rfl⟩, hz⟩,
          Prod.ext (heq' j q hq (subset_closure hz.2)).symm rfl⟩
      · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hz⟩, rfl⟩
        exact ⟨⟨q, hq.1, Prod.ext (heq' j q hq.1 (subset_closure hz.2)) rfl⟩, hz⟩
    · by_cases hp : p < r
      · simp [widenCoords, entry_apply, extendZero, hp, hp.trans_le hrR]
      · simp [extendZero, hp]
  obtain ⟨w₂, G, hG, -, ⟨O', hO', hHO', hGid⟩, hGim⟩ :=
    hT₁.exists_embedding_smooth_along hO₂ hH hHO₂ hsm₁
  refine ⟨R, hR, hrR, fun s ↦ min (w₁ s) (w₂ s), fun j q ↦ G j (ι₁ j q, q.2),
    h₁.comp hG hS.isOpen_dom fun j q hq ↦ hS.dom j q hq,
    fun s hs ↦ (min_le_left _ _).trans (hw₁ s hs), fun j ↦ ?_,
    O' ∩ O₂, hO'.inter hO₂, subset_inter hHO' hHO₂, fun j q hq h ↦ ?_⟩
  · have himage : embImage (fun j q ↦ G j (ι₁ j q, q.2)) S j = embImage G (embImage ι₁ S) j :=
      (image_image (fun z ↦ (G j z, z.2)) (fun q ↦ (ι₁ j q, q.2)) (S j)).symm
    rw [himage]
    exact hGim j
  · show extendZero R (G j (ι₁ j q, q.2)) = _
    rw [hGid j _ ⟨q, hq, rfl⟩ h.1]
    show extendZero R (ι₁ j q) = _
    rw [heq' j q hq (subset_closure h.2), extendZero_widenCoords hrR]

end StrataCoords

end CobordismSingularities.StrataSmoothing
