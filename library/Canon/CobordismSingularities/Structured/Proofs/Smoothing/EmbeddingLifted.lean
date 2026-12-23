import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedLift
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.EmbeddingSmooth
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothAlongBase

/-!
# Embeddings from lifted fields

A banded family with, over an open set of the second parameters over which it is smooth along the
first ones, a banded field with lifts of their tangent vectors has an embedding which is the
identity near a closed set in that open set and makes it smooth along the first parameters.  Such
fields exist, so the smoothness over the open set alone gives the embedding.

## Main results

* `IsSmoothAlongFst.inter_open`, `IsLiftedField.inter_open`: restriction to open sets.
* `StrataCoords.IsBanded.exists_embedding_of_liftedField`,
  `StrataCoords.IsBanded.exists_embedding_smooth_along`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E V₁ V₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {S O : Set (E × (V₁ × V₂))}

omit [FiniteDimensional ℝ E] in
/-- At a point of an open set the tangent spaces of a family and of its part there agree. -/
theorem tangent_inter_open {P : Type} [TopologicalSpace P] {S O : Set (E × P)} (hO : IsOpen O)
    {q : E × P} (hq : q ∈ O) : StrataCoords.tangent (S ∩ O) q = StrataCoords.tangent S q :=
  congrArg (Submodule.span ℝ) (tangentConeAt_congr
    (nhdsWithin_inter_of_mem' (s := {e : E | (e, q.2) ∈ S}) (mem_nhdsWithin_of_mem_nhds
      ((hO.preimage (Continuous.prodMk_left q.2)).mem_nhds hq))))

variable [FiniteDimensional ℝ V₁]

omit [NormedSpace ℝ V₂] in
/-- The part of a family smooth along the first parameter in an open set is smooth along it. -/
theorem IsSmoothAlongFst.inter_open {n : ℕ} (h : IsSmoothAlongFst n S) (hO : IsOpen O) :
    IsSmoothAlongFst n (S ∩ O) := by
  have hO' : IsOpen (overSnd O) := isOpen_overSnd hO
  refine ⟨IsFibrewiseSubmanifold.of_local fun q hq ↦
    ⟨_, _, h.submanifold, hq.1, hO', hq.2, fun x hx ↦ and_iff_left hx⟩, fun q hq ↦ ?_⟩
  rw [show overSnd (S ∩ O) = overSnd S ∩ overSnd O from rfl, tangent_inter_open hO' hq.2]
  exact h.submersive q hq.1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V₁] in
/-- A lifted field restricts to the part of the family in an open set. -/
theorem IsLiftedField.inter_open {C : E × (V₁ × V₂) → E →L[ℝ] E}
    {Λ : E × (V₁ × V₂) → V₁ →L[ℝ] E} {W : Set (E × (V₁ × V₂))} (h : IsLiftedField S C Λ W)
    (hO : IsOpen O) : IsLiftedField (S ∩ O) C Λ W := by
  refine ⟨⟨h.field.isOpen, fun q hq ↦ h.field.subset hq.1, h.field.controlled,
    fun q hq ↦ h.field.idem q hq.1, fun q hq ↦ ?_⟩, h.smooth_field, h.smooth_lift,
    fun q hq v ↦ ?_⟩
  · show _ = StrataCoords.tangent (S ∩ O) q
    rw [tangent_inter_open hO hq.2]
    exact h.field.ker_eq q hq.1
  · show _ ∈ StrataCoords.tangent (overSnd S ∩ overSnd O) q
    have ht := tangent_inter_open (S := overSnd S) (isOpen_overSnd hO) hq.2
    rw [ht]
    exact h.lift_mem q hq.1 v

namespace StrataCoords

variable [FiniteDimensional ℝ V₂] {k : ℕ} {B : StrataCoords E k} {d : Fin (k + 1) → ℕ}
  {S : Fin (k + 1) → Set (E × (V₁ × V₂))} {D : Set (V₁ × V₂)} {ε : V₁ × V₂ → ℝ} {U H : Set V₂}

/-- **Embeddings smooth along the first parameter, from lifts.** A banded family over `V₁ × V₂`,
smooth along `V₁` over an open set `U` of `V₂` with there a banded field with lifts, has an
embedding which is the identity near a closed set in `U` and has images smooth along `V₁`. -/
theorem IsBanded.exists_embedding_of_liftedField (hS : B.IsBanded d S D ε) (hU : IsOpen U)
    (hH : IsClosed H) (hHU : H ⊆ U)
    (hsm : ∀ j, IsSmoothAlongFst (d j) (S j ∩ Prod.snd ⁻¹' (D ∩ Prod.snd ⁻¹' U)))
    {w₀ : V₁ × V₂ → ℝ} (hw₀ : ContinuousOn w₀ (D ∩ Prod.snd ⁻¹' U))
    (hw₀0 : ∀ s ∈ D ∩ Prod.snd ⁻¹' U, 0 < w₀ s)
    {C₀ : Fin (k + 1) → E × (V₁ × V₂) → E →L[ℝ] E}
    {Λ : Fin (k + 1) → E × (V₁ × V₂) → V₁ →L[ℝ] E} {W₀ : Fin (k + 1) → Set (E × (V₁ × V₂))}
    (hC₀ : B.IsBandedField ∅ (fun j ↦ S j ∩ Prod.snd ⁻¹' (D ∩ Prod.snd ⁻¹' U))
      (fun q ↦ w₀ q.2) C₀ W₀)
    (hlift : ∀ j, IsLiftedField (S j ∩ Prod.snd ⁻¹' (D ∩ Prod.snd ⁻¹' U)) (C₀ j) (Λ j) (W₀ j)) :
    ∃ (w : V₁ × V₂ → ℝ) (G : Fin (k + 1) → E × (V₁ × V₂) → E),
      B.IsBandedEmbedding B S D w G ∧ (∀ s ∈ D, w s ≤ ε s) ∧
      (∃ O, IsOpen O ∧ H ⊆ O ∧ ∀ j, ∀ q ∈ S j, q.2.2 ∈ O → G j q = q.1) ∧
      ∀ j, IsSmoothAlongFst (d j) (embImage G S j) := by
  refine hS.exists_embedding_smoothAlongFst hU hH hHU hw₀ hw₀0 hC₀
    fun O hO hOU j C g W' hg hC ↦ ?_
  let D₁ : Set (V₁ × V₂) := D ∩ Prod.snd ⁻¹' O
  have hD₁ : IsOpen D₁ := hS.isOpen_dom.inter (hO.preimage continuous_snd)
  have hpre : IsOpen (Prod.snd ⁻¹' D₁ : Set (E × (V₁ × V₂))) := hD₁.preimage continuous_snd
  have hset : S j ∩ Prod.snd ⁻¹' (D ∩ Prod.snd ⁻¹' U) ∩ Prod.snd ⁻¹' D₁ =
      S j ∩ Prod.snd ⁻¹' D₁ :=
    Set.ext fun q ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1, hOU h.2.2⟩, h.2⟩⟩
  obtain ⟨M, hM, hSM, hgM⟩ := hg.exists_isSmoothAlongBase
    (.of_local fun q hq ↦ ⟨_, _, hS.submanifold j, hq.1, hpre, hq.2,
      fun x hx ↦ and_iff_left hx⟩) hD₁
    (hset ▸ (hsm j).inter_open hpre) (hset ▸ (hlift j).inter_open hpre)
    fun q hq hqD ↦ hC q hq hqD.2
  exact ⟨M, hM, fun q hq hqO ↦ hSM ⟨hq, hS.dom j q hq, hqO⟩, hgM⟩

/-- **Embeddings smooth along the first parameter.** A banded family over `V₁ × V₂` smooth along
`V₁` over an open set `U` of `V₂` has an embedding which is the identity near a closed set in `U`
and has images smooth along `V₁`. -/
theorem IsBanded.exists_embedding_smooth_along (hS : B.IsBanded d S D ε) (hU : IsOpen U)
    (hH : IsClosed H) (hHU : H ⊆ U)
    (hsm : ∀ j, IsSmoothAlongFst (d j) (S j ∩ Prod.snd ⁻¹' (D ∩ Prod.snd ⁻¹' U))) :
    ∃ (w : V₁ × V₂ → ℝ) (G : Fin (k + 1) → E × (V₁ × V₂) → E),
      B.IsBandedEmbedding B S D w G ∧ (∀ s ∈ D, w s ≤ ε s) ∧
      (∃ O, IsOpen O ∧ H ⊆ O ∧ ∀ j, ∀ q ∈ S j, q.2.2 ∈ O → G j q = q.1) ∧
      ∀ j, IsSmoothAlongFst (d j) (embImage G S j) := by
  have hD₀ : IsOpen (D ∩ Prod.snd ⁻¹' U) := hS.isOpen_dom.inter (hU.preimage continuous_snd)
  obtain ⟨w₀, C₀, Λ, W₀, hw₀, hw, hC₀⟩ :=
    exists_bandedLift hS.toIsBandedStrata hD₀ (hS.continuous_width.mono inter_subset_left)
      (fun s hs ↦ hS.width_pos s hs.1) hsm
  exact hS.exists_embedding_of_liftedField hU hH hHU hsm hw₀.continuousOn
    (fun s hs ↦ (hw s hs).1) hC₀.banded hC₀.lifted

end StrataCoords

end CobordismSingularities.StrataSmoothing
