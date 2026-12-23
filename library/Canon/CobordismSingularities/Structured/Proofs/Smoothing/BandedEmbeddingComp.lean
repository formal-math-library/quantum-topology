import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedEmbedding

/-!
# Composites of banded embeddings

An embedding of a banded family followed by one of its images is an embedding of the family, of
the smaller of the two widths.

## Main results

* `CobordismSingularities.StrataSmoothing.StrataCoords.IsBandedEmbedding.radial_eq`: within the
  width the radial coordinates are kept.
* `CobordismSingularities.StrataSmoothing.StrataCoords.IsBandedEmbedding.comp`: composites.
-/

open Set Canon.Bordism
open scoped ContDiff

namespace CobordismSingularities.StrataSmoothing

variable {E F G P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace P] {k : ℕ}

namespace StrataCoords

variable {B : StrataCoords E k} {B' : StrataCoords F k}
  {B'' : StrataCoords G k} {S : Fin (k + 1) → Set (E × P)} {D : Set P} {w : P → ℝ}
  {ι : Fin (k + 1) → E × P → F}

/-- Within the width the radial coordinates are kept. -/
theorem IsBandedEmbedding.radial_eq (h : B.IsBandedEmbedding B' S D w ι) (i : Fin k)
    (j : Fin (k + 1)) (hij : j ≤ i.castSucc) {q : E × P} (hq : q ∈ S j)
    (hr : |B.radial i q.1| < w q.2) : B'.radial i (ι j q) = B.radial i q.1 := by
  have hs := h.slide i j hij q hq hr _ hr
  rw [show B.slide i (B.radial i q.1) q.1 = q.1 by simp [StrataCoords.slide]] at hs
  conv_lhs => rw [hs, B'.radial_slide, if_pos rfl]

/-- **Composites of banded embeddings.** -/
theorem IsBandedEmbedding.comp [FiniteDimensional ℝ F] (h : B.IsBandedEmbedding B' S D w ι)
    {w' : P → ℝ} {κ : Fin (k + 1) → F × P → G} (h' : B'.IsBandedEmbedding B'' (embImage ι S) D w' κ)
    (hD : IsOpen D) (hdom : ∀ j, ∀ q ∈ S j, q.2 ∈ D) :
    B.IsBandedEmbedding B'' S D (fun s ↦ min (w s) (w' s)) fun j q ↦ κ j (ι j q, q.2) := by
  have hmem : ∀ {j : Fin (k + 1)} {q : E × P}, q ∈ S j → (ι j q, q.2) ∈ embImage ι S j :=
    fun hq ↦ ⟨_, hq, rfl⟩
  have hU : IsOpen (Prod.snd ⁻¹' D : Set (E × P)) := hD.preimage continuous_snd
  have hU' : IsOpen (Prod.snd ⁻¹' D : Set (F × P)) := hD.preimage continuous_snd
  refine ⟨h.continuous_width.inf h'.continuous_width,
    fun s hs ↦ lt_min (h.width_pos s hs) (h'.width_pos s hs),
    fun j ↦ (h'.smooth j).comp (h.smooth j) hU hU' fun q hq ↦ hq,
    fun j s hs e he e' he' hee ↦ h.injOn j s hs he he' (h'.injOn j s hs (hmem he) (hmem he') hee),
    fun j q hq ↦ ?_, fun j q hq ↦ h'.support j _ (hmem hq),
    fun i j hij q hq ↦ ?_, fun i j hij q hq hpos ↦ h'.sign i j hij _ (hmem hq)
      (h.sign i j hij q hq hpos), fun i j hij q hq hge ↦ ?_, fun i j hij q hq hlt a ha ↦ ?_,
    fun i j hij q hq hlt ↦ ?_⟩
  · -- the chain rule
    intro v hv v' hv' hvv
    have hd : HasFDerivAt (fun e ↦ κ j (ι j (e, q.2), q.2))
        ((fibreDeriv (κ j) (ι j q, q.2)).comp (fibreDeriv (ι j) q)) q.1 :=
      HasFDerivAt.comp (g := fun y ↦ κ j (y, q.2)) q.1
        ((h'.smooth j).hasFDerivAt (q := (ι j q, q.2)) (hdom j q hq))
        ((h.smooth j).hasFDerivAt (hdom j q hq))
    have htan : ∀ u ∈ StrataCoords.tangent (S j) q,
        fibreDeriv (ι j) q u ∈ StrataCoords.tangent (embImage ι S j) (ι j q, q.2) := by
      refine fun u hu ↦ (Submodule.span_le (p := (StrataCoords.tangent (embImage ι S j)
        (ι j q, q.2)).comap (fibreDeriv (ι j) q).toLinearMap)).2
          (fun z hz ↦ Submodule.subset_span ?_) hu
      exact tangentConeAt_mono (by rintro _ ⟨x, hx, rfl⟩; exact hmem (q := (x, q.2)) hx)
        (((h.smooth j).hasFDerivAt (hdom j q hq)).hasFDerivWithinAt.mapsTo_tangent_cone hz)
    refine h.immersive j q hq hv hv' (h'.immersive j _ (hmem hq) (htan v hv) (htan v' hv') ?_)
    have hd' : fibreDeriv (fun q ↦ κ j (ι j q, q.2)) q =
        (fibreDeriv (κ j) (ι j q, q.2)).comp (fibreDeriv (ι j) q) := hd.fderiv
    rw [hd'] at hvv
    exact hvv
  · show κ j (ι j (B.flip i q.1, q.2), q.2) = _
    rw [h.flip i j hij q hq]
    exact h'.flip i j hij _ (hmem hq)
  · rcases lt_or_ge (|B'.radial i (ι j q)|) (w' q.2) with hlt' | hge'
    · have h2 := h'.radial_eq i j hij (hmem hq) hlt'
      rw [h2]
      rcases lt_or_ge (|B.radial i q.1|) (w q.2) with hlt | hge₁
      · rwa [h.radial_eq i j hij hq hlt]
      · exact (min_le_left _ _).trans (h.outside i j hij q hq hge₁)
    · exact (min_le_right _ _).trans (h'.outside i j hij _ (hmem hq) hge')
  · have h₁ := hlt.trans_le (min_le_left (w q.2) (w' q.2))
    have h₂ := h.slide i j hij q hq h₁ a (ha.trans_le (min_le_left _ _))
    show κ j (ι j (B.slide i a q.1, q.2), q.2) = _
    rw [h₂]
    refine h'.slide i j hij _ (hmem hq) ?_ a (ha.trans_le (min_le_right _ _))
    rw [h.radial_eq i j hij hq h₁]
    exact hlt.trans_le (min_le_right _ _)
  · have h₁ := hlt.trans_le (min_le_left (w q.2) (w' q.2))
    show κ i.succ (ι i.succ (B.proj i.succ q.1, q.2), q.2) = _
    rw [h.proj i j hij q hq h₁]
    refine h'.proj i j hij _ (hmem hq) ?_
    rw [h.radial_eq i j hij hq h₁]
    exact hlt.trans_le (min_le_right _ _)

end StrataCoords

end CobordismSingularities.StrataSmoothing
