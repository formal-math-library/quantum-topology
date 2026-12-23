/-
Diffeomorphic balanced diagrams have linked partners, from the diffeomorphisms of based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.Moves
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedPartners
import Canon.Lemmas.Surface.CapOff.Transported
import Canon.Lemmas.Sutured.Diffeomorphism.DiagramMap

/-!
# Diffeomorphic balanced diagrams on capped surfaces

A diffeomorphism of the surfaces of two balanced diagrams that carries the circles onto the
circles carries a capping around any compact set to a capping of the second diagram, and extends
to a diffeomorphism of the capped diagrams that respects the basepoint.  So if diffeomorphisms of
based diagrams keep the hat groups and systems pass between a diagram and its capping,
diffeomorphic diagrams have linked partners in both directions.

## Main results

* `FarFloer.Based.exists_capped_transported`: cappings carried over.
* `FarFloer.Based.exists_capped_diffeomorphic`: the diffeomorphism of the capped diagrams.
* `FarFloer.Based.hasLinkedPartners_of_areDiffeomorphic`: the linked partners.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Based

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **A diffeomorphism carries a capping over.**  A capping of the first diagram around a set
that holds what the diffeomorphism takes to `K₁` gives one of the second around `K₁`, with a
diffeomorphism of the capped diagrams. -/
theorem exists_capped_transported {D D' : BalancedDiagram γ} [Nonempty D.Surface]
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {σ τ : Fin D.size ≃ Fin D'.size}
    (h : BalancedDiagram.IsSurfaceIso D D' e σ τ) {K : Set D.Surface} (hK : IsCompact K)
    (C₀ : D.Capping K) {K₁ : Set D'.Surface} (hsub₁ : e.symm '' K₁ ⊆ K) (hs : 0 < D.size)
    (hs' : 0 < D'.size) :
    ∃ (C' : D'.Capping K₁) (g : C₀.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.Closed),
      (cappedDiagram C₀ hs).IsPointedDiffeomorphism (cappedDiagram C' hs') g := by
  obtain ⟨Y', _, _, _, _, _, f, ι', hdet, hι', hmap, hbase⟩ :=
    Surface.CapOff.exists_transported C₀.isCapOff
      (hK.union ((D.isCompact_iUnion_range D.isCurveFamily_lower).union
        (D.isCompact_iUnion_range D.isCurveFamily_upper))) e h.det_pos
  have hsub : K₁ ∪ ((⋃ i, range (D'.lower i)) ∪ ⋃ j, range (D'.upper j)) ⊆
      e '' (K ∪ ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))) := by
    rintro x (hx | hx | hx)
    · exact ⟨e.symm x, Or.inl (hsub₁ (mem_image_of_mem _ hx)), e.apply_symm_apply x⟩
    · exact image_mono (subset_union_left.trans subset_union_right)
        (h.image_circleSet_lower.superset hx)
    · exact image_mono (subset_union_right.trans subset_union_right)
        (h.image_circleSet_upper.superset hx)
  let C' : D'.Capping K₁ :=
    ⟨Y', ι', ⟨hsub.trans hι'.subset_source, hι'.isCompact_closure, hι'.mdifferentiableOn,
      hι'.mdifferentiableOn_symm, hι'.isConnected_compl, hι'.interior_compl_nonempty⟩,
      f C₀.base, hbase _ C₀.base_notMem⟩
  refine ⟨C', f, fun p _ => hdet p, ?_, ?_, ?_⟩
  · have hl : ∀ i, range (f ∘ C₀.lower i) = range (C'.lower (σ i)) := fun i => by
      have hpt : ∀ x ∈ range (D.lower i), f (C₀.map x) = ι' (e x) := fun x hx =>
        ((hmap x (hι'.subset_source (mem_image_of_mem e
          (Or.inr (Or.inl (mem_iUnion.2 ⟨i, hx⟩)))))).2).symm
      show range (f ∘ C₀.map ∘ D.lower i) = range (ι' ∘ D'.lower (σ i))
      rw [range_comp ι', ← h.image_lower i, image_image, ← image_congr hpt, ← range_comp]
      rfl
    show range (fun i => range (f ∘ C₀.lower i)) = range (range ∘ C'.lower)
    rw [funext hl]
    exact σ.surjective.range_comp fun j => range (C'.lower j)
  · have hu : ∀ i, range (f ∘ C₀.upper i) = range (C'.upper (τ i)) := fun i => by
      have hpt : ∀ x ∈ range (D.upper i), f (C₀.map x) = ι' (e x) := fun x hx =>
        ((hmap x (hι'.subset_source (mem_image_of_mem e
          (Or.inr (Or.inr (mem_iUnion.2 ⟨i, hx⟩)))))).2).symm
      show range (f ∘ C₀.map ∘ D.upper i) = range (ι' ∘ D'.upper (τ i))
      rw [range_comp ι', ← h.image_upper i, image_image, ← image_congr hpt, ← range_comp]
      rfl
    show range (fun i => range (f ∘ C₀.upper i)) = range (range ∘ C'.upper)
    rw [funext hu]
    exact τ.surjective.range_comp fun j => range (C'.upper j)
  · show f '' range ![C₀.base] = range ![f C₀.base]
    simp

/-- **A diffeomorphism of balanced diagrams on capped surfaces.**  The two diagrams have cappings
around any compact sets with a diffeomorphism of the capped diagrams. -/
theorem exists_capped_diffeomorphic {D D' : BalancedDiagram γ} [Nonempty D.Surface]
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {σ τ : Fin D.size ≃ Fin D'.size}
    (h : BalancedDiagram.IsSurfaceIso D D' e σ τ) {K : Set D.Surface} (hK : IsCompact K)
    {K₁ : Set D'.Surface} (hK₁ : IsCompact K₁) (hs : 0 < D.size) (hs' : 0 < D'.size) :
    ∃ (C : D.Capping K) (C' : D'.Capping K₁) (g : C.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.Closed),
      (cappedDiagram C hs).IsPointedDiffeomorphism (cappedDiagram C' hs') g := by
  have hK₂ : IsCompact (K ∪ e.symm '' K₁) := hK.union (hK₁.image e.symm.continuous)
  obtain ⟨C₀⟩ := D.exists_capping hK₂
  obtain ⟨C', g, hg⟩ := exists_capped_transported h hK₂ C₀ subset_union_right hs hs'
  exact ⟨cappingOfSubset C₀ subset_union_left, C', g, hg⟩

/-- **Diffeomorphic diagrams have linked partners** in both directions, from the diffeomorphisms
of based diagrams and the transfer of systems to cappings. -/
theorem hasLinkedPartners_of_areDiffeomorphic (htrans : HasSystemTransfer γ)
    (hdiff : ∀ (P Q : BasedDiagram) (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface),
      P.IsAdmissible → Q.IsAdmissible → P.IsPointedDiffeomorphism Q e → HasSameHatGroups P Q)
    {D D' : BalancedDiagram γ} (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.AreDiffeomorphic D') :
    Sutured.HasLinkedPartners D D' ∧ Sutured.HasLinkedPartners D' D := by
  obtain ⟨φ, e, σ, τ, -, hiso⟩ := h.exists_surfaceIso
  have key : ∀ [Nonempty D.Surface] [Nonempty D'.Surface] {K : Set D.Surface} (_ : IsCompact K)
      {K₁ : Set D'.Surface} (_ : IsCompact K₁) (hs : 0 < D.size) (hs' : 0 < D'.size),
      ∃ (C : D.Capping K) (C' : D'.Capping K₁),
        HasSameHatGroups (cappedDiagram C hs) (cappedDiagram C' hs') := by
    intro _ _ K hK K₁ hK₁ hs hs'
    obtain ⟨C, C', g, hg⟩ := exists_capped_diffeomorphic hiso hK hK₁ hs hs'
    exact ⟨C, C', hdiff _ _ g (isAdmissible_cappedDiagram C hs hD)
      (isAdmissible_cappedDiagram C' hs' hD') hg⟩
  refine ⟨hasLinkedPartners_of_capped htrans hD hD' hiso.size_eq (fun hne => hne.map e.symm) ?_,
    hasLinkedPartners_of_capped htrans hD' hD hiso.size_eq.symm (fun hne => hne.map e) ?_⟩
  · intro _ _ K hK K₁ hK₁ hs hs'
    obtain ⟨C, C', hsame⟩ := key hK hK₁ hs hs'
    exact ⟨C, C', hsame.1⟩
  · intro _ _ K₁ hK₁ K hK hs' hs
    obtain ⟨C, C', hsame⟩ := key hK hK₁ hs hs'
    exact ⟨C', C, hsame.2⟩

end FarFloer.Based

end
