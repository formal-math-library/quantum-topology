import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CellModelSurface
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PieceSphere
import Canon.Lemmas.FloerAnalysis.Stab.SewingType
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.PlanarPieces

/-!
# A circle off the lower circles of a diagram separates

The Heegaard surface without the lower circles of a diagram is a sphere without finitely many
points, so by the Jordan curve theorem a circle in it separates it.

## Main results

* `FloerAnalysis.BDC.not_isPreconnected_diff_circle`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BDC

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {H₁ H₂ : Set Y}
  {a b : Fin g → Circle → Y}

/-- **A circle disjoint from the lower circles separates their complement.** -/
theorem not_isPreconnected_diff_circle (h : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcross : ∀ p ∈ range (uncurry a) ∩ range (uncurry b), ∃ c : OpenPartialHomeomorph
      (H₁ ∩ H₂ : Set Y) ℂ, Manifold3.IsCrossingChart (H₁ ∩ H₂) (range (uncurry a))
        (range (uncurry b)) p c)
    {δ : Circle → Y} (hδ : IsEmbedding δ) (hδS : range δ ⊆ H₁ ∩ H₂)
    (hd : Disjoint (range (uncurry a)) (range δ)) :
    ¬ IsPreconnected ((H₁ ∩ H₂) \ (range (uncurry a) ∪ range δ)) := by
  intro hconn
  obtain ⟨S, _, _, _, _, _, P, ι, hι, hr, hcur, hsm⟩ := exists_curvePair h hcross
  -- the surface and the piece off the lower circles
  have htype : Surface.IsOfType S g 0 0 := by
    obtain ⟨e⟩ := h.isHeegaardSplitting.nonempty_homeomorph_inter
    exact (Manifold3.isOfType_frontier_handlebody g).of_homeomorph
      (e.symm.trans (hι.toHomeomorph.trans (Homeomorph.setCongr hr)).symm)
  set A : Set S := ⋃ i, range (P.curve false i)
  have hA : ι '' A = range (uncurry a) := by
    ext y
    simp only [A, image_iUnion, ← range_comp, hcur, cond_false, mem_iUnion, mem_range,
      Prod.exists]
    rfl
  have himg : ι '' Aᶜ = (H₁ ∩ H₂) \ range (uncurry a) := by
    rw [image_compl_eq_range_sdiff_image hι.injective, hr, hA]
  have hlow : IsConnected Aᶜ := by
    have hun : range (uncurry a) = ⋃ i, range (a i) := by
      ext y
      simp [uncurry]
    have := h.lower_connected
    rw [← hun, ← himg] at this
    exact ⟨this.nonempty.of_image, hι.isInducing.isPreconnected_image.1 this.isPreconnected⟩
  obtain ⟨x₀, hx₀⟩ := hlow.nonempty
  have hcomp : ∀ x ∈ Aᶜ, connectedComponentIn Aᶜ x = Aᶜ := fun x hx =>
    (connectedComponentIn_subset _ _).antisymm
      (hlow.isPreconnected.subset_connectedComponentIn hx Subset.rfl)
  have hfam : INV.IsPointedFamily (fun _ : Fin 1 => x₀) (P.curve false) :=
    { isSmoothEmbedding := hsm false
      disjoint := fun i j hij => (P.isCurveFamily false).disjoint hij
      notMem := fun _ => hx₀
      component := fun p hp => ⟨0, (hcomp p hp).symm ▸ hx₀, fun n _ => Subsingleton.elim _ _⟩ }
  obtain ⟨f, hf, -⟩ := INV.exists_pieceEmbedding htype (by omega : g + 1 = g + 1) hfam 0
  -- the circle in the piece
  choose δ' hδ' using fun u => (hr ▸ hδS (mem_range_self u) : δ u ∈ range ι)
  have he : ι ∘ δ' = δ := funext hδ'
  have hδ'e : IsEmbedding δ' := by
    refine IsEmbedding.of_comp ?_ hι.continuous (he ▸ hδ)
    rw [hι.continuous_iff, he]
    exact hδ.continuous
  have hsub : range δ' ⊆ Aᶜ := by
    rintro _ ⟨u, rfl⟩ hu
    exact disjoint_left.1 hd (hA ▸ mem_image_of_mem ι hu) ⟨u, (hδ' u).symm⟩
  have hopen : IsOpen Aᶜ :=
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hsm false i).isEmbedding.continuous).isClosed).isOpen_compl
  have hpiece : connectedComponentIn (⋃ i, range (P.curve false i))ᶜ x₀ = Aᶜ := hcomp x₀ hx₀
  refine Surface.not_isEmbedding_sphere_of_isPreconnected_diff Stab.isPlanarAt_of_chartedSpace
    (hpiece.symm ▸ hopen) (C := range δ') ⟨δ', hδ'e, rfl⟩ (hpiece.symm ▸ hsub) ?_ f hf
  rw [hpiece]
  refine hι.isInducing.isPreconnected_image.1 ?_
  rwa [image_sdiff hι.injective, himg, ← range_comp, he, Set.sdiff_sdiff]

end FloerAnalysis.BDC

end
