/-
Bad patterns are invariant under translations.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Bicollar
import Canon.Bridge.Proofs.EquivariantSphere.Chords
import Canon.Lemmas.Manifold3.EquivariantSphere.EquivariantFill

/-!
# Translated traces and fills

A translation is a homeomorphism of the polyhedron which takes cells, rims and rays to cells,
rims and rays.  So it carries traces to traces, fills to fills and bad patterns to bad patterns.

## Main results

* `EquivariantSphere.isBadPattern_carry`
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} {T : Set (Finset V)} {τ : Set (V → ℝ)} {f : Equiv.Perm V}

variable (hf : ∀ s, f.finsetCongr s ∈ T ↔ s ∈ T)
include hf

/-- A translation keeps the faces. -/
theorem exists_face_finsetCongr_iff {F : Finset V} :
    (∃ s ∈ T, f.finsetCongr F ⊆ s) ↔ ∃ s ∈ T, F ⊆ s := by
  rw [f.finsetCongr.surjective.exists]
  simp only [hf]
  simp only [Equiv.finsetCongr_apply, Finset.map_subset_map]

/-- A translation carries the skeleta to themselves. -/
theorem translate_image_skeleton (k : ℕ) : translate f '' skeleton T k = skeleton T k := by
  ext w
  obtain ⟨p, rfl⟩ := (translate f).surjective w
  rw [(translate f).injective.mem_set_image]
  simp only [skeleton, mem_ofPred_eq]
  rw [(f.finsetCongr.surjective.exists (p := fun F => F.card ≤ k ∧ (∃ s ∈ T, F ⊆ s) ∧
    translate f p ∈ cell F))]
  simp only [exists_face_finsetCongr_iff hf, translate_mem_cell_iff]
  simp [Equiv.finsetCongr_apply]

/-- A translation carries the polyhedron to itself. -/
theorem translate_image_polyhedron : translate f '' polyhedron T = polyhedron T := by
  ext w
  obtain ⟨p, rfl⟩ := (translate f).surjective w
  rw [(translate f).injective.mem_set_image]
  simp only [polyhedron, mem_iUnion₂, exists_prop]
  rw [f.finsetCongr.surjective.exists (p := fun s => s ∈ T ∧ translate f p ∈ cell s)]
  simp only [hf, translate_mem_cell_iff]

/-- A translation carries traces to traces. -/
theorem IsTrace.translate (hτ : IsTrace T τ) : IsTrace T (translate f '' τ) := by
  refine ⟨hτ.isCompact.image (EquivariantSphere.translate f).continuous, ?_, ?_, ?_, ?_, ?_⟩
  · exact (image_mono hτ.subset_skeleton).trans (translate_image_skeleton hf 3).le
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(translate_image_polyhedron hf).le (mem_image_of_mem _ (hτ.subset_interior hp).1),
      fun F' hF' h1 hm => ?_⟩
    obtain ⟨F, rfl⟩ := f.finsetCongr.surjective F'
    refine (hτ.subset_interior hp).2 F ?_ ?_ (translate_mem_cell_iff.1 hm)
    · simpa [Equiv.finsetCongr_apply] using hF'
    · rw [← h1, ← Set.ncard_image_of_injective {s ∈ T | F ⊆ s} f.finsetCongr.injective]
      congr 1
      ext s'
      obtain ⟨s, rfl⟩ := f.finsetCongr.surjective s'
      rw [f.finsetCongr.injective.mem_set_image]
      simp [Equiv.finsetCongr_apply, ← hf s]
  · rintro _ ⟨p, hp, rfl⟩ v
    obtain ⟨w, rfl⟩ := f.surjective v
    rw [translate_apply_apply]
    exact hτ.avoids_vertices p hp w
  · rw [← translate_image_skeleton hf 2, ← image_inter (EquivariantSphere.translate f).injective]
    exact hτ.finite_edge_points.image _
  · intro F' hF' hFT
    obtain ⟨F, rfl⟩ := f.finsetCongr.surjective F'
    obtain ⟨S, hfin, hpc, hdis, hS⟩ := hτ.exists_pieces F
      (by simpa [Equiv.finsetCongr_apply] using hF') ((exists_face_finsetCongr_iff hf).1 hFT)
    refine ⟨image (EquivariantSphere.translate f) '' S, hfin.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      rcases hpc A hA with ⟨γ, hc, hi, rfl, hsub, hr⟩ | ⟨g, hg, rfl, hsub⟩
      · exact Or.inl ⟨EquivariantSphere.translate f ∘ γ,
          (EquivariantSphere.translate f).continuous.comp_continuousOn hc,
          (EquivariantSphere.translate f).injective.comp_injOn hi, image_comp _ _ _,
          (image_mono hsub).trans translate_image_cell.le,
          fun t ht => translate_mem_rim_iff.trans (hr t ht)⟩
      · refine Or.inr ⟨EquivariantSphere.translate f ∘ g,
          (EquivariantSphere.translate f).isEmbedding.comp hg, range_comp _ _, ?_⟩
        rw [← translate_image_cell, ← translate_image_rim,
          ← image_sdiff (EquivariantSphere.translate f).injective]
        exact image_mono hsub
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
      exact (disjoint_image_iff (EquivariantSphere.translate f).injective).2
        (hdis hA hB fun e => hne (e ▸ rfl))
    · rw [← image_sUnion, hS, image_inter (EquivariantSphere.translate f).injective,
        translate_image_cell]

/-- A translation carries a bad sphere to a bad sphere. -/
theorem IsBadSphere.translate {S : Set (V → ℝ)} (hS : IsBadSphere T S) :
    IsBadSphere T (translate f '' S) := by
  have hsub : S ⊆ polyhedron T := by
    obtain ⟨c, -, rfl, -⟩ := hS
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  let H : polyhedron T ≃ₜ polyhedron T :=
    ((EquivariantSphere.translate f).image (polyhedron T)).trans
      (Homeomorph.setCongr (translate_image_polyhedron hf))
  have hH : Subtype.val ∘ H = EquivariantSphere.translate f ∘ Subtype.val := rfl
  have := isBadSphere_image H hS
  rwa [← image_comp, hH, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hsub] at this

/-- A translation carries a bad fill to a bad fill. -/
theorem HasBadFill.translate (hb : HasBadFill T τ) :
    HasBadFill T (translate f '' τ) := by
  obtain ⟨q, r, hd, hbad⟩ := hb
  let q' : Finset V → V → ℝ := fun s' => EquivariantSphere.translate f (q (f.finsetCongr.symm s'))
  let r' : Finset V → Set (V → ℝ) → ℝ := fun s' c =>
    r (f.finsetCongr.symm s') (EquivariantSphere.translate f ⁻¹' c)
  have hcur : ∀ {s : Finset V} {x : V → ℝ}, x ∈ τ ∩ rim s →
      r' (f.finsetCongr s) (curveAt (EquivariantSphere.translate f '' τ) (f.finsetCongr s)
        (EquivariantSphere.translate f x)) = r s (curveAt τ s x) := fun {s x} hx => by
    simp only [r', ← translate_image_curveAt hx f, Equiv.symm_apply_apply,
      preimage_image_eq _ (EquivariantSphere.translate f).injective]
  have hreg : ∀ {s : Finset V} {x : V → ℝ}, s ∈ T → x ∈ τ ∩ rim s →
      region (f.finsetCongr s) (curveAt (EquivariantSphere.translate f '' τ) (f.finsetCongr s)
        (EquivariantSphere.translate f x)) (q' (f.finsetCongr s)) =
        EquivariantSphere.translate f '' region s (curveAt τ s x) (q s) := fun {s x} hs hx => by
    simp only [q', Equiv.symm_apply_apply]
    rw [← translate_image_curveAt hx f, translate_image_region (hd.marker_mem s hs).1
      fun h => (hd.marker_mem s hs).2 (connectedComponentIn_subset _ _ h).1]
  have hpt : ∀ {s' : Finset V}, s' ∈ T → ∀ y ∈ EquivariantSphere.translate f '' τ ∩ rim s',
      ∃ s ∈ T, f.finsetCongr s = s' ∧ ∃ x ∈ τ ∩ rim s, EquivariantSphere.translate f x = y := by
    rintro s' hs' _ ⟨⟨x, hx, rfl⟩, hxr⟩
    obtain ⟨s, rfl⟩ := f.finsetCongr.surjective s'
    exact ⟨s, (hf s).1 hs', rfl, x, ⟨hx, translate_mem_rim_iff.1 hxr⟩, rfl⟩
  refine ⟨q', r', ⟨fun s' hs' => ?_, fun s' hs' y hy => ?_, fun s' hs' y hy z hz h => ?_⟩, ?_⟩
  · obtain ⟨s, rfl⟩ := f.finsetCongr.surjective s'
    have h := hd.marker_mem s ((hf s).1 hs')
    simp only [q', Equiv.symm_apply_apply]
    exact ⟨translate_mem_rim_iff.2 h.1,
      fun hm => h.2 ((EquivariantSphere.translate f).injective.mem_set_image.1 hm)⟩
  · obtain ⟨s, hs, rfl, x, hx, rfl⟩ := hpt hs' y hy
    rw [hcur hx]
    exact hd.depth_mem s hs x hx
  · obtain ⟨s, hs, rfl, x, hx, rfl⟩ := hpt hs' y hy
    obtain ⟨s₁, -, he, x₁, hx₁, rfl⟩ := hpt hs' z hz
    obtain rfl := f.finsetCongr.injective he
    rw [hreg hs hx, hreg hs hx₁] at h
    rw [hcur hx, hcur hx₁]
    exact hd.depth_lt s₁ hs x hx x₁ hx₁
      (((EquivariantSphere.translate f).injective.injOn.image_ssubset_image_iff (subset_univ _)
        (subset_univ _)).1 h)
  · convert hbad.translate hf using 1
    ext w
    obtain ⟨p, rfl⟩ := (EquivariantSphere.translate f).surjective w
    rw [(EquivariantSphere.translate f).injective.mem_set_image, mem_fill, mem_fill]
    constructor
    · rintro ⟨s', hs', y, hy, t, z, hz, h⟩
      obtain ⟨s, hs, rfl, x, hx, rfl⟩ := hpt hs' y hy
      obtain ⟨u, rfl⟩ := (EquivariantSphere.translate f).surjective z
      rw [← translate_radial] at hz
      rw [hcur hx, hreg hs hx, ← translate_image_curveAt hx f,
        (EquivariantSphere.translate f).injective.mem_set_image,
        (EquivariantSphere.translate f).injective.mem_set_image] at h
      exact ⟨s, hs, x, hx, t, u, (EquivariantSphere.translate f).injective hz, h⟩
    · rintro ⟨s, hs, x, hx, t, u, rfl, h⟩
      refine ⟨f.finsetCongr s, (hf s).2 hs, EquivariantSphere.translate f x,
        ⟨mem_image_of_mem _ hx.1, translate_mem_rim_iff.2 hx.2⟩, t,
        EquivariantSphere.translate f u, translate_radial.symm, ?_⟩
      rw [hcur hx, hreg hs hx, ← translate_image_curveAt hx f,
        (EquivariantSphere.translate f).injective.mem_set_image,
        (EquivariantSphere.translate f).injective.mem_set_image]
      exact h

omit hf

variable [LinearOrder V] {K L : TetraComplex V} {P : K.Pattern}

/-- **Bad patterns are invariant under translations.** -/
theorem isBadPattern_carry {f : V ≃ V} (hfit : Fits P L f) (hf : IsTranslation T f)
    (hfull : IsFull T (carry hfit)) (hP : IsBadPattern T K P) :
    IsBadPattern T L (carry hfit) := by
  obtain ⟨-, hc, u, τ, hu, hτ, hR, hb⟩ := hP
  refine ⟨hfull, hfit.isConnected_carry hc, u ∘ (movePoint f).symm, translate f '' τ,
    hfit.isPlacing_carry hu, hτ.translate hf.mem_iff, ⟨?_, ?_, ?_⟩, hb.translate hf.mem_iff⟩
  · rw [← translate_image_skeleton hf.mem_iff 2, ← image_inter (translate f).injective,
      hR.edge_points, image_image]
    show _ = _ '' (↑(P.pts.map (movePoint f).toEmbedding) : Set (Finset V × ℤ))
    rw [Finset.coe_map, image_image]
    refine image_congr fun x hx => ?_
    -- every point lies on a triangle
    obtain ⟨s, hs, hxs, -⟩ := K.mem_edges.1 (P.mem_edges x hx)
    obtain ⟨F, hxF, hFs, hF⟩ := Finset.exists_subsuperset_card_eq hxs (n := 3)
      (by rw [P.card_fst hx]; omega) (by rw [K.card_of_mem s hs]; omega)
    exact (place_movePoint ⟨K.mem_triangles.2 ⟨s, hs, hFs, hF⟩, hx, hxF⟩ hfit u).symm
  · intro G y hy
    obtain ⟨F, x, hi, rfl, rfl⟩ := hfit.exists_incidence hy.2.1 hy.1 hy.2.2
    rw [hfit.partner_carry, place_movePoint hi hfit, place_movePoint hi.partner hfit,
      ← translate_image_cell, ← image_inter (translate f).injective,
      ← (translate f).image_connectedComponentIn]
    · exact mem_image_of_mem _ (hR.partner_mem F x hi)
    · exact ⟨((hR.edge_points.ge (mem_image_of_mem _ hi.2.1)).1),
        cell_mono hi.2.2 (place_mem_cell hu hi.2.1)⟩
  · intro G hG w hw
    obtain ⟨F, rfl⟩ := f.finsetCongr.surjective G
    rw [← translate_image_cell, ← image_inter (translate f).injective] at hw ⊢
    obtain ⟨p, hp, rfl⟩ := hw
    rw [← (translate f).image_connectedComponentIn hp, ← translate_image_rim,
      ← image_inter (translate f).injective]
    exact (hR.meets_rim F (by simpa [Equiv.finsetCongr_apply] using hG) p hp).image _

end EquivariantSphere

end
