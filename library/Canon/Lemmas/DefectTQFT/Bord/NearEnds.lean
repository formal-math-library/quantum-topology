/-
Homeomorphisms of bordisms near their ends.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoOfTopIso
import Canon.Lemmas.DefectTQFT.Bord.TopIsoGluing
import Canon.Lemmas.DefectTQFT.SmoothBord.BordismCharts
import Canon.Lemmas.DefectTQFT.SmoothBord.TwoTriangulations

/-!
# Homeomorphisms of bordisms near the ends

A homeomorphism of bordisms that keeps labels and orientations, is the identity of the ends and is
piecewise linear is an isomorphism relative to the ends.  One that keeps labels and orientations
does so after every isotopy that keeps the labels and rests near the ends.

## Main results

* `DefectTQFT.DefectBordism.isoRelEnds_of_isPLAt`: piecewise linear homeomorphisms.
* `DefectTQFT.DefectBordism.isTopIso_trans_slice`: isotopies that rest near the ends.
* `DefectTQFT.DefectBordism.IsIdNearEnds.isPLAt`, `DefectTQFT.DefectBordism.IsIdNearEnds.apply_in`,
  `DefectTQFT.DefectBordism.IsIdNearEnds.apply_out`: homeomorphisms that are linear near the ends.
-/

open Set Topology Filter DecompositionSpace
open scoped unitInterval

universe u

namespace DefectTQFT.DefectBordism

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D} {W W' : DefectBordism M N}
  {g : W.complex.Space ≃ₜ W'.complex.Space}

/-- The points of the ends are those of the two embedded objects. -/
theorem mem_ends_iff {x : W.complex.Space} : x ∈ W.ends ↔
    (∃ y : M.complex.Space, x.1 = markPoint W.inMap M.complex.vertexFinset y.1) ∨
      ∃ y : N.complex.Space, x.1 = markPoint W.outMap N.complex.vertexFinset y.1 := by
  constructor
  · rintro (⟨s, hs, hx⟩ | ⟨s, hs, hx⟩)
    · exact .inl (exists_eq_markPoint hs (W.injOn_in.mono (coe_subset_vertices hs)) hx)
    · exact .inr (exists_eq_markPoint hs (W.injOn_out.mono (coe_subset_vertices hs)) hx)
  · rintro (⟨y, hx⟩ | ⟨y, hx⟩)
    · exact .inl ⟨_, y.2.2.2.1, support_eq_image W.injOn_in hx⟩
    · exact .inr ⟨_, y.2.2.2.1, support_eq_image W.injOn_out hx⟩

/-- The vertices of a point of the ends are end vertices. -/
theorem mem_endVertices_of_mem_ends {x : W.complex.Space} (hx : x ∈ W.ends) {v : ℕ}
    (hv : x.1 v ≠ 0) : v ∈ W.endVertices := by
  rw [ne_zero_iff_mem_support] at hv
  rcases hx with ⟨s, hs, h⟩ | ⟨s, hs, h⟩ <;> rw [h] at hv <;>
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  · exact .inl (mem_image_of_mem _ (mem_vertices_of_mem hs ha))
  · exact .inr (mem_image_of_mem _ (mem_vertices_of_mem hs ha))

/-- A point of the ends has an end vertex. -/
theorem exists_mem_endVertices {x : W.complex.Space} (hx : x ∈ W.ends) :
    ∃ v ∈ W.endVertices, x.1 v ≠ 0 := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
  have h0 := (ne_zero_iff_mem_support x v).2 hv
  exact ⟨v, mem_endVertices_of_mem_ends hx h0, h0⟩

/-- The ends are closed. -/
theorem isClosed_ends (W : DefectBordism M N) : IsClosed W.ends := by
  classical
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  filter_upwards [eventually_support_subset x] with y hy hyE
  have key : ∀ {K : StratifiedComplex D.Label 1} {f : ℕ → ℕ}, ∀ s ∈ K.faces,
      W.complex.support y.1 = s.image f → ∃ t ∈ K.faces, W.complex.support x.1 = t.image f := by
    intro K f s hs h
    rw [h] at hy
    obtain ⟨t, hts, ht⟩ := Finset.subset_image_iff.1 hy
    refine ⟨t, K.isSome_of_subset hs (Finset.coe_subset.1 hts) ?_, ht.symm⟩
    exact Finset.image_nonempty.1 (ht ▸ nonempty_of_mem_faces x.2.2.2.1)
  rcases hyE with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
  · exact hx (.inl (key s hs h))
  · exact hx (.inr (key s hs h))

/-- **Piecewise linear homeomorphisms** that keep labels and orientations and are the identity of
the ends are isomorphisms relative to the ends. -/
theorem isoRelEnds_of_isPLAt (hg : IsTopIso g) (hPL : ∀ x, IsPLAt g x)
    (hin : ∀ (x : W.complex.Space) (y : M.complex.Space),
      x.1 = markPoint W.inMap M.complex.vertexFinset y.1 →
        (g x).1 = markPoint W'.inMap M.complex.vertexFinset y.1)
    (hout : ∀ (x : W.complex.Space) (y : N.complex.Space),
      x.1 = markPoint W.outMap N.complex.vertexFinset y.1 →
        (g x).1 = markPoint W'.outMap N.complex.vertexFinset y.1) :
    W.toPrebordism.IsoRelEnds W'.toPrebordism := by
  classical
  obtain ⟨e, he⟩ := hg.exists_iso hPL
  have key : ∀ {K : DefectObj D} {f f' : ℕ → ℕ}, InjOn f K.complex.vertices →
      (∀ s ∈ K.complex.faces, s.image f ∈ W.complex.faces) →
      (∀ (x : W.complex.Space) (y : K.complex.Space),
        x.1 = markPoint f K.complex.vertexFinset y.1 →
          (g x).1 = markPoint f' K.complex.vertexFinset y.1) → e.Fixes K.complex.faces f f' := by
    intro K f f' hf hfaces h s hs w h0 h1
    have hy : ∀ v ∉ s, (if v ∈ s then w v else 0) = 0 := fun v hv => if_neg hv
    let y : K.complex.Space := ⟨fun v => if v ∈ s then w v else 0, mem_points_of_mem_faces hs
      (fun v => by split_ifs <;> [exact h0 v; exact le_rfl]) hy
      ((Finset.sum_congr rfl fun v hv => if_pos hv).trans h1)⟩
    have hym : ∀ f : ℕ → ℕ, markPoint f K.complex.vertexFinset y.1 = markPoint f s w := fun f =>
      (markPoint_eq_of_subset (subset_vertexFinset hs) fun v _ hv => hy v hv).trans
        (funext fun p => Finset.sum_congr rfl fun v hv => if_pos (Finset.mem_filter.1 hv).1)
    obtain ⟨x, hx⟩ := exists_space_eq_markPoint hf hfaces y
    exact ⟨x, hx.trans (hym f), by rw [he, h x y hx, hym]⟩
  exact ⟨e, key W.injOn_in (fun _ hs => Prebordism.image_in_mem_faces W.hasEnds hs) hin,
    key W.injOn_out (fun _ hs => Prebordism.image_out_mem_faces W.hasEnds hs) hout⟩

/-- A homeomorphism that keeps labels and orientations does so after an isotopy that keeps the
labels and rests near the ends. -/
theorem isTopIso_trans_slice (hg : IsTopIso g) {V : Set W'.complex.Space} (hV : IsOpen V)
    (hE : W'.ends ⊆ V) (Φ : SupportedIsotopy W'.complex.Space Vᶜ)
    (hΦ : ∀ t y, W'.complex.labelAt (Φ.slice t y) = W'.complex.labelAt y) (t : I) :
    IsTopIso (g.trans (Φ.slice t)) :=
  hg.trans_slice (fun k y hy => W'.exists_isOriented fun h => by
    rw [hV.isClosed_compl.closure_eq] at hy
    exact hy (hE h)) Φ hΦ t

namespace IsIdNearEnds

/-- Near the ends the homeomorphism is linear. -/
theorem isPLAt (h : IsIdNearEnds W W' g) {x : W.complex.Space}
    (hx : ∃ v ∈ W.endVertices, x.1 v ≠ 0) : IsPLAt g x := by
  obtain ⟨κ, -, -, hκ⟩ := h
  obtain ⟨v, hv, hxv⟩ := hx
  let a : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ :=
    { toFun := markPoint κ W.complex.vertexFinset
      map_add' := fun p q => funext fun u => Finset.sum_add_distrib
      map_smul' := fun r p => funext fun u => (Finset.mul_sum _ _ _).symm }
  refine PL.isAffineSelectionAt_of_eventually_eq_affine a.toAffineMap ?_
  filter_upwards [((continuous_apply v).comp continuous_subtype_val).continuousAt.eventually_ne hxv]
    with y hy
  exact (hκ y ⟨v, hv, hy⟩).trans (markPoint_eq_of_subset (Finset.filter_subset _ _) fun u _ hu =>
    eq_zero_of_support_subset y subset_rfl hu).symm

private theorem apply_end {K : DefectObj D} {f f' κ : ℕ → ℕ}
    (hκ : ∀ x : W.complex.Space, (∃ v ∈ W.endVertices, x.1 v ≠ 0) →
      (g x).1 = markPoint κ (W.complex.support x.1) x.1)
    (hf : ∀ v ∈ K.complex.vertices, κ (f v) = f' v)
    (hE : ∀ v ∈ K.complex.vertices, f v ∈ W.endVertices) (hi : InjOn f K.complex.vertices)
    {x : W.complex.Space} {y : K.complex.Space}
    (hx : x.1 = markPoint f K.complex.vertexFinset y.1) :
    (g x).1 = markPoint f' K.complex.vertexFinset y.1 := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces y.2.2.2.1
  have hvK := mem_vertices_of_mem y.2.2.2.1 hv
  have hxs := support_eq_image hi hx
  rw [hκ x ⟨f v, hE v hvK, (ne_zero_iff_mem_support x _).2 (hxs ▸ Finset.mem_image_of_mem f hv)⟩,
    hx, markPoint_markPoint fun u hu hyu => ?_]
  · exact funext fun p => Finset.sum_congr (Finset.filter_congr fun u hu => by
      rw [Function.comp_apply, hf u (mem_vertexFinset.1 hu)]) fun _ _ => rfl
  · rw [← hx, hxs]
    exact Finset.mem_image_of_mem f ((ne_zero_iff_mem_support y u).1 hyu)

/-- It is the identity of the incoming end. -/
theorem apply_in (h : IsIdNearEnds W W' g) (x : W.complex.Space) (y : M.complex.Space)
    (hx : x.1 = markPoint W.inMap M.complex.vertexFinset y.1) :
    (g x).1 = markPoint W'.inMap M.complex.vertexFinset y.1 := by
  obtain ⟨κ, h1, -, hκ⟩ := h
  exact apply_end hκ h1 (fun v hv => .inl (mem_image_of_mem _ hv)) W.injOn_in hx

/-- It is the identity of the outgoing end. -/
theorem apply_out (h : IsIdNearEnds W W' g) (x : W.complex.Space) (y : N.complex.Space)
    (hx : x.1 = markPoint W.outMap N.complex.vertexFinset y.1) :
    (g x).1 = markPoint W'.outMap N.complex.vertexFinset y.1 := by
  obtain ⟨κ, -, h1, hκ⟩ := h
  exact apply_end hκ h1 (fun v hv => .inr (mem_image_of_mem _ hv)) W.injOn_out hx

/-- It takes the ends to the ends. -/
theorem image_ends (h : IsIdNearEnds W W' g) : g '' W.ends = W'.ends := by
  refine (image_subset_iff.2 fun x hx => ?_).antisymm fun x hx => ?_
  · rcases mem_ends_iff.1 hx with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact mem_ends_iff.2 (.inl ⟨y, h.apply_in x y hy⟩)
    · exact mem_ends_iff.2 (.inr ⟨y, h.apply_out x y hy⟩)
  · rcases mem_ends_iff.1 hx with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨z, hz⟩ := exists_space_eq_markPoint W.injOn_in
        (fun _ hs => Prebordism.image_in_mem_faces W.hasEnds hs) y
      exact ⟨z, mem_ends_iff.2 (.inl ⟨y, hz⟩), Subtype.ext ((h.apply_in z y hz).trans hy.symm)⟩
    · obtain ⟨z, hz⟩ := exists_space_eq_markPoint W.injOn_out
        (fun _ hs => Prebordism.image_out_mem_faces W.hasEnds hs) y
      exact ⟨z, mem_ends_iff.2 (.inr ⟨y, hz⟩), Subtype.ext ((h.apply_out z y hz).trans hy.symm)⟩

end IsIdNearEnds

end DefectTQFT.DefectBordism
