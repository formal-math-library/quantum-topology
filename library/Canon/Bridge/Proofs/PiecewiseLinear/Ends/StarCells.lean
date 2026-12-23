import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Complex
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarSplit
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.DiscSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.CutCells
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion

/-!
# The level in the closed star of an interior vertex

The level in the closed star of an interior vertex is the realised frontier of the positive
vertices among the tetrahedra there; where it avoids the vertex's side it is the realised rim. So
when the two parts of the link are discs, the two pieces of level are discs with a common rim, and
the wedge between them is a ball.

* `Canon.Ends.starLevel_eq`: the piece of level as realised triangles.
* `Canon.Ends.isPLCell_starLevel`: a disc.
* `Canon.Ends.isPLCell_wedge`: the wedge is a ball.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K : SimplicialComplex ℝ E} {P : E → ℝ} {u : E}

/-- The rim of the piece of level in the closed star. -/
def starRim (K : SimplicialComplex ℝ E) (P : E → ℝ) (u : E) : Set E :=
  levelSet K P ∩ closedStar K u ∩ {y | bary K u y = 0}

/-- Changing the sign at a vertex flips its side. -/
theorem isFlip_posVertices {hK : K.faces.Finite} (hu : ({u} : Finset E) ∈ K.faces)
    (h0 : P u ≠ 0) : IsFlip (posVertices K P hK) (posVertices K (changedSign P u) hK) u := by
  intro w
  rcases eq_or_ne w u with rfl | hw
  · simp only [mem_posVertices, changedSign, Function.update_self, ne_eq, not_true_eq_false,
      iff_false, neg_pos]
    constructor
    · exact fun h h' ↦ lt_asymm h.2 h'.2
    · exact fun h ↦ ⟨⟨{w}, hu, Finset.mem_singleton_self w⟩,
        lt_of_le_of_ne (not_lt.1 fun h' ↦ h ⟨⟨{w}, hu, Finset.mem_singleton_self w⟩, h'⟩) h0⟩
  · simp [mem_posVertices, changedSign, hw]

variable (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
include hP

/-- The signs on the vertices of the tetrahedra at the vertex. -/
theorem signs_starTets :
    (∀ a ∈ posVertices K P hK, 0 < P a) ∧
      (∀ q ∈ starTets hK u, ∀ b ∈ q, b ∉ posVertices K P hK → P b < 0) ∧
        ∀ q ∈ starTets hK u, q ∈ K.faces :=
  ⟨fun _ ha ↦ (mem_posVertices.1 ha).2, fun q hq b hb hn ↦
    lt_of_le_of_ne (not_lt.1 fun h ↦ hn (mem_posVertices.2 ⟨⟨q, (mem_starTets.1 hq).1.1, hb⟩, h⟩))
      (hP q (mem_starTets.1 hq).1.1 b hb), fun _ hq ↦ (mem_starTets.1 hq).1.1⟩

/-- The piece of level is made of the realised triangles of the frontier. -/
theorem starLevel_eq (hpure : ∀ s ∈ K.faces, u ∈ s → ∃ q ∈ starTets hK u, s ⊆ q) :
    starLevel K P u = ⋃ Y ∈ frontier (starTets hK u) (posVertices K P hK),
      convexHull ℝ (cutPoint P '' Y) := by
  obtain ⟨hA, hB, hQ⟩ := signs_starTets hK hP (u := u)
  refine subset_antisymm ?_ (iUnion₂_subset fun Y hY z hz ↦ ?_)
  · rintro z ⟨⟨hzK, hz0⟩, hst⟩
    -- the closed star as a complex
    let L : SimplicialComplex ℝ E :=
      { faces := {s ∈ K.faces | ∃ q ∈ starTets hK u, s ⊆ q}
        isRelLowerSet_faces := fun s hs ↦ ⟨K.nonempty_of_mem_faces hs.1, fun t hts ht ↦
          ⟨K.down_closed hs.1 hts ht, hs.2.imp fun q h ↦ ⟨h.1, hts.trans h.2⟩⟩⟩
        indep := fun hs ↦ K.indep hs.1
        inter_subset_convexHull := fun hs ht ↦ K.inter_subset_convexHull hs.1 ht.1 }
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hst
    have hzL : z ∈ L.space := L.convexHull_subset_space ⟨hs.1, hpure s hs.1 hs.2⟩ hzs
    have h0 : vertexMap L P z = 0 := by
      rw [Canon.vertexMap_eq_of_subset (K := K) (L := L) (fun _ ht ↦ And.left ht) hzL]
      exact hz0
    obtain ⟨Y, hY, hzY⟩ := exists_cell_of_eq_zero (fun q hq ↦ (mem_starTets.1 hq).1.2)
      (K := L) (fun t ht ↦ ht.2) hA hB hzL h0
    exact mem_biUnion hY hzY
  · obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    refine ⟨vertexMap_eq_zero_of_mem hA (hB q hq) (hQ q hq) hYq hz,
      mem_biUnion (show q ∈ {s ∈ K.faces | u ∈ s} from ⟨hQ q hq, (mem_starTets.1 hq).2⟩) ?_⟩
    refine convexHull_min ?_ (convex_convexHull ℝ _) hz
    rintro _ ⟨p, hp, rfl⟩
    have hp' := (mem_cells hYq).1 hp
    obtain ⟨h1, h2, h3⟩ := sub_pos_of_mem hA (hB q hq) hp'
    obtain ⟨⟨hpa, -⟩, hpb, -⟩ := Canon.mem_grid.1 hp'
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hpa) (subset_convexHull ℝ _ hpb)
      (div_nonneg (by linarith) h3.le) (div_nonneg h1.le h3.le) (by field_simp; ring)

/-- The rim is made of the realised boundary edges of the frontier. -/
theorem starRim_eq (hpure : ∀ s ∈ K.faces, u ∈ s → ∃ q ∈ starTets hK u, s ⊆ q)
    (hR : IsInteriorStar (starTets hK u) u) :
    starRim K P u = ⋃ X ∈ boundary (frontier (starTets hK u) (posVertices K P hK)),
      convexHull ℝ (cutPoint P '' X) := by
  classical
  obtain ⟨hA, hB, hQ⟩ := signs_starTets hK hP (u := u)
  refine subset_antisymm ?_ (iUnion₂_subset fun X hX z hz ↦ ?_)
  · rintro z ⟨hzD, hzu⟩
    obtain ⟨Y, hY, hzY⟩ := mem_iUnion₂.1 ((starLevel_eq hK hP hpure).le hzD)
    obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    obtain ⟨w, hw, hw1, hwz⟩ := exists_cutPoint_weights hA (hB q hq) (hQ q hq) hYq subset_rfl hzY
    set S := Y.filter fun p ↦ 0 < w p with hS
    have hzero : ∀ p ∈ Y, p ∉ S → w p = 0 := fun p hp hpS ↦
      le_antisymm (not_lt.1 fun h ↦ hpS (Finset.mem_filter.2 ⟨hp, h⟩)) (hw p hp)
    have hS1 : ∑ p ∈ S, w p = 1 := by
      rw [Finset.sum_subset (Finset.filter_subset _ _) hzero, hw1]
    have hSz : ∑ p ∈ S, w p • cutPoint P p = z := by
      rw [Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpS ↦ by
        rw [hzero p hp hpS, zero_smul], hwz]
    have hne : S.Nonempty := Finset.nonempty_of_sum_ne_zero (hS1 ▸ one_ne_zero)
    have hSgrid : S ⊆ grid (posVertices K P hK) q :=
      (Finset.filter_subset _ _).trans (mem_cells hYq).1
    have huS : u ∉ coords S := fun hu' ↦ by
      have h1 := bary_sum_cutPoint hA (hB q hq) (hQ q hq) hSgrid
        (fun p hp ↦ (Finset.mem_filter.1 hp).2.le) hS1 u
      have h2 := vertexWeight_pos hA (hB q hq) hSgrid (fun p hp ↦ (Finset.mem_filter.1 hp).2) u hu'
      rw [hSz, show bary K u z = 0 from hzu] at h1
      linarith
    -- the triangle of the link through the point
    have hm : IsMixed (posVertices K P hK) (q.erase u) := by
      obtain ⟨p, hp⟩ := hne
      obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := Canon.mem_grid.1 (hSgrid hp)
      refine ⟨⟨p.1, Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨fun he ↦ huS ?_, ha⟩, ha'⟩⟩,
        ⟨p.2, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨fun he ↦ huS ?_, hb⟩, hb'⟩⟩⟩
      · exact he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
      · exact he ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have hsub : S ⊆ grid (posVertices K P hK) (q.erase u) := fun p hp ↦ by
      obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := Canon.mem_grid.1 (hSgrid hp)
      exact Canon.mem_grid.2 ⟨⟨Finset.mem_erase.2
        ⟨fun he ↦ huS (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)), ha⟩, ha'⟩,
        Finset.mem_erase.2
          ⟨fun he ↦ huS (he ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)), hb⟩, hb'⟩
    refine mem_biUnion ((mem_boundary_frontier hR.card_eq).2
      ⟨q.erase u, (hR.degree_erase hq).1, hm, (hR.degree_erase hq).2, rfl⟩) ?_
    rw [← hSz]
    exact (convex_convexHull ℝ _).sum_mem (fun p hp ↦ (Finset.mem_filter.1 hp).2.le) hS1
      fun p hp ↦ subset_convexHull ℝ _ ⟨p, hsub hp, rfl⟩
  · obtain ⟨t, ht, hm, hd, rfl⟩ := (mem_boundary_frontier hR.card_eq).1 hX
    obtain ⟨q, hq⟩ := Finset.card_pos.1
      (show 0 < ((starTets hK u).filter (t ⊆ ·)).card by rw [← degree, hd]; simp)
    obtain ⟨hq, htq⟩ := Finset.mem_filter.1 hq
    obtain ⟨Y, ⟨hY, hsub⟩, -⟩ := existsUnique_cell_superset (hR.card_eq q hq) ht htq hm
    have hzY : z ∈ convexHull ℝ (cutPoint P '' Y) :=
      convexHull_mono (image_mono (Finset.coe_subset.2 hsub)) hz
    refine ⟨(starLevel_eq hK hP hpure).ge (mem_biUnion (mem_frontier.2 ⟨q, hq, hY⟩) hzY), ?_⟩
    have htf : t ∈ K.faces := K.down_closed (hQ q hq) htq (Finset.card_pos.1 (by omega))
    have hzt : z ∈ convexHull ℝ (t : Set E) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _) hz
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨h1, h2, h3⟩ := sub_pos_of_mem hA
        (fun b hb ↦ hB q hq b (htq hb)) (Finset.mem_coe.1 hp)
      obtain ⟨⟨hpa, -⟩, hpb, -⟩ := Canon.mem_grid.1 (Finset.mem_coe.1 hp)
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hpa) (subset_convexHull ℝ _ hpb)
        (div_nonneg (by linarith) h3.le) (div_nonneg h1.le h3.le) (by field_simp; ring)
    exact (bary_spec htf hzt).2.1 u (hR.notMem_of_degree_eq_one ht hd)

/-- A disc frontier gives a disc of level with the rim. -/
theorem isPLCell_starLevel (hpure : ∀ s ∈ K.faces, u ∈ s → ∃ q ∈ starTets hK u, s ⊆ q)
    (hR : IsInteriorStar (starTets hK u) u)
    (hdisc : IsDisc (frontier (starTets hK u) (posVertices K P hK))) :
    IsPLCell 1 (starLevel K P u) (starRim K P u) := by
  obtain ⟨hA, hB, hQ⟩ := signs_starTets hK hP (u := u)
  obtain ⟨j, hj, hjr⟩ := hdisc.exists_bijOn_plBall (g := cutPoint P)
    (fun Y hY ↦ by
      obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
      exact affineIndependent_cutPoint hA (hB q hq) (hQ q hq) hYq)
    fun Y hY Y' hY' ↦ cutPoint_inter hA hB hQ hY hY'
  exact ⟨j, by rwa [starLevel_eq hK hP hpure], by rwa [starRim_eq hK hP hpure hR]⟩

omit hP in
/-- The rims on the two sides are equal. -/
theorem starRim_changedSign : starRim K (changedSign P u) u = starRim K P u := by
  ext y
  simp only [starRim, levelSet, mem_inter_iff, mem_ofPred_eq]
  constructor <;> rintro ⟨⟨⟨hy, h⟩, hst⟩, hb⟩ <;> refine ⟨⟨⟨hy, ?_⟩, hst⟩, hb⟩
  · rw [vertexMap_changedSign P hy, hb] at h; linarith
  · rw [vertexMap_changedSign P hy, hb, h]; ring

/-- When both pieces of level are discs the wedge is a ball bounded by them. -/
theorem isPLCell_wedge [FiniteDimensional ℝ E] (hu : P u < 0) (huK : ({u} : Finset E) ∈ K.faces)
    (hpure : ∀ s ∈ K.faces, u ∈ s → ∃ q ∈ starTets hK u, s ⊆ q)
    (hR : IsInteriorStar (starTets hK u) u)
    (hdisc : IsDisc (frontier (starTets hK u) (posVertices K P hK)))
    (hdisc' : IsDisc (frontier (starTets hK u) (posVertices K (changedSign P u) hK))) :
    IsPLCell 1 (starLevel K P u) (starRim K P u) ∧
      IsPLCell 1 (starLevel K (changedSign P u) u) (starRim K P u) ∧
      IsPLCell 2 (wedge K P u) (starLevel K P u ∪ starLevel K (changedSign P u) u) := by
  have hP' : ∀ s ∈ K.faces, ∀ w ∈ s, changedSign P u w ≠ 0 := fun s hs w hw ↦ by
    rcases eq_or_ne w u with rfl | hwu
    · simpa [changedSign] using hP s hs w hw
    · rw [changedSign, Function.update_of_ne hwu]
      exact hP s hs w hw
  have hD := isPLCell_starLevel hK hP hpure hR hdisc
  have hD' := isPLCell_starLevel hK hP' hpure hR hdisc'
  rw [starRim_changedSign] at hD'
  have hinter : starLevel K P u ∩ starLevel K (changedSign P u) u ⊆ starRim K P u :=
    (starLevel_inter hu).le
  obtain ⟨ψ, hψ⟩ := exists_bijOn_plSphere_two hD hD' hinter
  refine ⟨hD, hD', ?_⟩
  have hne : (starLevel K P u ∪ starLevel K (changedSign P u) u).Nonempty := by
    obtain ⟨j, hj, -⟩ := hD
    exact ⟨j 0, .inl (hj.bijOn.mapsTo (zero_mem_plBall_sdiff 1).1)⟩
  rw [← coneOver_rim_union hu hne]
  exact isPLCell_coneOver hψ u (coneOver_rim_unique hu)

end Canon.Ends
