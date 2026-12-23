/-
The triangles of a complex whose space is a disc.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.DiscCone
import Canon.Diagram.MoveBound.Proofs.Tower.SphereTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles

/-!
# The triangles of a triangulated disc

A complex in a vector space whose space is a closed disc is coned to a point of one dimension
higher.  The cone is a three-manifold with the apex on the boundary, so the complex is the link of
a boundary vertex: its triangles form a disc, every face of the complex lies in a triangle, and
the boundary edges fill the points that go to the unit circle.

## Main results

* `LowDimensionalTopology.Tower.exists_coneComplex`: the cone as a complex.
* `LowDimensionalTopology.Tower.exists_discTriangles`: **the triangles**.
-/

open Set Metric Topology Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
  {T : Finset (Finset V)}

/-- **The cone on a complex is a complex**: its space is the cone on the space, and it has the
join of each face with the apex. -/
theorem exists_coneComplex (hne : T.Nonempty)
    (hT : ∀ s ∈ T, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → V) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set V) ∩
      convexHull ℝ (u : Set V) ⊆ convexHull ℝ ((s : Set V) ∩ u)) :
    ∃ K : Geometry.SimplicialComplex ℝ (V × ℝ), K.faces.Finite ∧
      (∀ f ∈ K.faces, ∃ s ∈ insert ∅ T, f = s.image (LinearMap.inl ℝ V ℝ) ∨
        f = insert (coneApex V) (s.image (LinearMap.inl ℝ V ℝ))) ∧
      (∀ s ∈ insert ∅ T, insert (coneApex V) (s.image (LinearMap.inl ℝ V ℝ)) ∈ K.faces) ∧
      K.space = coneSet (⋃ s ∈ T, convexHull ℝ (s : Set V)) := by
  classical
  set inl := LinearMap.inl ℝ V ℝ
  have hdown : IsLowerSet (coneFaces T) := by
    intro f g hgf hf
    obtain ⟨s, hs, -, hfs⟩ := mem_coneFaces_cases hf
    set r := s.filter fun v => inl v ∈ g
    have hr : r ∈ insert ∅ T := by
      rcases r.eq_empty_or_nonempty with h | h
      · simp [h]
      · exact Finset.mem_insert_of_mem ((hT s ((Finset.mem_insert.1 hs).resolve_left
          (h.mono (Finset.filter_subset _ _)).ne_empty)).2.2 _ (Finset.filter_subset _ _) h)
    have hmem : ∀ z ∈ g, z ≠ coneApex V → z ∈ r.image inl := fun z hz hza => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1
        ((Finset.mem_insert.1 (hfs (hgf hz))).resolve_left hza)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hz⟩)
    have hback : r.image inl ⊆ g := Finset.image_subset_iff.2 fun v hv => (Finset.mem_filter.1 hv).2
    by_cases hag : coneApex V ∈ g
    · refine ⟨r, hr, Or.inr (Finset.Subset.antisymm (fun z hz => ?_)
        (Finset.insert_subset hag hback))⟩
      exact Finset.mem_insert.2 (or_iff_not_imp_left.2 (hmem z hz))
    · exact ⟨r, hr, Or.inl (Finset.Subset.antisymm
        (fun z hz => hmem z hz fun h => hag (h ▸ hz)) hback)⟩
  let K := Geometry.SimplicialComplex.ofErase (coneFaces T)
    (fun f hf => coneFaces_indep (fun s hs => (hT s hs).2.1) hf) hdown
    (fun f hf g hg => coneFaces_inter hint hf hg)
  have hface : ∀ s ∈ insert ∅ T, insert (coneApex V) (s.image inl) ∈ K.faces := fun s hs =>
    ⟨⟨s, hs, Or.inr rfl⟩, Finset.insert_ne_empty _ _⟩
  refine ⟨K, ?_, fun f hf => ?_, hface, ?_⟩
  · refine Set.Finite.subset (((insert ∅ T).image (Finset.image inl) ∪
      (insert ∅ T).image fun s => insert (coneApex V) (s.image inl))).finite_toSet ?_
    rintro f ⟨⟨s, hs, rfl | rfl⟩, -⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
  · obtain ⟨⟨s, hs, hf⟩, -⟩ := hf
    exact ⟨s, hs, hf⟩
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, coneSet, mem_image, mem_prod,
    mem_iUnion₂, Prod.exists]
  constructor
  · rintro ⟨f, ⟨hf, -⟩, hx⟩
    obtain ⟨s, hs, -, hfs⟩ := mem_coneFaces_cases hf
    rcases eq_apex_or_of_mem_hull (s := s) (convexHull_mono (by
      rw [← Finset.coe_image, ← Finset.coe_insert]
      exact Finset.coe_subset.2 hfs) hx) with rfl | ⟨c, hc, y, hy, rfl⟩
    · obtain ⟨t, ht⟩ := hne
      obtain ⟨v, hv⟩ := (hT t ht).1
      exact ⟨v, 0, ⟨⟨t, ht, subset_convexHull ℝ _ hv⟩, left_mem_Icc.2 zero_le_one⟩,
        by simp [conePoint, coneApex]⟩
    · exact ⟨y, c, ⟨⟨s, (Finset.mem_insert.1 hs).resolve_left fun h => by simp [h] at hy, hy⟩,
        hc.1.le, hc.2⟩, rfl⟩
  · rintro ⟨y, c, ⟨⟨s, hs, hy⟩, hc⟩, rfl⟩
    refine ⟨_, hface s (Finset.mem_insert_of_mem hs), ?_⟩
    rw [Finset.coe_insert, Finset.coe_image]
    exact mk_mem_hull hc hy

/-- The middle of the segment to a point of an open face lies in the open face with the apex. -/
theorem conePoint_half_mem_openFace {s : Finset V} {y : V} (hy : y ∈ openFace s) :
    conePoint (y, 1 / 2) ∈
      openFace (insert (coneApex V) (s.image (LinearMap.inl ℝ V ℝ))) := by
  obtain ⟨w, hw, hw1, rfl⟩ := hy
  let W : V × ℝ → ℝ := fun z => if z = coneApex V then 1 / 2 else w z.1 / 2
  have hW : ∀ v, W (LinearMap.inl ℝ V ℝ v) = w v / 2 := fun v => by
    simp only [W]
    rw [if_neg (by simp [coneApex])]
    rfl
  refine ⟨W, fun z hz => ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.1 hz with rfl | hz'
    · simp [W]
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz'
      rw [hW]
      exact half_pos (hw v hv)
  · rw [Finset.sum_insert (coneApex_notMem s), Finset.sum_image LinearMap.inl_injective.injOn,
      Finset.sum_congr rfl fun v _ => hW v, ← Finset.sum_div, hw1]
    simp [W]
    norm_num
  · rw [Finset.sum_insert (coneApex_notMem s), Finset.sum_image LinearMap.inl_injective.injOn,
      Finset.sum_congr rfl fun v _ => by rw [hW]]
    simp only [W, if_pos, LinearMap.inl_apply, coneApex, conePoint, Prod.smul_mk, smul_zero]
    rw [Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · simp [Prod.fst_sum, Finset.smul_sum, smul_smul, div_eq_inv_mul]
    · simp [Prod.snd_sum]
      norm_num

/-- **The triangles of a triangulated disc.**  If the space of a complex is a closed disc, its
triangles fill it and form a disc whose boundary edges fill the rim. -/
theorem exists_discTriangles [FiniteDimensional ℝ V]
    (hT : ∀ s ∈ T, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → V) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set V) ∩
      convexHull ℝ (u : Set V) ⊆ convexHull ℝ ((s : Set V) ∩ u))
    (e : ↥(⋃ s ∈ T, convexHull ℝ (s : Set V)) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ T' ⊆ T, IsDisc T' ∧
      ⋃ s ∈ T', convexHull ℝ (s : Set V) = ⋃ s ∈ T, convexHull ℝ (s : Set V) ∧
      ⋃ d ∈ boundary T', convexHull ℝ (d : Set V) =
        Subtype.val '' {x | ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
  classical
  set inl := LinearMap.inl ℝ V ℝ
  have hinj : Function.Injective inl := LinearMap.inl_injective
  set a := coneApex V
  have hne : T.Nonempty := by
    obtain ⟨⟨x, hx⟩, -⟩ : ∃ x : ↥(⋃ s ∈ T, convexHull ℝ (s : Set V)), True :=
      ⟨e.symm ⟨0, mem_closedBall_self zero_le_one⟩, trivial⟩
    obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 hx
    exact ⟨s, hs⟩
  obtain ⟨K, hK, hfaces, hface, hspace⟩ := exists_coneComplex hne hT hint
  obtain ⟨hM', hapex', hmid'⟩ := exists_discCone e
  rw [← hspace] at hM' hapex' hmid'
  have hPL := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hM'
  have ha : ({a} : Finset (V × ℝ)) ∈ K.faces := by
    simpa using hface ∅ (Finset.mem_insert_self _ _)
  have haK : a ∈ K.space := K.subset_space ha (Finset.mem_coe.2 (Finset.mem_singleton_self a))
  have hab : a ∈ plBoundary 3 K.space :=
    (mem_plBoundary_iff_mem_manifoldBoundary hPL ⟨a, haK⟩).2 (hapex' _ rfl)
  obtain ⟨U, f, hf, haU⟩ := hPL a haK
  obtain ⟨hS, hc⟩ := isSurface_linkTriangles hK hf ha haU
  have hD : IsDisc (linkTriangles hK a) :=
    { toIsSurface := hS, connected := hc
      boundary_nonempty := (boundary_linkTriangles_nonempty hK hf ha haU).2 hab
      eulerChar_eq := by rw [eulerChar_linkTriangles hK hf ha haU, if_pos hab] }
  -- the link lies at height zero
  have hlink : ∀ q ∈ linkTriangles hK a, ∃ s ∈ T, s.card = 3 ∧ q = s.image inl := by
    intro q hq
    obtain ⟨haq, hqK, hq3⟩ := (mem_linkTriangles hK).1 hq
    obtain ⟨s, hs, he | he⟩ := hfaces _ hqK
    · exact absurd (he ▸ Finset.mem_insert_self a q) (coneApex_notMem s)
    · have hq' : q = s.image inl := by
        rw [← Finset.erase_insert haq, he, Finset.erase_insert (coneApex_notMem s)]
      rw [hq', Finset.card_image_of_injective _ hinj] at hq3
      exact ⟨s, (Finset.mem_insert.1 hs).resolve_left fun h => by simp [h] at hq3, hq3, hq'⟩
  set L := linkTriangles hK a
  have hr : Set.InjOn Prod.fst (vertices L : Set (V × ℝ)) := by
    have hz : ∀ z ∈ vertices L, z = inl z.1 := fun z hz => by
      obtain ⟨q, hq, hzq⟩ := mem_vertices.1 hz
      obtain ⟨s, -, -, rfl⟩ := hlink q hq
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hzq
      rfl
    exact fun z hz' w hw he => (hz z hz').trans ((congrArg inl he).trans (hz w hw).symm)
  set T' := L.image (Finset.image Prod.fst)
  have hsub : T' ⊆ T := Finset.image_subset_iff.2 fun q hq => by
    obtain ⟨s, hs, -, rfl⟩ := hlink q hq
    simpa [Finset.image_image, Function.comp_def, inl] using hs
  have hcover : ∀ s ∈ T, ∃ u ∈ T', s ⊆ u := by
    intro s hs
    obtain ⟨q, hq, hsq⟩ := exists_topFace_superset_of_manifold hK hM'
      (hface s (Finset.mem_insert_of_mem hs))
    obtain ⟨hqK, hq4⟩ := (mem_topFaces hK).1 hq
    have haq : a ∈ q := hsq (Finset.mem_insert_self _ _)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨(mem_topFaces hK).2 ⟨hqK, hq4⟩, haq⟩)), fun v hv => ?_⟩
    exact Finset.mem_image.2 ⟨inl v, Finset.mem_erase.2
      ⟨fun h => coneApex_notMem s (show a ∈ _ from h ▸ Finset.mem_image_of_mem inl hv),
        hsq (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))⟩, rfl⟩
  have hD' : IsDisc T' :=
    { toIsSurface := hS.image hr, connected := hc.image hr
      boundary_nonempty := by
        rw [boundary_image hr]
        exact hD.boundary_nonempty.image _
      eulerChar_eq := (eulerChar_image hr).trans hD.eulerChar_eq }
  refine ⟨T', hsub, hD', ?_, ?_⟩
  · refine subset_antisymm (biUnion_subset_biUnion_left hsub) (iUnion₂_subset fun s hs => ?_)
    obtain ⟨u, hu, hsu⟩ := hcover s hs
    exact subset_iUnion₂_of_subset u hu (convexHull_mono (Finset.coe_subset.2 hsu))
  -- an open face is on the rim exactly under a boundary edge
  have key : ∀ s ∈ T, ∀ (y : V) (hyX : y ∈ ⋃ s ∈ T, convexHull ℝ (s : Set V)), y ∈ openFace s →
      (‖(e ⟨y, hyX⟩ : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔ ∃ d ∈ boundary T', s ⊆ d) := by
    intro s hs y hyX hy
    have hmem : conePoint (y, 1 / 2) ∈ K.space := by
      rw [hspace]
      exact mem_image_of_mem _ ⟨hyX, by norm_num⟩
    have hF := hface s (Finset.mem_insert_of_mem hs)
    rw [← hmid' ⟨y, hyX⟩ ⟨_, hmem⟩ rfl, ← mem_plBoundary_iff_mem_manifoldBoundary hPL ⟨_, hmem⟩,
      mem_plBoundary_iff_isBoundaryFace_topFaces hK hPL hF (conePoint_half_mem_openFace hy)]
    constructor
    · rintro ⟨u, hu3, hsu, hdeg⟩
      have hau : a ∈ u := hsu (Finset.mem_insert_self _ _)
      have hdeg' : degree L (u.erase a) = 1 := by
        rw [degree_linkTriangles hK (Finset.notMem_erase a u), Finset.insert_erase hau]
        exact hdeg
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < (L.filter (u.erase a ⊆ ·)).card by
        rw [← degree, hdeg']; exact one_pos)
      obtain ⟨hqL, huq⟩ := Finset.mem_filter.1 hq
      have hb : u.erase a ∈ boundary L := TriangleSurface.mem_boundary.2
        ⟨mem_edges.2 ⟨by rw [Finset.card_erase_of_mem hau, hu3], q, hqL, huq⟩, hdeg'⟩
      refine ⟨_, by rw [boundary_image hr]; exact Finset.mem_image_of_mem _ hb, fun v hv => ?_⟩
      exact Finset.mem_image.2 ⟨inl v, Finset.mem_erase.2
        ⟨fun h => coneApex_notMem s (show a ∈ _ from h ▸ Finset.mem_image_of_mem inl hv),
          hsu (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))⟩, rfl⟩
    · rintro ⟨d, hd, hsd⟩
      rw [boundary_image hr] at hd
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨hde, hdeg⟩ := TriangleSurface.mem_boundary.1 hd'
      obtain ⟨hd2, q, hq, hdq⟩ := mem_edges.1 hde
      have had : a ∉ d' := fun h => ((mem_linkTriangles hK).1 hq).1 (hdq h)
      refine ⟨insert a d', by rw [Finset.card_insert_of_notMem had, hd2],
        Finset.insert_subset_insert _ fun z hz => ?_, ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (hsd hv)
        obtain ⟨r, -, -, rfl⟩ := hlink q hq
        obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 (hdq hw)
        obtain rfl : v' = v := hwv
        exact hw
      · rw [← hdeg, degree_linkTriangles hK had]
        rfl
  refine subset_antisymm (iUnion₂_subset fun d hd y hy => ?_) ?_
  · obtain ⟨-, t, ht, hdt⟩ := mem_edges.1 (boundary_subset_edges hd)
    obtain ⟨r, hrd, hr0, hyr⟩ := exists_mem_openFace hy
    have hrT : r ∈ T := (hT t (hsub ht)).2.2 r (hrd.trans hdt) hr0
    have hyX : y ∈ ⋃ s ∈ T, convexHull ℝ (s : Set V) :=
      mem_iUnion₂.2 ⟨r, hrT, openFace_subset_convexHull r hyr⟩
    exact ⟨⟨y, hyX⟩, (key r hrT y hyX hyr).2 ⟨d, hd, hrd⟩, rfl⟩
  · rintro _ ⟨⟨y, hyX⟩, hy1, rfl⟩
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hyX
    obtain ⟨r, hrt, hr0, hyr⟩ := exists_mem_openFace hyt
    obtain ⟨d, hd, hrd⟩ := (key r ((hT t ht).2.2 r hrt hr0) y hyX hyr).1 hy1
    exact mem_iUnion₂.2 ⟨d, hd,
      convexHull_mono (Finset.coe_subset.2 hrd) (openFace_subset_convexHull r hyr)⟩

end LowDimensionalTopology.Tower
