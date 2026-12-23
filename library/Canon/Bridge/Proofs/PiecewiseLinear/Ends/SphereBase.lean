/-
Sphere levels in a cone over a sphere.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Euler
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Induction
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SimplexCell
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SphereSide

/-!
# Levels over a sphere

A cone over a sphere of triangles is a cell with the base as boundary.  So a sphere level bounds a
ball when the base is on the other side, and the side of the vertex is a cone over it when the base
is not.  A sphere level whose positive vertices avoid the side triangles of any cone over a surface
lies inside one tetrahedron, so it bounds a ball.

## Main results

* `Canon.Ends.IsConeOnSurface.isPLCell_space`: the cone over a sphere.
* `Canon.Ends.sphereBase`: levels over a sphere.
* `Canon.Ends.isPLCell_nonnegSet_of_avoid`: levels inside a tetrahedron.
-/

noncomputable section

open Set Topology Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop} {s r : Finset E} {y : E}

/-- A closed set with the open face of a simplex has its vertices. -/
theorem coe_subset_of_openFace_subset {C : Set E} (hC : IsClosed C) (hs : openFace s ⊆ C) :
    (s : Set E) ⊆ C := fun y hy ↦ by
  by_contra hyC
  obtain ⟨z, hz, hzC⟩ := exists_mem_openFace_inter (subset_convexHull ℝ (s : Set E) hy)
    hC.isOpen_compl hyC
  exact hzC (hs hz)

/-- A simplex of a subdivision with a point in a face lies in it. -/
theorem coe_subset_of_subdivision (hsub : IsSubdivision K K₀) (hr : r ∈ K.faces)
    (hy : y ∈ openFace r) (hs : s ∈ K₀.faces) (hys : y ∈ convexHull ℝ (s : Set E)) :
    (r : Set E) ⊆ convexHull ℝ (s : Set E) := by
  obtain ⟨t, ht, hrt⟩ := hsub.exists_openFace_subset hr
  obtain ⟨u, hus, hne, hyu⟩ := exists_mem_openFace hys
  have hu : u ∈ K₀.faces := K₀.down_closed hs hus hne
  rw [face_eq_of_mem_openFace ht hu (hrt hy) hyu] at hrt
  exact coe_subset_of_openFace_subset (s.finite_toSet.isClosed_convexHull ℝ)
    ((hrt.trans (openFace_subset_convexHull u)).trans (convexHull_mono (Finset.coe_subset.2 hus)))

/-- The vertex of a cone is off the faces without it. -/
theorem vertex_notMem_convexHull (hv : {v} ∈ K₀.faces) (hs : s ∈ K₀.faces) (hvs : v ∉ s) :
    v ∉ convexHull ℝ (s : Set E) := fun h ↦ by
  have := K₀.inter_subset_convexHull hv hs
    ⟨subset_convexHull ℝ _ (Finset.mem_singleton_self v), h⟩
  rw [show (↑({v} : Finset E) : Set E) ∩ ↑s = ∅ by simp [hvs]] at this
  simp at this

section Cone

variable [DecidableEq E]

namespace IsConeOnSurface

variable (hK₀ : IsConeOnSurface K₀ v)
include hK₀

/-- The vertex is off the base. -/
theorem notMem_baseSet : v ∉ baseSet K₀ v := fun h ↦ by
  obtain ⟨s, hs, hvs⟩ := mem_iUnion₂.1 h
  exact vertex_notMem_convexHull hK₀.vertex_mem hs.1 hs.2 hvs

/-- The cone is star-shaped at the vertex. -/
theorem starConvex_space : StarConvex ℝ v K₀.space := fun x hx ↦ by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  intro a b ha hb hab
  refine K₀.convexHull_subset_space (hK₀.insert_mem s hs) (convex_convexHull ℝ _
    (subset_convexHull ℝ _ (Finset.mem_insert_self v s))
    (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert v s)) hxs) ha hb hab)

/-- The cone is the union of the segments from the vertex to the base. -/
theorem space_eq_coneOver : K₀.space = coneOver v (baseSet K₀ v) := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, hst, htc, hvt⟩ := hK₀.exists_tetrahedron hs
    have hne : (↑(t.erase v) : Set E).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos, Finset.card_erase_of_mem hvt, htc]
      norm_num
    have hx' : x ∈ convexHull ℝ (insert v (↑(t.erase v) : Set E)) := by
      rw [← Finset.coe_insert, Finset.insert_erase hvt]
      exact convexHull_mono (Finset.coe_subset.2 hst) hxs
    rw [convexHull_insert hne, mem_convexJoin] at hx'
    obtain ⟨a, ha, y, hy, hxy⟩ := hx'
    rw [mem_singleton_iff] at ha
    rw [ha, segment_eq_image'] at hxy
    obtain ⟨θ, hθ, rfl⟩ := hxy
    exact add_smul_mem_coneOver (mem_biUnion (show t.erase v ∈ {r ∈ K₀.faces | v ∉ r} from
      ⟨K₀.down_closed ht (Finset.erase_subset v t) (Finset.coe_nonempty.1 hne),
        Finset.notMem_erase v t⟩) hy) hθ
  · rintro _ ⟨⟨y, θ⟩, ⟨hy, hθ⟩, rfl⟩
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    have hyK : y ∈ K₀.space := K₀.convexHull_subset_space ht.1 hyt
    exact hK₀.starConvex_space.segment_subset hyK
      (segment_eq_image' ℝ v y ▸ ⟨θ, hθ, rfl⟩)

variable [FiniteDimensional ℝ E]

/-- The segments from the vertex to the base meet only in the vertex. -/
theorem ray_unique {y z : E} (hy : y ∈ baseSet K₀ v) (hz : z ∈ baseSet K₀ v) {a b : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) (h : v + a • (y - v) = v + b • (z - v)) :
    y = z ∧ a = b := by
  let P : E → ℝ := fun w ↦ if w = v then 1 else 0
  have key : ∀ {y : E}, y ∈ baseSet K₀ v → ∀ {a : ℝ}, a ∈ Ioc (0 : ℝ) 1 →
      vertexMap K₀ P (v + a • (y - v)) = 1 - a := by
    intro y hy a ha
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    have hI := hK₀.insert_mem t ht.1
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K₀.indep hI) P
    have hsub := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 (Finset.subset_insert v t)) hyt
    have hv := subset_convexHull ℝ ((insert v t : Finset E) : Set E) (Finset.mem_insert_self v t)
    have hgy : g y = 0 := by
      rw [← vertexMap_eq_affine hI hsub hg, vertexMap_eq_sum ht.1 hyt]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      simp only [P, smul_eq_mul, if_neg (fun h : w = v ↦ ht.2 (h ▸ hw)), mul_zero]
    have hgv : g v = 1 := by rw [hg v (Finset.mem_insert_self v t)]; exact if_pos rfl
    have hmem : v + a • (y - v) ∈ convexHull ℝ ((insert v t : Finset E) : Set E) :=
      (convex_convexHull ℝ _).add_smul_sub_mem hv hsub ⟨ha.1.le, ha.2⟩
    rw [vertexMap_eq_affine hI hmem hg]
    have h1 := apply_ray_of_eq_zero (ℓ := g - ContinuousAffineMap.const ℝ E 1) (c := v)
      (by simp [hgv]) y a
    simp only [ContinuousAffineMap.coe_sub, Pi.sub_apply, ContinuousAffineMap.coe_const,
      Function.const_apply, hgy] at h1
    linarith
  obtain rfl : a = b := by
    have := key hy ha
    rw [h, key hz hb] at this
    linarith
  exact ⟨sub_left_injective (smul_right_injective E ha.1.ne' (add_left_cancel h)), rfl⟩

/-- A cone over a sphere is a cell with the base as boundary. -/
theorem isPLCell_space (hχ : eulerChar (baseTriangles K₀ v hK₀.finite) = 2) :
    IsPLCell 2 K₀.space (baseSet K₀ v) := by
  classical
  let : LinearOrder E := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  obtain ⟨hind, hint, hU⟩ := baseTriangles_realised (by convert hK₀)
  obtain ⟨ψ, hψ⟩ := exists_bijOn_plSphere_of_realised (g := id)
    (T := baseTriangles K₀ v hK₀.finite) hK₀.isSurface hK₀.boundary_eq hK₀.isConnected hχ
    (fun t ht ↦ hind t (by convert ht))
    (fun s hs t ht ↦ by convert hint s (by convert hs) t (by convert ht))
  rw [show ⋃ t ∈ baseTriangles K₀ v hK₀.finite, convexHull ℝ (id '' (t : Set E)) = baseSet K₀ v by
    convert hU] at hψ
  rw [hK₀.space_eq_coneOver]
  exact isPLCell_coneOver hψ v fun y hy z hz a ha b hb h ↦ hK₀.ray_unique hy hz ha hb h

omit hK₀ [DecidableEq E] [FiniteDimensional ℝ E] in
/-- On the base the sign is the sign of the base. -/
theorem sign_baseSet (h : IsSignedSubdivision K₀ K v P pos) (hy : y ∈ baseSet K₀ v) :
    (pos → 0 < vertexMap K P y) ∧ (¬ pos → vertexMap K P y < 0) := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
  obtain ⟨r, hr, hyr⟩ := exists_face_mem_openFace K
    (h.subdivision.space_eq.symm ▸ K₀.convexHull_subset_space hs.1 hys)
  have hrs := coe_subset_of_subdivision h.subdivision hr hyr hs.1 hys
  have hB : ∀ w ∈ r, (0 < P w ↔ pos) := fun w hw ↦
    h.base_sign r hr w hw (mem_biUnion hs (hrs hw))
  have hb : ∀ w ∈ r, 0 < bary K w y := fun w hw ↦ (bary_pos_iff hr hyr w).2 hw
  rw [vertexMap_eq_sum hr (openFace_subset_convexHull r hyr)]
  constructor <;> intro hp
  · exact Finset.sum_pos (fun w hw ↦ smul_pos (hb w hw) ((hB w hw).2 hp))
      (K.nonempty_of_mem_faces hr)
  · exact Finset.sum_neg (fun w hw ↦ smul_neg_of_pos_of_neg (hb w hw)
      (lt_of_le_of_ne (not_lt.1 (mt (hB w hw).1 hp)) (h.ne_zero r hr w hw)))
      (K.nonempty_of_mem_faces hr)

end IsConeOnSurface

end Cone

section Order

variable [LinearOrder E] [FiniteDimensional ℝ E]

/-- A connected level of Euler characteristic two is a piecewise-affine sphere. -/
theorem IsSignedSubdivision.exists_bijOn_plSphere (h : IsSignedSubdivision K₀ K v P pos)
    (hK₀ : IsConeOnSurface K₀ v)
    (hconn : TriangleSurface.IsConnected (levelSurface K P h.finite))
    (hχ : eulerChar (levelSurface K P h.finite) = 2) :
    ∃ ψ, IsPiecewiseAffineBijOn ψ (plSphere 2) (levelSet K P) :=
  exists_bijOn_plSphere_levelSet h.finite h.ne_zero
    (fun _ hs ↦ hK₀.exists_topFace h.subdivision h.finite hs) (h.isSurface_levelSurface hK₀)
    (h.boundary_levelSurface hK₀) hconn hχ

/-- A connected sphere level over a sphere bounds a ball, or a cone at the vertex. -/
theorem sphereBase (K₀ : SimplicialComplex ℝ E) (v : E) : SphereBase K₀ v := by
  intro hK₀ K P pos h hχL hconn hχ
  obtain ⟨ψ, hψ⟩ := h.exists_bijOn_plSphere hK₀ hconn hχ
  have hB : IsPLCell 2 K.space (baseSet K₀ v) := h.subdivision.space_eq ▸ hK₀.isPLCell_space hχL
  refine ⟨fun hp ↦ ?_, fun hp ↦ isPLCell_nonnegSet_of_cell h.finite h.ne_zero hB
    (fun y hy ↦ (IsConeOnSurface.sign_baseSet h hy).2 hp) hψ⟩
  obtain ⟨hL, hX⟩ : levelSet K (fun w ↦ -P w) = levelSet K P ∧
      nonnegSet K (fun w ↦ -P w) = nonposSet K P := by
    constructor <;> ext y <;> simp [levelSet, nonnegSet, nonposSet, vertexMap_neg]
  have hcell := isPLCell_nonnegSet_of_cell (P := fun w ↦ -P w) h.finite
    (fun s hs w hw ↦ neg_ne_zero.2 (h.ne_zero s hs w hw)) hB
    (fun y hy ↦ by rw [vertexMap_neg, neg_lt_zero]; exact (IsConeOnSurface.sign_baseSet h hy).1 hp)
    (hL.symm ▸ hψ)
  rw [hL, hX] at hcell
  have hvK := singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem
  have hv : v ∈ nonposSet K P := by
    refine ⟨K.convexHull_subset_space hvK (subset_convexHull ℝ _ (by simp)), ?_⟩
    rw [vertexMap_vertex hvK (Finset.mem_singleton_self v)]
    exact h.vertex_neg.le
  have hv' : v ∉ levelSet K P := fun hl ↦ by
    have := hl.2
    rw [vertexMap_vertex hvK (Finset.mem_singleton_self v)] at this
    exact h.vertex_neg.ne this
  obtain ⟨g, hg, hgL, hgv⟩ := hcell.exists_extend_cone (φ := flatten)
    (R' := flatten '' levelSet K P)
    (.of_affine (flatten : E →ᴬ[ℝ] E × ℝ) flatten_injective.injOn.bijOn_image) hv hv' ((0 : E), (1 : ℝ))
    fun y hy z hz a ha b _ he ↦ capCone_ray_unique hy hz ha he
  exact ⟨g, hg, hgL, hgv⟩

end Order

variable [FiniteDimensional ℝ E] [DecidableEq E]

/-- A sphere level all of whose positive vertices avoid the triangles at the vertex and the base
bounds a ball in a tetrahedron. -/
theorem isPLCell_nonnegSet_of_avoid (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P False)
    {ψ : (Fin 3 → ℝ) → E} (hψ : IsPiecewiseAffineBijOn ψ (plSphere 2) (levelSet K P))
    (havoid : ∀ s ∈ K.faces, ∀ w ∈ s, 0 < P w → ∀ e ∈ K₀.faces, v ∈ e → e.card = 3 →
      w ∉ convexHull ℝ (e : Set E)) :
    IsPLCell 2 (nonnegSet K P) (levelSet K P) := by
  classical
  have hK := h.finite
  have hsub := h.subdivision
  -- a face with a positive vertex and a point in a face makes the latter a tetrahedron
  have hbig : ∀ {r t : Finset E} {y w : E}, r ∈ K.faces → y ∈ openFace r → w ∈ r → 0 < P w →
      t ∈ K₀.faces → y ∈ convexHull ℝ (t : Set E) → t.card = 4 ∧ v ∈ t := by
    intro r t y w hr hy hw hpw ht hyt
    have hwt := coe_subset_of_subdivision hsub hr hy ht hyt hw
    by_cases hvt : v ∈ t
    · refine ⟨le_antisymm (hK₀.card_le t ht) ?_, hvt⟩
      by_contra! hlt
      obtain ⟨u, hu, htu, huc, -⟩ := hK₀.exists_tetrahedron ht
      obtain ⟨e, hte, heu, hec⟩ := Finset.exists_subsuperset_card_eq htu
        (show t.card ≤ 3 by omega) (show 3 ≤ u.card by omega)
      exact havoid r hr w hw hpw e (K₀.down_closed hu heu (Finset.card_pos.1 (by omega)))
        (hte hvt) hec (convexHull_mono (Finset.coe_subset.2 hte) hwt)
    · exact absurd ((h.base_sign r hr w hw (mem_biUnion (show t ∈ {r ∈ K₀.faces | v ∉ r} from
        ⟨ht, hvt⟩) hwt)).1 hpw) id
  -- the points on the positive side
  have hwit : ∀ {y}, y ∈ K.space → 0 ≤ vertexMap K P y →
      ∃ r ∈ K.faces, y ∈ openFace r ∧ ∃ w ∈ r, 0 < P w := by
    intro y hy h0
    obtain ⟨r, hr, hyr⟩ := exists_face_mem_openFace K hy
    refine ⟨r, hr, hyr, ?_⟩
    by_contra! hno
    refine h0.not_gt ?_
    rw [vertexMap_eq_sum hr (openFace_subset_convexHull r hyr)]
    exact Finset.sum_neg (fun w hw ↦ smul_neg_of_pos_of_neg ((bary_pos_iff hr hyr w).2 hw)
      ((hno w hw).lt_of_ne (h.ne_zero r hr w hw))) (K.nonempty_of_mem_faces hr)
  have hKc : IsPreconnected K.space :=
    hsub.space_eq.symm ▸ (hK₀.starConvex_space.isPathConnected
      (K₀.convexHull_subset_space hK₀.vertex_mem
        (subset_convexHull ℝ _ (by simp)))).isConnected.isPreconnected
  have hjc : ContinuousOn ψ (Metric.sphere 0 1) := plSphere_eq_sphere 2 ▸ hψ.isPiecewiseAffineOn.1
  obtain ⟨hposc, -⟩ :=
    isPreconnected_sides hK h.ne_zero hKc hjc (plSphere_eq_sphere 2 ▸ hψ.bijOn)
  set Pos := {y | y ∈ K.space ∧ 0 < vertexMap K P y}
  have hPos : IsPreconnected Pos := by
    convert hposc.image Subtype.val continuous_subtype_val.continuousOn using 1
    ext y
    exact ⟨fun hy ↦ ⟨⟨y, hy.1⟩, hy.2, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩⟩
  -- the level is approached from the positive side
  have hclos : nonnegSet K P ⊆ closure Pos := by
    intro y hy
    obtain ⟨r, hr, hyr, w, hw, hpw⟩ := hwit hy.1 hy.2
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hr) P
    have hy' := openFace_subset_convexHull r hyr
    have hw' := subset_convexHull ℝ (r : Set E) hw
    have hopen : openSegment ℝ y w ⊆ Pos := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have hz := convex_convexHull ℝ (r : Set E) hy' hw' ha.le hb.le hab
      refine ⟨K.convexHull_subset_space hr hz, ?_⟩
      rw [vertexMap_eq_affine hr hz hg]
      have h0 : (g : E →ᵃ[ℝ] ℝ) (a • y + b • w) = a * g y + b * g w :=
        Convex.combo_affine_apply hab
      rw [ContinuousAffineMap.coe_toAffineMap] at h0
      rw [h0, ← vertexMap_eq_affine hr hy' hg, hg w hw]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hy.2) (mul_pos hb hpw)
    refine closure_mono hopen ?_
    rw [closure_openSegment]
    exact left_mem_segment ℝ y w
  obtain ⟨z, hz⟩ := (plSphere_eq_sphere 2).symm ▸
    (NormedSpace.sphere_nonempty (E := Fin 3 → ℝ) (x := 0)).2 zero_le_one
  obtain ⟨y₀, hy₀⟩ : Pos.Nonempty := closure_nonempty_iff.1
    ⟨ψ z, hclos ⟨(hψ.bijOn.mapsTo hz).1, (hψ.bijOn.mapsTo hz).2.ge⟩⟩
  obtain ⟨r₀, hr₀, hyr₀, w₀, hw₀, hpw₀⟩ := hwit hy₀.1 hy₀.2.le
  obtain ⟨t₀, ht₀, hrt₀⟩ := hsub.exists_openFace_subset hr₀
  obtain ⟨hc₀, hv₀⟩ := hbig hr₀ hyr₀ hw₀ hpw₀ ht₀ (openFace_subset_convexHull t₀ (hrt₀ hyr₀))
  -- the positive side is in one tetrahedron
  have honly : Pos ⊆ convexHull ℝ (t₀ : Set E) := by
    let others : Set E := ⋃ t ∈ {t ∈ K₀.faces | t ≠ t₀ ∧ t.card = 4}, convexHull ℝ (t : Set E)
    have hothers : IsClosed others :=
      (hK₀.finite.sep _).isClosed_biUnion fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
    have hcover : Pos ⊆ convexHull ℝ (t₀ : Set E) ∪ others := fun y hy ↦ by
      obtain ⟨r, hr, hyr, w, hw, hpw⟩ := hwit hy.1 hy.2.le
      obtain ⟨t, ht, hrt⟩ := hsub.exists_openFace_subset hr
      have hyt := openFace_subset_convexHull t (hrt hyr)
      by_cases he : t = t₀
      · exact .inl (he ▸ hyt)
      · exact .inr (mem_biUnion ⟨ht, he, (hbig hr hyr hw hpw ht hyt).1⟩ hyt)
    have hdisj : Pos ∩ (convexHull ℝ (t₀ : Set E) ∩ others) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨hy, hy1, hy2⟩
      obtain ⟨t, ⟨ht, hne, htc⟩, hyt⟩ := mem_iUnion₂.1 hy2
      obtain ⟨r, hr, hyr, w, hw, hpw⟩ := hwit hy.1 hy.2.le
      have hm := K₀.inter_subset_convexHull ht₀ ht ⟨hy1, hyt⟩
      rw [← Finset.coe_inter] at hm
      have hne' : (t₀ ∩ t).Nonempty := by
        rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
        exact ⟨y, hm⟩
      have hcard := (hbig hr hyr hw hpw (K₀.down_closed ht₀ Finset.inter_subset_left hne') hm).1
      refine hne (Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) (by omega)).symm
      have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : t₀ ∩ t ⊆ t₀) (by omega)
      rw [← this] at ha
      exact (Finset.mem_inter.1 ha).2
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hPos _ _
      (t₀.finite_toSet.isClosed_convexHull ℝ) hothers hcover hdisj).resolve_right fun hsub' ↦ ?_
    exact notMem_empty y₀ (hdisj.subset
      ⟨hy₀, openFace_subset_convexHull t₀ (hrt₀ hyr₀), hsub' hy₀⟩)
  have hnonneg : nonnegSet K P ⊆ convexHull ℝ (t₀ : Set E) :=
    hclos.trans (closure_minimal honly (t₀.finite_toSet.isClosed_convexHull ℝ))
  -- the subdivision of that tetrahedron
  let K' : SimplicialComplex ℝ E :=
    { faces := {r ∈ K.faces | (r : Set E) ⊆ convexHull ℝ (t₀ : Set E)}
      isRelLowerSet_faces := fun r hr ↦ ⟨K.nonempty_of_mem_faces hr.1, fun u hu hne ↦
        ⟨K.down_closed hr.1 hu hne, (Finset.coe_subset.2 hu).trans hr.2⟩⟩
      indep := fun {r} hr ↦ K.indep hr.1
      inter_subset_convexHull := fun {r u} hr hu ↦ K.inter_subset_convexHull hr.1 hu.1 }
  have hK' : K'.faces.Finite := hK.subset fun r hr ↦ hr.1
  have hspace : K'.space = convexHull ℝ (t₀ : Set E) := by
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · refine iUnion₂_subset fun r hr ↦ convexHull_min hr.2 (convex_convexHull ℝ _)
    · obtain ⟨r, hr, hyr⟩ := exists_face_mem_openFace K
        (hsub.space_eq.symm ▸ K₀.convexHull_subset_space ht₀ hy)
      exact mem_biUnion (show r ∈ K'.faces from
        ⟨hr, coe_subset_of_subdivision hsub hr hyr ht₀ hy⟩) (openFace_subset_convexHull r hyr)
  have hval : ∀ y ∈ K'.space, vertexMap K' P y = vertexMap K P y := fun y hy ↦
    vertexMap_eq_of_subset (L := K') (fun r hr ↦ hr.1) hy
  have hsame : nonnegSet K' P = nonnegSet K P ∧ levelSet K' P = levelSet K P := by
    have hsp : K'.space ⊆ K.space :=
      iUnion₂_subset fun r hr ↦ K.convexHull_subset_space hr.1
    constructor <;> refine Subset.antisymm (fun y hy ↦ ⟨hsp hy.1, hval y hy.1 ▸ hy.2⟩) fun y hy ↦ ?_
    · have hyK : y ∈ K'.space := hspace ▸ hnonneg hy
      exact ⟨hyK, (hval y hyK).symm ▸ hy.2⟩
    · have hyK : y ∈ K'.space := hspace ▸ hnonneg ⟨hy.1, hy.2.ge⟩
      exact ⟨hyK, (hval y hyK).symm ▸ hy.2⟩
  -- the tetrahedron is a cell
  obtain ⟨R, hR, hRb⟩ := exists_isPLCell_convexHull (K₀.indep ht₀) hc₀
  rw [← hspace] at hR
  have hcell := isPLCell_nonnegSet_of_cell (P := P) hK' (fun r hr ↦ h.ne_zero r hr.1) hR
    (fun y hy ↦ by
      rw [hval y (hR.subset hy)]
      by_contra! h0
      obtain ⟨e, het, hec, hye⟩ := hRb y hy
      obtain ⟨r, hr, hyr, w, hw, hpw⟩ := hwit (hsub.space_eq.symm ▸
        K₀.convexHull_subset_space ht₀ (hspace ▸ hR.subset hy)) h0
      have := (hbig hr hyr hw hpw (K₀.down_closed ht₀ het (Finset.card_pos.1 (by omega))) hye).1
      omega)
    (hsame.2.symm ▸ hψ)
  rw [hsame.1, hsame.2] at hcell
  exact hcell

end Canon.Ends
