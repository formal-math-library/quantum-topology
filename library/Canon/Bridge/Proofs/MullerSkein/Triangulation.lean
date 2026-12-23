/-
A triangulation of a marked surface as a triangulation with characteristic maps.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.Smooth

/-!
# A triangulation of a marked surface as a triangulation with characteristic maps

An ideal triangulation of the complement of the marked points, by glued ideal triangles, extends
to the marked points: the points of a triangle near a missing vertex converge to a marked point.
So the characteristic maps are continuous on the closed triangle, and a smooth positively
oriented triangulation gives an ideal triangulation of the marked surface in the sense of
`Canon.IdealTriangulation`, with the same labels of the sides.

## Main definitions and results

* `Surface.IdealTriangulation.markedFace`: the characteristic map on the closed triangle.
* `Surface.IdealTriangulation.continuousOn_markedFace`: it is continuous there.
* `Surface.IdealTriangulation.exists_other`: the triangulation of the marked surface.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The vertices of the plane triangle go to the vertices of the triangle. -/
theorem planeToTriangle_stdTriangleVertex (k : Fin 3) :
    planeToTriangle (Canon.stdTriangleVertex k) = fun i => if i = k then 1 else 0 := by
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [planeToTriangle, Canon.stdTriangleVertex]

/-- A point of the plane lies in the closed triangle exactly when its barycentric coordinates
are non-negative. -/
theorem mem_stdTriangle_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ Canon.stdTriangle ↔ ∀ i, 0 ≤ planeToTriangle p i := by
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · show 0 ≤ planeToTriangle p 0
      rw [planeToTriangle_apply_zero]; linarith
    · show 0 ≤ planeToTriangle p 1
      rwa [planeToTriangle_apply_one]
    · show 0 ≤ planeToTriangle p 2
      rwa [planeToTriangle_apply_two]
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [planeToTriangle_apply_zero] at h0
    rw [planeToTriangle_apply_one] at h1
    rw [planeToTriangle_apply_two] at h2
    exact ⟨h1, h2, by linarith⟩

/-- A point of the closed triangle is an ideal point or a vertex. -/
theorem planeToTriangle_mem_or_eq_vertex {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Canon.stdTriangle) :
    planeToTriangle p ∈ idealTriangle ∨ ∃ k, p = Canon.stdTriangleVertex k := by
  rw [mem_stdTriangle_iff] at hp
  by_cases h : ∀ i, planeToTriangle p i ≠ 1
  · exact Or.inl ⟨⟨hp, by rw [Fin.sum_univ_three]; exact planeToTriangle_sum p⟩, h⟩
  · push Not at h
    obtain ⟨k, hk⟩ := h
    refine Or.inr ⟨k, ?_⟩
    have hk' : ∀ i, planeToTriangle p i = if i = k then 1 else 0 := by
      intro i
      have hs : ∑ j, planeToTriangle p j = 1 := by
        rw [Fin.sum_univ_three]; exact planeToTriangle_sum p
      split_ifs with hik
      · rw [hik, hk]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk, add_eq_left] at hs
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp j).1 hs i (by simp [hik])
    ext i
    fin_cases i
    · have := hk' 1
      rw [planeToTriangle_apply_one] at this
      fin_cases k <;> simp_all [Canon.stdTriangleVertex]
    · have := hk' 2
      rw [planeToTriangle_apply_two] at this
      fin_cases k <;> simp_all [Canon.stdTriangleVertex]

/-- An ideal point of the plane triangle lies in the closed triangle. -/
theorem mem_stdTriangle_of_mem {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) : p ∈ Canon.stdTriangle :=
  mem_stdTriangle_iff.2 hp.1.1

/-- The open triangle consists of the points with positive barycentric coordinates. -/
theorem mem_stdTriangleInterior_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ Canon.stdTriangleInterior ↔ ∀ i, 0 < planeToTriangle p i := by
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · show 0 < planeToTriangle p 0
      rw [planeToTriangle_apply_zero]; linarith
    · show 0 < planeToTriangle p 1
      rwa [planeToTriangle_apply_one]
    · show 0 < planeToTriangle p 2
      rwa [planeToTriangle_apply_two]
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [planeToTriangle_apply_zero] at h0
    rw [planeToTriangle_apply_one] at h1
    rw [planeToTriangle_apply_two] at h2
    exact ⟨h1, h2, by linarith⟩

/-- The point of the side from the vertex `k` to the vertex `k + 1` at the parameter `t`. -/
def planeSide (k : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • Canon.stdTriangleVertex k + t • Canon.stdTriangleVertex (k + 1)

/-- The barycentric coordinates of a point of a side. -/
theorem planeToTriangle_planeSide (k : Fin 3) (t : ℝ) :
    planeToTriangle (planeSide k t) = sideAt k t := by
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [planeToTriangle, planeSide, Canon.stdTriangleVertex, sideAt]

/-- A side read in the plane runs along the open side. -/
theorem image_planeSide (k : Fin 3) :
    planeSide k '' Ioo 0 1 = Canon.stdTriangleSide k :=
  (openSegment_eq_image ℝ _ _).symm

/-- The side runs injectively. -/
theorem planeSide_injective (k : Fin 3) : Injective (planeSide k) := by
  intro s t h
  have := congrArg (fun p => planeToTriangle p (k + 1)) h
  simpa [planeToTriangle_planeSide] using this

namespace IdealTriangulation

variable {M : Canon.MarkedSurface} {F E : Type*}
  (T : IdealTriangulation M.punctured F E)

/-- The glued space as an open part of the marked surface. -/
theorem isOpenEmbedding_toSurface :
    IsOpenEmbedding fun z => (T.toHomeomorph z : M.carrier) :=
  M.punctured.isOpen.isOpenEmbedding_subtypeVal.comp T.toHomeomorph.isOpenEmbedding

/-- The glued space is the complement of the marked points. -/
theorem range_toSurface :
    range (fun z => (T.toHomeomorph z : M.carrier)) = (M.marked : Set M.carrier)ᶜ := by
  rw [show (fun z => (T.toHomeomorph z : M.carrier)) = Subtype.val ∘ T.toHomeomorph from rfl,
    range_comp, T.toHomeomorph.surjective.range_eq, image_univ, Subtype.range_coe]
  rfl

/-- The marked point at the corner `k` of the face `f`. -/
def markedCorner (q : F × Fin 3) : M.carrier :=
  IdealRealization.cornerLimit M.marked.finite_toSet T.isOpenEmbedding_toSurface
    T.range_toSurface q

/-- The points at the corners are marked. -/
theorem markedCorner_mem (q : F × Fin 3) : T.markedCorner q ∈ M.marked :=
  IdealRealization.cornerLimit_mem _ T.isOpenEmbedding_toSurface T.range_toSurface q

/-- The vertex of the plane triangle at a point that is not an ideal point. -/
def planeVertexIndex (p : EuclideanSpace ℝ (Fin 2)) : Fin 3 :=
  if planeToTriangle p 1 = 1 then 1 else if planeToTriangle p 2 = 1 then 2 else 0

/-- The index of a vertex. -/
theorem planeVertexIndex_stdTriangleVertex (k : Fin 3) :
    planeVertexIndex (Canon.stdTriangleVertex k) = k := by
  fin_cases k <;> simp [planeVertexIndex, planeToTriangle_stdTriangleVertex]

open Classical in
/-- The characteristic map of a face on the closed triangle, marked points included. -/
def markedFace (f : F) (p : EuclideanSpace ℝ (Fin 2)) : M.carrier :=
  if h : planeToTriangle p ∈ idealTriangle then (T.faceMap f ⟨planeToTriangle p, h⟩ : M.carrier)
  else T.markedCorner (f, planeVertexIndex p)

/-- At an ideal point the characteristic map is the face map. -/
theorem markedFace_of_mem (f : F) {p : EuclideanSpace ℝ (Fin 2)}
    (h : planeToTriangle p ∈ idealTriangle) :
    T.markedFace f p = (T.faceMap f ⟨planeToTriangle p, h⟩ : M.carrier) := dif_pos h

/-- A vertex is no ideal point. -/
theorem stdTriangleVertex_notMem (k : Fin 3) :
    planeToTriangle (Canon.stdTriangleVertex k) ∉ idealTriangle := fun h =>
  h.2 k (by simp [planeToTriangle_stdTriangleVertex])

/-- At a vertex the characteristic map is the marked point of the corner. -/
theorem markedFace_vertex (f : F) (k : Fin 3) :
    T.markedFace f (Canon.stdTriangleVertex k) = T.markedCorner (f, k) := by
  rw [markedFace, dif_neg (stdTriangleVertex_notMem k), planeVertexIndex_stdTriangleVertex]

/-- The characteristic map is continuous on the closed triangle. -/
theorem continuousOn_markedFace (f : F) : ContinuousOn (T.markedFace f) Canon.stdTriangle := by
  intro p hp
  have hcont : ContinuousOn (T.markedFace f) (planeToTriangle ⁻¹' idealTriangle) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun q : planeToTriangle ⁻¹' idealTriangle =>
      (T.faceMap f ⟨planeToTriangle q, q.2⟩ : M.carrier)) ?_
      fun q => (T.markedFace_of_mem f q.2).symm
    exact continuous_subtype_val.comp ((T.continuous_faceMap f).comp
      ((continuous_planeToTriangle.comp continuous_subtype_val).subtype_mk _))
  have hvfin : (range Canon.stdTriangleVertex).Finite := finite_range _
  rcases planeToTriangle_mem_or_eq_vertex hp with hid | ⟨k, rfl⟩
  · refine (hcont p hid).mono_of_mem_nhdsWithin ?_
    have hopen : p ∈ (range Canon.stdTriangleVertex)ᶜ := by
      rintro ⟨k, rfl⟩
      exact stdTriangleVertex_notMem k hid
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hvfin.isClosed.isOpen_compl.mem_nhds hopen)] with q hq hq'
    exact (planeToTriangle_mem_or_eq_vertex hq).resolve_right fun ⟨l, hl⟩ => hq' ⟨l, hl.symm⟩
  · intro W hW
    rw [T.markedFace_vertex] at hW
    obtain ⟨ε, hε, hεW⟩ := IdealRealization.exists_pos_forall_mem_of_mem_nhds
      M.marked.finite_toSet T.isOpenEmbedding_toSurface T.range_toSurface (f, k) hW
    have hnear : {q : EuclideanSpace ℝ (Fin 2) | 1 - ε < planeToTriangle q k} ∩
        (range Canon.stdTriangleVertex \ {Canon.stdTriangleVertex k})ᶜ ∈
          𝓝 (Canon.stdTriangleVertex k) := by
      refine inter_mem ((isOpen_lt continuous_const
        ((continuous_apply k).comp continuous_planeToTriangle)).mem_nhds ?_)
        ((hvfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
      simp [planeToTriangle_stdTriangleVertex, hε]
    rw [Filter.mem_map]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnear] with q hq ⟨hqk, hq'⟩
    rcases planeToTriangle_mem_or_eq_vertex hq with hid | ⟨l, rfl⟩
    · show T.markedFace f q ∈ W
      rw [T.markedFace_of_mem f hid]
      exact hεW ⟨planeToTriangle q, hid⟩ hqk
    · obtain rfl : l = k := by
        by_contra hne
        refine hq' ⟨⟨l, rfl⟩, fun h => hne ?_⟩
        rw [← planeVertexIndex_stdTriangleVertex l, h, planeVertexIndex_stdTriangleVertex]
      show T.markedFace f _ ∈ W
      rw [T.markedFace_vertex]
      exact mem_of_mem_nhds hW

/-- The points of a side are ideal points. -/
theorem planeSide_mem (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    planeToTriangle (planeSide k t) ∈ idealTriangle := by
  rw [planeToTriangle_planeSide]
  exact sideAt_mem k ht.1 ht.2

/-- The side `k` of the face `f` covers the edge that labels it. -/
theorem markedFace_image_side (f : F) (k : Fin 3) :
    T.markedFace f '' Canon.stdTriangleSide k = Subtype.val '' T.edgeSet (T.side f k) := by
  rw [← image_planeSide, image_image]
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨T.faceMap f ⟨_, planeSide_mem k ht⟩, ⟨f, k, _, rfl, ?_, rfl⟩,
      (T.markedFace_of_mem f _).symm⟩
    show planeToTriangle (planeSide k t) (k + 2) = 0
    rw [planeToTriangle_planeSide, sideAt_add_two]
  · rintro ⟨z, ⟨g, l, x, hgl, hx, rfl⟩, rfl⟩
    -- the point on the side `k` of `f` glued to `x`
    have hxs := eq_sideAt x.2 hx
    have hu0 := idealTriangle_nonneg x.2 (l + 1)
    have hu1 := idealTriangle_lt_one x.2 (l + 1)
    have hupos : 0 < (x : Fin 3 → ℝ) (l + 1) := idealTriangle_pos_of_side x.2 hx |>.2
    by_cases he : (g, l) = (f, k)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      refine ⟨(x : Fin 3 → ℝ) (l + 1), ⟨hupos, hu1⟩, ?_⟩
      dsimp only
      rw [T.markedFace_of_mem g (planeSide_mem l ⟨hupos, hu1⟩)]
      exact congrArg (fun y => (T.faceMap g y : M.carrier))
        (Subtype.ext ((planeToTriangle_planeSide l _).trans hxs.symm))
    · have ht : (1 - (x : Fin 3 → ℝ) (l + 1)) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith, by linarith⟩
      refine ⟨1 - (x : Fin 3 → ℝ) (l + 1), ht, ?_⟩
      dsimp only
      rw [T.markedFace_of_mem f (planeSide_mem k ht)]
      refine congrArg Subtype.val (T.faceMap_eq_faceMap_iff.2 (Or.inr ?_)).symm
      refine ⟨l, k, he, hgl, hx, ?_, ?_, ?_⟩
      · show planeToTriangle (planeSide k _) (k + 2) = 0
        rw [planeToTriangle_planeSide, sideAt_add_two]
      · show planeToTriangle (planeSide k _) k = _
        rw [planeToTriangle_planeSide, sideAt_self]
        ring
      · show planeToTriangle (planeSide k _) (k + 1) = _
        rw [planeToTriangle_planeSide, sideAt_add_one, hxs, sideAt_self, sideAt_add_one]

/-- The side `k` of a face is run through injectively. -/
theorem injOn_markedFace_side (f : F) (k : Fin 3) :
    InjOn (T.markedFace f) (Canon.stdTriangleSide k) := by
  rw [← image_planeSide]
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
  rw [T.markedFace_of_mem f (planeSide_mem k hs), T.markedFace_of_mem f (planeSide_mem k ht)] at h
  rcases T.faceMap_eq_faceMap_iff.1 (Subtype.val_injective h) with
    ⟨-, h⟩ | ⟨i, j, hne, -, hi, hj, -⟩
  · have h' : planeToTriangle (planeSide k s) = planeToTriangle (planeSide k t) :=
      congrArg Subtype.val h
    rw [planeToTriangle_planeSide, planeToTriangle_planeSide] at h'
    have := congrFun h' (k + 1)
    rw [sideAt_add_one, sideAt_add_one] at this
    rw [this]
  · have hi' : i = k := side_unique (sideAt_mem k hs.1 hs.2)
      (by simpa [planeToTriangle_planeSide] using hi) (sideAt_add_two k s)
    have hj' : j = k := side_unique (sideAt_mem k ht.1 ht.2)
      (by simpa [planeToTriangle_planeSide] using hj) (sideAt_add_two k t)
    exact absurd (by rw [hi', hj']) hne

/-- Points in the interior of a face come from that point alone. -/
theorem eq_of_markedFace_eq {f g : F} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Canon.stdTriangleInterior) (hq : planeToTriangle q ∈ idealTriangle)
    (h : T.markedFace f p = T.markedFace g q) : f = g ∧ p = q := by
  rw [mem_stdTriangleInterior_iff] at hp
  rw [T.markedFace_of_mem f (planeToTriangle_mem_of_pos hp), T.markedFace_of_mem g hq] at h
  rcases T.faceMap_eq_faceMap_iff.1 (Subtype.val_injective h) with
    h | ⟨i, j, -, -, hi, -⟩
  · refine ⟨h.1, ?_⟩
    have h' : planeToTriangle p = planeToTriangle q := congrArg Subtype.val h.2
    ext i
    fin_cases i
    · simpa [planeToTriangle_apply_one] using congrFun h' 1
    · simpa [planeToTriangle_apply_two] using congrFun h' 2
  · exact absurd hi (hp (i + 2)).ne'

/-- The face map in the plane is smooth and positive on the open triangle. -/
theorem markedFace_interior {o' : Manifold.Orientation (𝓡∂ 2) M.punctured}
    (ho : o'.Preserves (Manifold.Orientation.ofOther M.orientation) Subtype.val)
    (hs : T.IsSmooth (𝓡∂ 2) o') (f : F) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (T.markedFace f)
        Canon.stdTriangleInterior ∧
      (∀ z ∈ Canon.stdTriangleInterior, Canon.MarkedSurface.IsPositiveFrame (T.markedFace f z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.markedFace f) z
          (EuclideanSpace.single 0 (1 : ℝ)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.markedFace f) z
          (EuclideanSpace.single 1 (1 : ℝ)))) ∧
      ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t => T.markedFace f (planeSide k t)) (Ioo 0 1) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1,
          mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => T.markedFace f (planeSide k t)) t (1 : ℝ) ≠ 0 := by
  obtain ⟨_, hg'⟩ := hs
  obtain ⟨g, hgeq, hgs, hgb⟩ := hg' f
  have hint : Canon.stdTriangleInterior ⊆ planeToTriangle ⁻¹' idealTriangle := fun z hz =>
    planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hz)
  have hopen : IsOpen Canon.stdTriangleInterior := by
    rw [show Canon.stdTriangleInterior = {p | ∀ i, 0 < planeToTriangle p i} from
      Set.ext fun _ => mem_stdTriangleInterior_iff]
    exact isOpen_planeToTriangle_pos
  have heq : EqOn (T.markedFace f) (Subtype.val ∘ g) (planeToTriangle ⁻¹' idealTriangle) :=
    fun z hz => by
      show T.markedFace f z = (g z : M.carrier)
      rw [T.markedFace_of_mem f hz, hgeq z hz]
  have hval : ∀ x : M.punctured, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2)
      (Subtype.val : M.punctured → M.carrier) x :=
    fun x => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hbij : ∀ x : M.punctured, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2)
      (Subtype.val : M.punctured → M.carrier) x) :=
    fun x => Canon.ManifoldOrientation.bijective_differential_val (I := 𝓡∂ 2) M.punctured x
  refine ⟨((contMDiff_subtype_val.comp_contMDiffOn (hgs.mono hint)).congr
    (heq.mono hint)), fun z hz => ?_, fun k => ?_⟩
  · obtain ⟨b, hb, hbo⟩ := hgb z (hint hz)
    have hnhds : planeToTriangle ⁻¹' idealTriangle ∈ 𝓝 z :=
      Filter.mem_of_superset (hopen.mem_nhds hz) hint
    have hgd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g z :=
      ((hgs z (hint hz)).contMDiffAt hnhds).mdifferentiableAt (by simp)
    have hev : T.markedFace f =ᶠ[𝓝 z] Subtype.val ∘ g := Filter.eventually_of_mem hnhds heq
    have hd : ∀ v, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.markedFace f) z v =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : M.punctured → M.carrier) (g z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g z v) := fun v => by
      rw [hev.mfderiv_eq, mfderiv_comp z (hval _) hgd]
      rfl
    have hpres := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 ho (g z)
    have hfr : Canon.IsPositiveFrame (o'.toFun (g z))
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)) :=
      (Canon.isPositiveFrame_basis_iff _ _).2 hbo.symm
    obtain ⟨_, hiff⟩ := hpres
    have := (hiff _).1 hfr
    unfold Canon.MarkedSurface.IsPositiveFrame
    rw [T.markedFace_of_mem f (hint hz), ← hgeq z (hint hz)]
    refine (congrArg (Canon.IsPositiveFrame _) (funext fun i => ?_)).mp this
    have key : ∀ j : Fin 2,
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : M.punctured → M.carrier) (g z) (b j) =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.markedFace f) z
            (EuclideanSpace.single j (1 : ℝ)) := fun j => by
      rw [hb, mfderivWithin_of_mem_nhds hnhds]
      exact (hd _).symm
    obtain ⟨j, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective i
    fin_cases j <;> simp [Canon.frameMap, Canon.differential] <;> exact key _
  · have hside : ∀ t ∈ Ioo (0 : ℝ) 1,
        planeSide k t ∈ planeToTriangle ⁻¹' idealTriangle := fun t ht => planeSide_mem k ht
    have hlin : ∀ t : ℝ, HasDerivAt (planeSide k)
        (Canon.stdTriangleVertex (k + 1) - Canon.stdTriangleVertex k) t := fun t => by
      have := (((hasDerivAt_id t).const_sub 1).smul_const (Canon.stdTriangleVertex k)).add
        ((hasDerivAt_id t).smul_const (Canon.stdTriangleVertex (k + 1)))
      have he : (planeSide k) = ((fun y => (1 - id y) • Canon.stdTriangleVertex k) +
          fun y => id y • Canon.stdTriangleVertex (k + 1)) := rfl
      rw [he]
      simpa [sub_eq_neg_add] using this
    have hside' : ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (planeSide k) :=
      (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)).contMDiff
    refine ⟨(contMDiff_subtype_val.comp_contMDiffOn (hgs.comp hside'.contMDiffOn hside)).congr
      fun t ht => heq (hside t ht), fun t ht => ?_⟩
    obtain ⟨b, hb, -⟩ := hgb _ (hside t ht)
    have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hev : (fun t => T.markedFace f (planeSide k t)) =ᶠ[𝓝 t]
        Subtype.val ∘ g ∘ planeSide k :=
      Filter.eventually_of_mem hnhds fun s hs => heq (hside s hs)
    have hgd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
        (planeToTriangle ⁻¹' idealTriangle) (planeSide k t) :=
      (hgs _ (hside t ht)).mdifferentiableWithinAt (by simp)
    have hc := hgd.hasMFDerivWithinAt.comp t
      ((hlin t).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := Ioo (0 : ℝ) 1)) hside
    have hc' := hc.hasMFDerivAt hnhds
    have hcd := ((hval _).hasMFDerivAt.comp t hc')
    rw [hev.mfderiv_eq, hcd.mfderiv]
    intro h0
    have h1 := (hbij (g (planeSide k t))).injective (h0.trans (map_zero _).symm)
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
        (planeToTriangle ⁻¹' idealTriangle) (planeSide k t)
    have hinj : Injective D := by
      have hli : LinearIndependent ℝ fun i : Fin 2 => D (EuclideanSpace.single i 1) :=
        (funext hb : (⇑b) = _) ▸ b.linearIndependent
      refine LinearMap.ker_eq_bot.1 (?_ : LinearMap.ker D.toLinearMap = ⊥)
      refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
      have h2 := Fintype.linearIndependent_iff.1 hli ![v 0, v 1] (by
        rw [← hv]
        conv_rhs => rw [show v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1
          from by ext i; fin_cases i <;> simp]
        simp [Fin.sum_univ_two])
      ext i
      fin_cases i
      · simpa using h2 0
      · simpa using h2 1
    refine planeSide_injective k |>.ne (zero_ne_one (α := ℝ)) ?_
    have h2 := hinj (a₁ := Canon.stdTriangleVertex (k + 1) - Canon.stdTriangleVertex k) (a₂ := 0)
      (by
        rw [map_zero]
        change D ((1 : ℝ) • (Canon.stdTriangleVertex (k + 1) - Canon.stdTriangleVertex k)) = 0
          at h1
        rwa [one_smul] at h1)
    simp [planeSide, sub_eq_zero.1 h2]

/-- The edge `e` run through along one of its sides. -/
theorem exists_idealArc {o' : Manifold.Orientation (𝓡∂ 2) M.punctured}
    (ho : o'.Preserves (Manifold.Orientation.ofOther M.orientation) Subtype.val)
    (hs : T.IsSmooth (𝓡∂ 2) o') (f : F) (k : Fin 3) :
    ∃ a : Canon.IdealArc M, a.inner = Subtype.val '' T.edgeSet (T.side f k) ∧
      a.toFun = fun t => T.markedFace f (planeSide k t) := by
  obtain ⟨hsm, himm⟩ := (T.markedFace_interior ho hs f).2.2 k
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, planeSide k t ∈ Canon.stdTriangle := fun t ht => by
    rw [mem_stdTriangle_iff]
    intro i
    rw [planeToTriangle_planeSide]
    unfold sideAt
    split_ifs <;> linarith [ht.1, ht.2]
  have h0 : planeSide k 0 = Canon.stdTriangleVertex k := by simp [planeSide]
  have h1 : planeSide k 1 = Canon.stdTriangleVertex (k + 1) := by simp [planeSide]
  have him : (fun t => T.markedFace f (planeSide k t)) '' Ioo 0 1 =
      Subtype.val '' T.edgeSet (T.side f k) := by
    rw [← image_image (T.markedFace f), image_planeSide, T.markedFace_image_side]
  refine ⟨{
    toFun := fun t => T.markedFace f (planeSide k t)
    continuousOn := (T.continuousOn_markedFace f).comp
      ((show Continuous (planeSide k) by unfold planeSide; fun_prop).continuousOn) hmem
    zero_mem := by
      show T.markedFace f (planeSide k 0) ∈ M.marked
      rw [h0, T.markedFace_vertex]; exact T.markedCorner_mem _
    one_mem := by
      show T.markedFace f (planeSide k 1) ∈ M.marked
      rw [h1, T.markedFace_vertex]; exact T.markedCorner_mem _
    injOn := (T.injOn_markedFace_side f k).comp (planeSide_injective k).injOn
      fun t ht => image_planeSide k ▸ mem_image_of_mem _ ht
    notMem_marked := fun t ht => by
      rw [T.markedFace_of_mem f (planeSide_mem k ht)]
      exact (T.faceMap f ⟨_, planeSide_mem k ht⟩).2
    contMDiffOn := hsm
    immersion := himm
    interior_or_boundary := ?_ }, him, rfl⟩
  have hall : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x ∈ T.edgeSet (T.side f k),
      T.markedFace f (planeSide k t) = x := fun t ht => by
    obtain ⟨x, hx, hxe⟩ := him.subset (mem_image_of_mem _ ht)
    exact ⟨x, hx, hxe.symm⟩
  by_cases hbd : T.IsBoundaryEdge (T.side f k)
  · refine Or.inr fun t ht => ?_
    obtain ⟨x, hx, hxe⟩ := hall t ht
    show T.markedFace f (planeSide k t) ∈ M.boundary
    rw [hxe]
    exact (T.coe_mem_boundary_iff x).2 ⟨_, hbd, hx⟩
  · refine Or.inl fun t ht => ?_
    obtain ⟨x, hx, hxe⟩ := hall t ht
    show T.markedFace f (planeSide k t) ∈ M.interior
    rw [hxe]
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    obtain ⟨e, he, hxe'⟩ := (T.coe_mem_boundary_iff x).1 hb
    have hne : e ≠ T.side f k := fun h => hbd (h ▸ he)
    exact Set.disjoint_left.1 (T.edgeSet_disjoint hne) hxe' hx

/-- The number of sides on an edge. -/
theorem ncard_sides (e : E) :
    (T.IsBoundaryEdge e → {p : F × Fin 3 | T.side p.1 p.2 = e}.ncard = 1) ∧
      (¬T.IsBoundaryEdge e → {p : F × Fin 3 | T.side p.1 p.2 = e}.ncard = 2) := by
  obtain ⟨f, k, hfk⟩ := T.side_surjective e
  constructor
  · rintro ⟨p, hp, huniq⟩
    exact Set.ncard_eq_one.2 ⟨p, Set.ext fun q => ⟨fun hq => huniq q hq, fun hq => hq ▸ hp⟩⟩
  · intro hb
    obtain ⟨q, hq, hne⟩ : ∃ q : F × Fin 3, T.side q.1 q.2 = e ∧ q ≠ (f, k) := by
      by_contra! h
      exact hb ⟨(f, k), hfk, fun q hq => h q hq⟩
    refine Set.ncard_eq_two.2 ⟨q, (f, k), hne, Set.ext fun r => ⟨fun hr => ?_, ?_⟩⟩
    · rcases T.side_le_two r q (f, k) (hr.trans hq.symm) (hq.trans hfk.symm) with h | h | h
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr h
    · rintro (rfl | rfl)
      exacts [hq, hfk]

/-- A smooth positively oriented triangulation of the complement of the marked points is a
triangulation of the marked surface with the same labels of the sides and the characteristic
maps `markedFace`. -/
theorem exists_other [Fintype F] [Fintype E] {o' : Manifold.Orientation (𝓡∂ 2) M.punctured}
    (ho : o'.Preserves (Manifold.Orientation.ofOther M.orientation) Subtype.val)
    (hs : T.IsSmooth (𝓡∂ 2) o') :
    ∃ (T' : Canon.IdealTriangulation M) (eE : Fin T'.numEdges ≃ E) (eF : Fin T'.numFaces ≃ F),
      (∀ f k, eE (T'.side f k) = T.side (eF f) k) ∧ (∀ f, T'.face f = T.markedFace (eF f)) ∧
      ∀ i, (T'.edge i).inner = Subtype.val '' T.edgeSet (eE i) := by
  classical
  let eE : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let eF : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  have harc : ∀ i, ∃ a : Canon.IdealArc M, a.inner = Subtype.val '' T.edgeSet (eE i) := fun i => by
    obtain ⟨f, k, hfk⟩ := T.side_surjective (eE i)
    obtain ⟨a, ha, -⟩ := T.exists_idealArc ho hs f k
    exact ⟨a, hfk ▸ ha⟩
  choose a ha using harc
  have hface : ∀ (f : F) {z}, z ∈ Canon.stdTriangleInterior →
      ∃ x : idealTriangle, T.markedFace f z = (T.faceMap f x : M.carrier) ∧
        ∀ i, 0 < (x : Fin 3 → ℝ) i := fun f z hz =>
    ⟨⟨_, planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hz)⟩,
      T.markedFace_of_mem f _, mem_stdTriangleInterior_iff.1 hz⟩
  have hcard : ∀ i, {p : Fin (Fintype.card F) × Fin 3 | eE.symm (T.side (eF p.1) p.2) = i}.ncard =
      {p : F × Fin 3 | T.side p.1 p.2 = eE i}.ncard := fun i => by
    rw [← Set.ncard_image_of_injective _ ((eF.prodCongr (Equiv.refl (Fin 3))).injective)]
    congr 1
    ext ⟨f, k⟩
    simp [Equiv.symm_apply_eq, Prod.ext_iff]
    exact ⟨fun ⟨f', h, h'⟩ => h' ▸ h, fun h => ⟨eF.symm f, by simp [h], eF.apply_symm_apply f⟩⟩
  have hbd : ∀ i, ((a i).IsBoundary → T.IsBoundaryEdge (eE i)) ∧
      ((a i).IsInterior → ¬T.IsBoundaryEdge (eE i)) := fun i => by
    refine ⟨fun h => (T.forall_coe_mem_boundary_iff _).1 fun x hx =>
      h ((ha i).symm ▸ mem_image_of_mem _ hx), fun h hb => ?_⟩
    obtain ⟨x, hx⟩ := T.edgeSet_nonempty (eE i)
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h ((ha i).symm ▸ mem_image_of_mem _ hx)) ((T.forall_coe_mem_boundary_iff _).2 hb x hx)
  refine ⟨{
    numEdges := Fintype.card E
    numFaces := Fintype.card F
    edge := a
    side := fun f k => eE.symm (T.side (eF f) k)
    face := fun f => T.markedFace (eF f)
    face_continuousOn := fun f => T.continuousOn_markedFace _
    face_injOn := fun f z hz w hw h => (T.eq_of_markedFace_eq hz
      (planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hw)) h).2
    face_contMDiffOn := fun f => (T.markedFace_interior ho hs _).1
    face_positive := fun f => (T.markedFace_interior ho hs _).2.1
    face_side := fun f k => by
      show BijOn _ _ (a (eE.symm (T.side (eF f) k))).inner
      rw [ha, eE.apply_symm_apply, ← T.markedFace_image_side]
      exact (T.injOn_markedFace_side (eF f) k).bijOn_image
    notMem_marked := fun f z hz => by
      obtain ⟨x, hx, -⟩ := hface (eF f) hz
      rw [hx]
      exact (T.faceMap _ x).2
    edge_disjoint := fun i j hij => by
      show Disjoint (a i).inner (a j).inner
      rw [ha, ha]
      exact (T.edgeSet_disjoint (eE.injective.ne hij)).image Subtype.val_injective.injOn
        (subset_univ _) (subset_univ _)
    face_disjoint := fun f g hfg => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact hfg (eF.injective (T.eq_of_markedFace_eq hz
        (planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hw)) h.symm).1)
    edge_face_disjoint := fun i f => by
      refine Set.disjoint_left.2 ?_
      rw [ha]
      rintro _ ⟨_, ⟨g, k, x, -, hx0, rfl⟩, rfl⟩ ⟨z, hz, h⟩
      obtain ⟨y, hy, hypos⟩ := hface (eF f) hz
      rw [hy] at h
      rcases T.faceMap_eq_faceMap_iff.1 (Subtype.val_injective h) with
        ⟨-, rfl⟩ | ⟨l, m, -, -, hl, -⟩
      · exact (hypos _).ne' hx0
      · exact (hypos _).ne' hl
    cover := fun x => by
      by_cases hx : x ∈ M.marked
      · exact Or.inl hx
      obtain ⟨f, y, hy⟩ := T.exists_faceMap_eq ⟨x, hx⟩
      by_cases hpos : ∀ i, 0 < (y : Fin 3 → ℝ) i
      · refine Or.inr (Or.inr ⟨eF.symm f, ?_⟩)
        let p : EuclideanSpace ℝ (Fin 2) := !₂[(y : Fin 3 → ℝ) 1, (y : Fin 3 → ℝ) 2]
        have hp : planeToTriangle p = y := by
          funext i
          have := idealTriangle_sum y.2 0
          fin_cases i <;> simp [p, planeToTriangle] at this ⊢
          linarith
        refine ⟨p, mem_stdTriangleInterior_iff.2 (hp ▸ hpos), ?_⟩
        rw [eF.apply_symm_apply, T.markedFace_of_mem f (hp ▸ y.2),
          show (⟨planeToTriangle p, hp ▸ y.2⟩ : idealTriangle) = y from Subtype.ext hp, hy]
      · push Not at hpos
        obtain ⟨i, hi⟩ := hpos
        obtain ⟨k, hk⟩ := exists_side_of_eq_zero (le_antisymm hi (idealTriangle_nonneg y.2 i))
        refine Or.inr (Or.inl ⟨eE.symm (T.side f k), ?_⟩)
        rw [ha, eE.apply_symm_apply]
        exact ⟨⟨x, hx⟩, ⟨f, k, y, rfl, hk, hy⟩, rfl⟩
    ncard_boundary := fun i h => (hcard i).trans ((T.ncard_sides _).1 ((hbd i).1 h))
    ncard_interior := fun i h => (hcard i).trans ((T.ncard_sides _).2 ((hbd i).2 h)) },
    eE, eF, fun f k => eE.apply_symm_apply _, fun f => rfl, ha⟩

end IdealTriangulation

end Surface
