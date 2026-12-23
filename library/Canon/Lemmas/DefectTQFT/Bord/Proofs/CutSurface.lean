/-
Labelled surfaces cut open.
-/
import Canon.Bridge.Proofs.DefectTQFT.RTDefect.FullSubdivision
import Canon.Lemmas.DefectTQFT.Bord.Proofs.CutManifold
import Canon.Lemmas.DefectTQFT.SmoothBord.OrientedCharts
import Canon.Lemmas.PL.CutOpen.Proofs.Surface
import Canon.Lemmas.Surface.PiecewiseIsotopy.Proofs.Relative
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.SurfaceComplex

/-!
# Labelled surfaces cut open

Let `R` be an open set of simplices of a labelled complex whose realisation is a surface.  The
surface cut open along the other simplices is a surface with boundary, and its boundary lies over
these.

## Main results

* `DefectTQFT.StratifiedComplex.isSurface_triangles`: the triangles of a complex.
* `DefectTQFT.StratifiedComplex.notMem_boundary_chainComplex`,
  `DefectTQFT.StratifiedComplex.mem_boundary_chainComplex`: the boundary.
-/

open Set Topology Geometry PL Canon Canon.TriangleSurface NormalSurfaces.Conjugacy

universe u

noncomputable section

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}

variable (P) in
/-- The triangles of a complex. -/
def triangles : Finset (Finset ℕ) := P.finite_faces.toFinset.filter fun s => s.card = 3

theorem mem_triangles {t : Finset ℕ} : t ∈ P.triangles ↔ t ∈ P.faces ∧ t.card = 3 := by
  rw [triangles, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

/-- The triangles of a surface. -/
theorem isSurface_triangles (hP : TopManifold.IsTopologicalManifold 2 P.Space) :
    IsSurface P.triangles ∧ ∀ s ∈ P.faces, ∃ t ∈ P.triangles, s ⊆ t := by
  classical
  have hinj : InjOn P.coords P.realisation.space := space_realisation P ▸ injOn_coords
  let K := P.realisation.imageOfInjOn P.coords hinj
  have hK : K.faces.Finite := (finite_faces_realisation P).image _
  have hsp : K.space = P.coords '' P.points := by
    rw [SimplicialComplex.space_imageOfInjOn, space_realisation]
  let f (x : P.Space) : K.space := ⟨P.coords x.1, hsp ▸ mem_image_of_mem _ x.2⟩
  have hf : Continuous f := Continuous.subtype_mk
    (continuous_pi fun v => (continuous_apply v.1).comp continuous_subtype_val) _
  have hf' : Function.Bijective f := ⟨fun x y h => Subtype.ext (injOn_coords x.2 y.2
    (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, hxy⟩ := hsp.subset y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hM := hP.of_homeomorph (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf') hf)
  let r (v : ℕ) : P.vertexFinset → ℝ := P.coords (Pi.single v 1)
  have hr : InjOn r P.vertexFinset := fun v hv w hw h => by
    have := congrFun h ⟨v, hv⟩
    by_contra hvw
    simp [r, coords, LinearMap.funLeft, hvw] at this
  have hmem (u : Finset (P.vertexFinset → ℝ)) :
      u ∈ K.faces ↔ ∃ s ∈ P.faces, s.image r = u := by
    rw [SimplicialComplex.mem_faces_imageOfInjOn]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, hs, rfl⟩ := mem_faces_realisation.1 ht
      exact ⟨s, hs, by rw [Finset.image_image]; rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, mem_faces_realisation.2 ⟨s, hs, rfl⟩, by rw [Finset.image_image]; rfl⟩
  have hrs {s : Finset ℕ} (hs : s ∈ P.faces) : InjOn r s := hr.mono (P.subset_vertexFinset hs)
  have htop : topFaces hK 2 = P.triangles.image (Finset.image r) := by
    ext u
    rw [mem_topFaces, hmem, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, h3⟩
      exact ⟨s, mem_triangles.2 ⟨hs, by rwa [Finset.card_image_of_injOn (hrs hs)] at h3⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs, h3⟩ := mem_triangles.1 hs
      exact ⟨⟨s, hs, rfl⟩, by rwa [Finset.card_image_of_injOn (hrs hs)]⟩
  constructor
  · rw [← Published2.Links.TriangleSurface.isSurface_image_iff (f := r), ← htop]
    · refine ⟨fun _ ht => ((mem_topFaces _).1 ht).2, fun _ he => degree_le_two _ hM subset_rfl he,
        fun _ s hs hvs t ht hvt => Relation.ReflTransGen.mono (fun _ _ h =>
          ⟨(Finset.mem_filter.1 h.1).1, (Finset.mem_filter.1 h.2.1).1, h.2.2.imp fun _ he =>
            ⟨mem_edges.2 ⟨(mem_edges.1 he.1).1, (mem_edges.1 he.1).2.imp fun _ ht =>
              ⟨(Finset.mem_filter.1 ht.1).1, ht.2⟩⟩, he.2⟩⟩) s t
          (reflTransGen_adj_star hK hM hs hvs ht hvt)⟩
    · refine hr.mono fun v hv => ?_
      obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
      exact P.subset_vertexFinset (mem_triangles.1 ht).1 hvt
  · intro s hs
    obtain ⟨u, hu, hsu⟩ := exists_triangle_superset hK hM ((hmem _).2 ⟨s, hs, rfl⟩)
    rw [htop] at hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    refine ⟨t, ht, fun v hv => ?_⟩
    obtain ⟨w, hw, h⟩ := Finset.mem_image.1 (hsu (Finset.mem_image_of_mem r hv))
    rwa [← hr (P.subset_vertexFinset (mem_triangles.1 ht).1 hw) (P.subset_vertexFinset hs hv) h]

variable {R : Set (Finset ℕ)}

/-- An upward closed set of simplices. -/
theorem isOpenPart_triangles (hP : TopManifold.IsTopologicalManifold 2 P.Space) (hR : R ⊆ P.faces)
    (hup : ∀ s ∈ R, ∀ t ∈ P.faces, s ⊆ t → t ∈ R) : IsOpenPart P.triangles R where
  nonempty_and s hs := ⟨P.nonempty_of_mem_faces (hR hs), (isSurface_triangles hP).2 s (hR hs)⟩
  mem_of_subset s hs _ ht u hut hsu := hup s hs u (P.isSome_of_subset (mem_triangles.1 ht).1 hut
    ((P.nonempty_of_mem_faces (hR hs)).mono hsu)) hsu

variable [Fintype (Side R)] [DecidableEq (Side R)]

/-- The points over `R` do not lie on the boundary. -/
theorem notMem_boundary_chainComplex (hP : TopManifold.IsTopologicalManifold 2 P.Space)
    (hR : R ⊆ P.faces) (hup : ∀ s ∈ R, ∀ t ∈ P.faces, s ⊆ t → t ∈ R) {y : cutSpace R}
    (hy : P.support (uncut hR y).1 ∈ R)
    (hint : ∃ e : OpenPartialHomeomorph P.Space (EuclideanSpace ℝ (Fin 2)), uncut hR y ∈ e.source) :
    y.1 ∉ ((chainComplex (Side R)).boundary 2).space := by
  have hT := isOpenPart_triangles hP hR hup
  have hcut := isCutOpen_uncut hR
  set U : Set P.Space := {x | P.support x.1 ∈ R}
  have hU : IsOpen U := isOpen_iff_eventually.2 fun x hx =>
    (eventually_support_subset x).mono fun z hz => hup _ hx _ z.2.2.2.1 hz
  have hU' := hcut.isProperMap.restrictPreimage U
  -- the part over `R` is a part of the surface
  let s := (isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hU'.continuous, hU'.isClosedMap,
    (hcut.bijOn.bijective : _)⟩ : IsHomeomorph (U.restrictPreimage (uncut hR))).homeomorph
  obtain ⟨e, he⟩ := hint
  let x : U := ⟨uncut hR y, hy⟩
  have hsx : s ⟨y, hy⟩ = x := rfl
  -- a disc round the point
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((e.isOpen_inter_preimage_symm hU).mem_nhds
      ⟨e.map_source he, by rwa [mem_preimage, e.left_inv he]⟩)
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hι (u : Metric.closedBall (0 : ℂ) 1) : e x + r • ι u ∈ Metric.closedBall (e x) r := by
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, ι.norm_map, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 u.2)
  let δ (u : Metric.closedBall (0 : ℂ) 1) : cutSpace R :=
    (s.symm ⟨e.symm (e x + r • ι u), (hrU (hι u)).2⟩).1
  have hδ : Continuous δ := by
    refine continuous_subtype_val.comp (s.symm.continuous.comp (Continuous.subtype_mk ?_ _))
    exact e.continuousOn_symm.comp_continuous (by fun_prop) fun u => (hrU (hι u)).1
  have hδi : Function.Injective δ := fun u v h => by
    have h1 := congrArg Subtype.val (s.symm.injective (Subtype.ext h))
    have h2 := add_left_cancel (e.symm.injOn (hrU (hι u)).1 (hrU (hι v)).1 h1)
    exact Subtype.ext (ι.injective (smul_right_injective _ hr.ne' h2))
  let o : Metric.closedBall (0 : ℂ) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hδo : δ o = y := by
    have : (⟨e.symm (e x + r • ι o), (hrU (hι o)).2⟩ : U) = x :=
      Subtype.ext (by simp [o, x, e.left_inv he])
    show (s.symm _).1 = y
    rw [this, ← hsx, s.symm_apply_apply]
  have hsp : cutSpace R ⊆ (chainComplex (Side R)).space := space_chainComplex_side.ge
  have hM : TopManifold.IsTopologicalManifold 2 (chainComplex (Side R)).space := by
    convert hT.isTopologicalManifold (isSurface_triangles hP).1
  exact (Surface.notMem_boundary_iff (finite_faces_chainComplex _) hM
    (x := inclusion hsp y)).2 ⟨⟨inclusion hsp ∘ δ, (continuous_inclusion hsp).comp hδ⟩,
      (inclusion_injective hsp).comp hδi, o, by simp [o], congrArg (inclusion hsp) hδo⟩

/-- The points outside `R` lie on the boundary, as far as no vertex is alone there. -/
theorem mem_boundary_chainComplex (hP : TopManifold.IsTopologicalManifold 2 P.Space)
    (hR : R ⊆ P.faces) (hup : ∀ s ∈ R, ∀ t ∈ P.faces, s ⊆ t → t ∈ R)
    (hRe : ∀ s ∈ P.faces, s ∉ R → ∃ t ∈ P.faces, t ∉ R ∧ s ⊆ t ∧ 2 ≤ t.card) {y : cutSpace R}
    (hy : P.support (uncut hR y).1 ∉ R) : y.1 ∈ ((chainComplex (Side R)).boundary 2).space := by
  have hT := isOpenPart_triangles hP hR hup
  have hS := isSurface_triangles hP
  have key {a b : Side R} (ha : PL.IsTop y.1 a) (hab : a ≤ b) (hb : b.face ∉ R)
      (h2 : b.face.card = 2) : y.1 ∈ ((chainComplex (Side R)).boundary 2).space := by
    convert hT.mem_boundary hS.1.card_eq y.2 ha hab hb h2
  obtain ⟨a, ha⟩ := exists_isTop y.2
  rw [support_uncut hR ha] at hy
  obtain ⟨d, had, hd⟩ := hT.exists_ge a
  have h3 : a.face.card ≠ 3 := fun h => hy (hT.face_mem hS.1.card_eq h).2
  have h4 := (Finset.card_le_card had.1).trans_eq (hS.1.card_eq _ hd)
  have h1 := a.face_nonempty.card_pos
  obtain h2 | h1 : a.face.card = 2 ∨ a.face.card = 1 := by omega
  · exact key ha le_rfl hy h2
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
    obtain ⟨t, ht, htR, hvt, ht2⟩ := hRe a.face (P.isSome_of_subset (mem_triangles.1 hd).1 had.1
      a.face_nonempty) hy
    obtain ⟨e, hve, het, he2⟩ := Finset.exists_subsuperset_card_eq hvt (by omega) ht2
    obtain ⟨u, hu, htu⟩ := hS.2 t ht
    obtain ⟨b, hab, hb, hb2⟩ := hT.exists_edge_ge hS.1 hv (mem_edges.2 ⟨he2, u, hu, het.trans htu⟩)
      (hve (hv ▸ Finset.mem_singleton_self v)) fun heR => htR (hup e heR t ht het)
    exact key ha hab hb hb2

end DefectTQFT.StratifiedComplex
