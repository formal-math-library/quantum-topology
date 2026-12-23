/-
The points of finitely many thickened discs and sphere tubes.
-/
import Canon.Lemmas.DiscEmbedding.Dual.DualPosition
import Canon.Lemmas.DiscEmbedding.Dual.GenericImplant
import Canon.Lemmas.DiscEmbedding.Framing.Boundary
import Canon.Lemmas.DiscEmbedding.GeneralData
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The points of a family of discs and spheres

The points of finitely many thickened discs and sphere tubes form one space.  The closed discs and
the spheres are compact in it, the rims are embedded and meet nothing else, and the open discs and
the spheres are covered by finitely many charts.  So transverse double points are finitely many.

## Main definitions and results

* `DiscEmbedding.FamilyPoint`, `DiscEmbedding.familyPoints`, `DiscEmbedding.familyPlanes`: the
  points, their images and their tangent planes.
* `DiscEmbedding.IsTubeFamily f F g G`: thickened discs with embedded disjoint rims and sphere
  tubes, with their cores.
* `DiscEmbedding.familyPiece`: the charts of the open discs and the spheres.
* `DiscEmbedding.IsTubeFamily.eventually_eq_or_eq`: transverse double pairs are isolated.
* `DiscEmbedding.finite_doublePairs_disc`, `DiscEmbedding.finite_doublePairs_sphere`: so there
  are finitely many of them.
-/

open Set Function Filter Metric Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {ι κ : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The points of the discs and of the spheres. -/
abbrev FamilyPoint (ι κ : Type*) := (Σ _ : ι, Plane) ⊕ (Σ _ : κ, TwoSphere)

/-- A point of a disc of the family. -/
def discPoint (i : ι) (x : Plane) : FamilyPoint ι κ := Sum.inl ⟨i, x⟩

/-- A point of a sphere of the family. -/
def spherePoint (j : κ) (x : TwoSphere) : FamilyPoint ι κ := Sum.inr ⟨j, x⟩

/-- The images of the points. -/
def familyPoints (f : ι → Plane → M) (g : κ → TwoSphere → M) : FamilyPoint ι κ → M :=
  Sum.elim (fun z => f z.1 z.2) (fun z => g z.1 z.2)

/-- The tangent planes at the points. -/
def familyPlanes (f : ι → Plane → M) (g : κ → TwoSphere → M) :
    FamilyPoint ι κ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Sum.elim (fun z => corePlane (f z.1) z.2) (fun z => corePlane (g z.1) z.2)

/-- The points of the closed discs and of the spheres. -/
def closedPoints (ι κ : Type*) : Set (FamilyPoint ι κ) :=
  {u | Sum.elim (fun z => z.2 ∈ closedBall (0 : Plane) 1) (fun _ => True) u}

/-- The points of the open discs and of the spheres. -/
def openPoints (ι κ : Type*) : Set (FamilyPoint ι κ) :=
  {u | Sum.elim (fun z => z.2 ∈ ball (0 : Plane) 1) (fun _ => True) u}

/-- The open points are closed points. -/
theorem openPoints_subset : openPoints ι κ ⊆ closedPoints ι κ := by
  rintro (z | z) h
  · exact ball_subset_closedBall h
  · exact h

/-- The points of one disc form an open and closed part. -/
theorem isOpenEmbedding_discPoint (i : ι) :
    IsOpenEmbedding (discPoint i : Plane → FamilyPoint ι κ) :=
  IsOpenEmbedding.inl.comp IsOpenEmbedding.sigmaMk

/-- The points of one disc form a closed part. -/
theorem isClosedEmbedding_discPoint (i : ι) :
    IsClosedEmbedding (discPoint i : Plane → FamilyPoint ι κ) :=
  IsClosedEmbedding.inl.comp IsClosedEmbedding.sigmaMk

/-- The points of one sphere form an open part. -/
theorem isOpenEmbedding_spherePoint (j : κ) :
    IsOpenEmbedding (spherePoint j : TwoSphere → FamilyPoint ι κ) :=
  IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk

/-- The points of one sphere form a closed part. -/
theorem isClosedEmbedding_spherePoint (j : κ) :
    IsClosedEmbedding (spherePoint j : TwoSphere → FamilyPoint ι κ) :=
  IsClosedEmbedding.inr.comp IsClosedEmbedding.sigmaMk

/-- The closed discs and the spheres are compact. -/
theorem isCompact_closedPoints [Finite ι] [Finite κ] : IsCompact (closedPoints ι κ) := by
  have h : closedPoints ι κ = (⋃ i, discPoint i '' closedBall (0 : Plane) 1) ∪
      ⋃ j, range (spherePoint j) := by
    ext (⟨i, x⟩ | ⟨j, x⟩) <;> simp [closedPoints, discPoint, spherePoint]
  rw [h]
  exact (isCompact_iUnion fun i =>
    (isCompact_closedBall 0 1).image (isOpenEmbedding_discPoint i).continuous).union
    (isCompact_iUnion fun j => isCompact_range (isOpenEmbedding_spherePoint j).continuous)

/-- Thickened discs with embedded and pairwise disjoint rims, and sphere tubes with their cores. -/
structure IsTubeFamily (f : ι → Plane → M) (F : ι → Plane × Plane → M) (g : κ → TwoSphere → M)
    (G : κ → TwoSphere × Plane → M) : Prop where
  /-- The discs are thickened. -/
  disc : ∀ i, Manifold.IsNormalThickening (f i) (F i)
  /-- The spheres have immersed tubes. -/
  sphere : ∀ j, IsSphereTube (G j)
  /-- The cores of the sphere tubes. -/
  core : ∀ j x, G j (x, 0) = g j x
  /-- The rims are embedded and disjoint. -/
  rim : ∀ i, ∀ x ∈ Metric.sphere (0 : Plane) 1, ∀ i', ∀ x' ∈ Metric.sphere (0 : Plane) 1,
    f i x = f i' x' → i = i' ∧ x = x'

variable {f : ι → Plane → M} {F : ι → Plane × Plane → M} {g : κ → TwoSphere → M}
  {G : κ → TwoSphere × Plane → M}

/-- A thickened disc is an immersed tube over the closed disc. -/
theorem isTubeOn_of_isNormalThickening {f : Plane → M} {F : Plane × Plane → M}
    (h : Manifold.IsNormalThickening f F) : IsTubeOn (closedBall 0 1) f F :=
  ⟨h.contMDiffOn, h.bijective_mfderivWithin, h.apply_zero⟩

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- A sphere tube is an immersed tube over the sphere. -/
theorem isTubeOn_of_isSphereTube {g : TwoSphere → M} {G : TwoSphere × Plane → M}
    (h : IsSphereTube G) (hg : ∀ x, G (x, 0) = g x) : IsTubeOn univ g G := by
  refine ⟨h.contMDiff.contMDiffOn, fun x _ v => ?_, fun x _ => hg x⟩
  rw [univ_prod_univ, mfderivWithin_univ]
  exact h.bijective_mfderiv _

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- An immersed tube over the sphere whose points are interior is a sphere tube. -/
theorem isSphereTube_of_isTubeOn {g : TwoSphere → M} {G : TwoSphere × Plane → M}
    (h : IsTubeOn univ g G) (hint : ∀ p, G p ∈ (𝓡∂ 4).interior M) : IsSphereTube G := by
  refine ⟨?_, fun p => ?_, hint⟩
  · have := h.contMDiffOn
    rwa [univ_prod_univ, contMDiffOn_univ] at this
  · have := h.bijective p.1 (mem_univ _) p.2
    rwa [univ_prod_univ, mfderivWithin_univ] at this

/-- The images of the closed discs and of the spheres depend continuously on the point. -/
theorem IsTubeFamily.continuousOn (h : IsTubeFamily f F g G) :
    ContinuousOn (familyPoints f g) (closedPoints ι κ) := by
  have key : ∀ {X : Type} [TopologicalSpace X] {e : X → FamilyPoint ι κ} (_ : IsOpenEmbedding e)
      {x : X} (_ : ContinuousWithinAt (familyPoints f g ∘ e) (e ⁻¹' closedPoints ι κ) x),
      ContinuousWithinAt (familyPoints f g) (closedPoints ι κ) (e x) :=
    fun {X} _ {e} he {x} hx => by
      have hr : range e ∈ 𝓝 (e x) := he.isOpen_range.mem_nhds (mem_range_self x)
      rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hr),
        ← image_preimage_eq_inter_range, ← he.isEmbedding.map_nhdsWithin_eq, tendsto_map'_iff]
      exact hx
  rintro (⟨i, x⟩ | ⟨j, x⟩) hu
  · exact key (isOpenEmbedding_discPoint i)
      ((isTubeOn_of_isNormalThickening (h.disc i)).contMDiffOn_core.continuousOn x hu)
  · refine key (isOpenEmbedding_spherePoint j) ?_
    exact ((isTubeOn_of_isSphereTube (h.sphere j) (h.core j)).contMDiffOn_core.continuousOn x
      (mem_univ x)).mono (subset_univ _)

/-- A rim point meets no other point. -/
theorem IsTubeFamily.eq_of_notMem_openPoints (h : IsTubeFamily f F g G) {u v : FamilyPoint ι κ}
    (hu : u ∈ closedPoints ι κ) (hv : v ∈ closedPoints ι κ) (hu' : u ∉ openPoints ι κ)
    (huv : familyPoints f g u = familyPoints f g v) : u = v := by
  rcases u with ⟨i, x⟩ | ⟨j, x⟩
  · have hx : x ∈ Metric.sphere (0 : Plane) 1 :=
      mem_sphere.2 (le_antisymm (mem_closedBall.1 hu) (not_lt.1 fun hlt => hu' (mem_ball.2 hlt)))
    have hb : f i x ∈ (𝓡∂ 4).boundary M := by
      rw [← (h.disc i).apply_zero x hu]
      exact ((h.disc i).mem_boundary_iff x hu 0).2 hx
    rcases v with ⟨i', x'⟩ | ⟨j, y⟩
    · have hx' : x' ∈ Metric.sphere (0 : Plane) 1 := by
        refine ((h.disc i').mem_boundary_iff x' hv 0).1 ?_
        rw [(h.disc i').apply_zero x' hv]
        exact (show f i x = f i' x' from huv) ▸ hb
      obtain ⟨rfl, rfl⟩ := h.rim i x hx i' x' hx' huv
      rfl
    · refine absurd ((show f i x = g j y from huv) ▸ hb) fun hb' => ?_
      exact disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4))
        ((h.core j y) ▸ (h.sphere j).mem_interior (y, 0)) hb'
  · exact absurd trivial hu'

/-- Two points with one image are inside. -/
theorem IsTubeFamily.mem_openPoints (h : IsTubeFamily f F g G) {u v : FamilyPoint ι κ}
    (hu : u ∈ closedPoints ι κ) (hv : v ∈ closedPoints ι κ) (huv : u ≠ v)
    (heq : familyPoints f g u = familyPoints f g v) : u ∈ openPoints ι κ :=
  by_contra fun hu' => huv (h.eq_of_notMem_openPoints hu hv hu' heq)

/-- Near each point the images are distinct. -/
theorem IsTubeFamily.exists_injOn (h : IsTubeFamily f F g G)
    {u : FamilyPoint ι κ} (hu : u ∈ closedPoints ι κ) :
    ∃ U ∈ 𝓝 u, InjOn (familyPoints f g) (U ∩ closedPoints ι κ) := by
  rcases u with ⟨i, x⟩ | ⟨j, x⟩
  · obtain ⟨r, hr, hinj⟩ := exists_injOn_nhdsWithin (h.disc i) (p := (x, 0)) ⟨hu, mem_univ _⟩
    refine ⟨discPoint i '' ball x r,
      (isOpenEmbedding_discPoint i).isOpenMap.image_mem_nhds (ball_mem_nhds x hr), ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩ _ ⟨⟨z, hz, rfl⟩, hz'⟩ heq
    have hmem : ∀ {w : Plane}, w ∈ ball x r → w ∈ closedBall (0 : Plane) 1 →
        ((w, (0 : Plane)) ∈ unitDisc ×ˢ univ ∩ ball (x, (0 : Plane)) r) := fun hw hw' =>
      ⟨⟨hw', mem_univ _⟩, by
        rw [← ball_prod_same]
        exact ⟨hw, mem_ball_self hr⟩⟩
    have := hinj (hmem hy hy') (hmem hz hz')
      (by rw [(h.disc i).apply_zero y hy', (h.disc i).apply_zero z hz']; exact heq)
    exact congrArg (discPoint i) (congrArg Prod.fst this)
  · obtain ⟨e, hze, he⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => (h.sphere j).contMDiff y)
      ((h.sphere j).bijective_mfderiv (x, 0))
    refine ⟨spherePoint j '' {y | (y, (0 : Plane)) ∈ e.source},
      (isOpenEmbedding_spherePoint j).isOpenMap.image_mem_nhds
        ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (e.open_source.mem_nhds hze)), ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, -⟩ _ ⟨⟨z, hz, rfl⟩, -⟩ heq
    refine congrArg (spherePoint j) (congrArg Prod.fst (e.toPartialEquiv.injOn hy hz ?_))
    rw [← he hy, ← he hz, h.core j y, h.core j z]
    exact heq

/-- The chart of the open disc. -/
def discChart : OpenPartialHomeomorph ℂ Plane :=
  planeEquiv.toHomeomorph.toOpenPartialHomeomorph.trans OpenPartialHomeomorph.univUnitBall

/-- The chart of the sphere at a point. -/
def sphereChart (x : TwoSphere) : OpenPartialHomeomorph ℂ TwoSphere :=
  planeEquiv.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt Plane x).symm

/-- The open disc is one chart. -/
theorem discChart_target : discChart.target = ball (0 : Plane) 1 := by
  simp [discChart, OpenPartialHomeomorph.univUnitBall]

/-- The open disc is charted by the plane. -/
theorem isPlaneChart_discChart : IsPlaneChart (closedBall (0 : Plane) 1) discChart := by
  have hlin : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ planeEquiv := planeEquiv.contDiff.contMDiff
  refine ⟨by simp [discChart, OpenPartialHomeomorph.univUnitBall], ?_, ?_, ?_⟩
  · exact ((OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff).comp hlin).contMDiffOn
  · refine ContMDiffOn.congr (f := planeEquiv.symm ∘ OpenPartialHomeomorph.univUnitBall.symm) ?_
      fun y _ => rfl
    rw [discChart_target]
    exact planeEquiv.symm.contDiff.contMDiff.comp_contMDiffOn
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn
  · rw [discChart_target]
    exact (isOpen_ball.subset_interior_iff).2 ball_subset_closedBall

/-- The target of a chart of the sphere is the source of the chart at its point. -/
theorem sphereChart_target (x : TwoSphere) :
    (sphereChart x).target = (chartAt Plane x).source := by
  simp [sphereChart, chartAt, ChartedSpace.chartAt]

/-- The sphere is charted by planes. -/
theorem isPlaneChart_sphereChart (x : TwoSphere) :
    IsPlaneChart (univ : Set TwoSphere) (sphereChart x) := by
  have hlin : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ planeEquiv := planeEquiv.contDiff.contMDiff
  have hsrc : (sphereChart x).source = univ := by
    simp [sphereChart, chartAt, ChartedSpace.chartAt]
  refine ⟨hsrc, ?_, ?_, by simp⟩
  · exact (contMDiffOn_chart_symm (I := 𝓡 2) (x := x) (n := ∞)).comp hlin.contMDiffOn
      fun z _ => by simp [chartAt, ChartedSpace.chartAt]
  · refine ContMDiffOn.congr (f := planeEquiv.symm ∘ chartAt Plane x) ?_ fun y _ => rfl
    rw [sphereChart_target]
    exact planeEquiv.symm.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_chart (I := 𝓡 2) (x := x))

/-- Finitely many charts of the sphere cover it. -/
theorem exists_sphereChart_cover :
    ∃ t : Finset TwoSphere, ∀ y, ∃ x ∈ t, y ∈ (sphereChart x).target := by
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := TwoSphere)).elim_nhds_subcover
    (fun x => (chartAt Plane x).source) fun x _ => chart_source_mem_nhds Plane x
  refine ⟨t, fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact ⟨x, hx, by rwa [sphereChart_target]⟩

variable {t : Finset TwoSphere}

/-- The pieces: one for each open disc and finitely many for each sphere. -/
def familyPiece (t : Finset TwoSphere) : ι ⊕ (κ × t) → ℂ → FamilyPoint ι κ :=
  Sum.elim (fun i z => discPoint i (discChart z)) (fun q z => spherePoint q.1 (sphereChart q.2 z))

/-- The pieces are open parts. -/
theorem isOpenEmbedding_familyPiece (k : ι ⊕ (κ × t)) : IsOpenEmbedding (familyPiece t k) := by
  rcases k with i | ⟨j, x⟩
  · exact (isOpenEmbedding_discPoint i).comp
      (discChart.isOpenEmbedding isPlaneChart_discChart.source_eq)
  · exact (isOpenEmbedding_spherePoint j).comp
      ((sphereChart x.1).isOpenEmbedding (isPlaneChart_sphereChart x.1).source_eq)

/-- The pieces cover the open discs and the spheres. -/
theorem openPoints_subset_iUnion (ht : ∀ y, ∃ x ∈ t, y ∈ (sphereChart x).target) :
    openPoints ι κ ⊆ ⋃ k, range (familyPiece t k) := by
  rintro (⟨i, x⟩ | ⟨j, y⟩) hu
  · exact mem_iUnion.2 ⟨Sum.inl i, discChart.symm x, congrArg (discPoint i)
      (discChart.right_inv (discChart_target ▸ hu))⟩
  · obtain ⟨x, hx, hy⟩ := ht y
    exact mem_iUnion.2 ⟨Sum.inr (j, ⟨x, hx⟩), (sphereChart x).symm y, congrArg (spherePoint j)
      ((sphereChart x).right_inv hy)⟩

/-- The pieces take their values among the open discs and the spheres. -/
theorem familyPiece_mem (k : ι ⊕ (κ × t)) (z : ℂ) : familyPiece t k z ∈ openPoints ι κ := by
  rcases k with i | q
  · change discChart z ∈ ball (0 : Plane) 1
    rw [← discChart_target]
    exact discChart.map_source (isPlaneChart_discChart.source_eq ▸ mem_univ z)
  · trivial

/-- The pieces parametrise the surfaces. -/
theorem IsTubeFamily.isParametrisedBy (h : IsTubeFamily f F g G)
    (k : ι ⊕ (κ × t)) :
    IsParametrisedBy (familyPoints f g) (familyPlanes f g) (familyPiece t k) := by
  rcases k with i | ⟨j, x⟩
  · exact (isTubeOn_of_isNormalThickening (h.disc i)).isParametrisedBy isPlaneChart_discChart
      (j := discPoint i) (fun _ => rfl) fun _ => rfl
  · exact (isTubeOn_of_isSphereTube (h.sphere j) (h.core j)).isParametrisedBy
      (isPlaneChart_sphereChart x.1) (j := spherePoint j) (fun _ => rfl) fun _ => rfl

/-- **Transverse double pairs are isolated**, also from the pairs of equal points. -/
theorem IsTubeFamily.eventually_eq_or_eq [T2Space M]
    (h : IsTubeFamily f F g G) {u v : FamilyPoint ι κ} (hu : u ∈ closedPoints ι κ)
    (hv : v ∈ closedPoints ι κ) (htr : u ≠ v → familyPoints f g u = familyPoints f g v →
      Surjective (LinearMap.coprod (familyPlanes f g u) (familyPlanes f g v))) :
    ∀ᶠ r in 𝓝 (u, v), r.1 ∈ closedPoints ι κ → r.2 ∈ closedPoints ι κ →
      familyPoints f g r.1 = familyPoints f g r.2 → r.1 = r.2 ∨ r = (u, v) := by
  rcases eq_or_ne u v with rfl | huv
  · obtain ⟨U, hU, hinj⟩ := h.exists_injOn hu
    filter_upwards [prod_mem_nhds hU hU] with r hr h1 h2 heq
    exact Or.inl (hinj ⟨hr.1, h1⟩ ⟨hr.2, h2⟩ heq)
  by_cases heq : familyPoints f g u = familyPoints f g v
  · obtain ⟨t, ht⟩ := exists_sphereChart_cover
    obtain ⟨k, a, rfl⟩ := mem_iUnion.1
      (openPoints_subset_iUnion ht (h.mem_openPoints hu hv huv heq))
    obtain ⟨l, b, rfl⟩ := mem_iUnion.1
      (openPoints_subset_iUnion ht (h.mem_openPoints hv hu huv.symm heq.symm))
    have hk := h.isParametrisedBy (t := t) k
    have hl := h.isParametrisedBy (t := t) l
    have hiso := eventually_eq_of_transverse (h := familyPoints f g ∘ familyPiece t k)
      (c := familyPoints f g ∘ familyPiece t l) (a := a) (b := b)
      (hk.contMDiff.mdifferentiableAt one_ne_zero) (hl.contMDiff.mdifferentiableAt one_ne_zero)
      heq fun x y hxy => eq_zero_of_surjective_coprod finrank_euclideanSpace_fin
        (hk.range_eq a) (hl.range_eq b) (htr huv heq) hxy
    have hmap := ((isOpenEmbedding_familyPiece k).prodMap
      (isOpenEmbedding_familyPiece l)).map_nhds_eq (a, b)
    rw [← show Prod.map (familyPiece t k) (familyPiece t l) (a, b) =
      (familyPiece t k a, familyPiece t l b) from rfl, ← hmap, eventually_map]
    filter_upwards [hiso] with z hz _ _ hzeq
    exact Or.inr (by rw [hz hzeq])
  · have hc : ∀ᶠ r in 𝓝[closedPoints ι κ ×ˢ closedPoints ι κ] (u, v),
        (familyPoints f g r.1, familyPoints f g r.2) ∈ (diagonal M)ᶜ := by
      refine ContinuousWithinAt.preimage_mem_nhdsWithin ?_
        (isClosed_diagonal.isOpen_compl.mem_nhds heq)
      exact ((h.continuousOn u hu).comp continuous_fst.continuousWithinAt fun r hr => hr.1).prodMk
        ((h.continuousOn v hv).comp continuous_snd.continuousWithinAt fun r hr => hr.2)
    filter_upwards [eventually_nhdsWithin_iff.1 hc] with r hr h1 h2 h3
    exact absurd h3 (hr ⟨h1, h2⟩)

/-- **Transverse double pairs of a family are finitely many.** -/
theorem IsTubeFamily.finite_doublePairs [T2Space M] [Finite ι] [Finite κ]
    (h : IsTubeFamily f F g G) (htr : ∀ u ∈ closedPoints ι κ, ∀ v ∈ closedPoints ι κ, u ≠ v →
      familyPoints f g u = familyPoints f g v →
      Surjective (LinearMap.coprod (familyPlanes f g u) (familyPlanes f g v))) :
    {r : FamilyPoint ι κ × FamilyPoint ι κ | r.1 ∈ closedPoints ι κ ∧ r.2 ∈ closedPoints ι κ ∧
      r.1 ≠ r.2 ∧ familyPoints f g r.1 = familyPoints f g r.2}.Finite := by
  refine (finite_inter_of_eventually (isCompact_closedPoints.prod isCompact_closedPoints)
    fun z hz => ?_).subset fun r hr => ⟨⟨hr.1, hr.2.1⟩, hr⟩
  filter_upwards [h.eventually_eq_or_eq hz.1 hz.2 (htr _ hz.1 _ hz.2)] with r hr hrP
  exact (hr hrP.1 hrP.2.1 hrP.2.2.2).resolve_left hrP.2.2.1

/-- **Thickened discs with embedded disjoint rims and transverse double points have finitely many
double pairs.** -/
theorem finite_doublePairs_disc [T2Space M] [Finite ι]
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i))
    (hrim : InjOn (fun z : ι × Plane => f z.1 z.2) {z | z.2 ∈ Metric.sphere 0 1})
    (hgen : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1)) :
    {p : (ι × Plane) × (ι × Plane) | p.1.2 ∈ closedBall 0 1 ∧ p.2.2 ∈ closedBall 0 1 ∧
      p.1 ≠ p.2 ∧ f p.1.1 p.1.2 = f p.2.1 p.2.2}.Finite := by
  have h : IsTubeFamily f F (fun j : Empty => j.elim) (fun j : Empty => j.elim) :=
    ⟨hF, fun j => j.elim, fun j => j.elim, fun i x hx i' x' hx' he =>
      Prod.ext_iff.1 (hrim (x₁ := (i, x)) hx (x₂ := (i', x')) hx' he)⟩
  have hfin := h.finite_doublePairs fun u hu v hv huv heq => by
    rcases u with ⟨i, x⟩ | ⟨j, -⟩
    · rcases v with ⟨i', x'⟩ | ⟨j, -⟩
      · exact hgen.transverse i x hu i' x' hv
          (fun h' => huv (by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'; rfl)) heq
      · exact j.elim
    · exact j.elim
  refine (hfin.preimage (f := fun p : (ι × Plane) × (ι × Plane) =>
    (discPoint p.1.1 p.1.2, discPoint p.2.1 p.2.2)) ?_).subset fun p hp => ⟨hp.1, hp.2.1,
      fun h' => hp.2.2.1 ?_, hp.2.2.2⟩
  · rintro ⟨⟨a, x⟩, ⟨b, y⟩⟩ - ⟨⟨c, z⟩, ⟨d, w⟩⟩ - he
    simp only [discPoint, Prod.mk.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    rfl
  · simpa [discPoint, Prod.ext_iff] using h'

/-- **Sphere tubes with transverse double points have finitely many double pairs.** -/
theorem finite_doublePairs_sphere [T2Space M] [Finite κ]
    (hG : ∀ j, IsSphereTube (G j)) (hgen : IsGenericFamilyOn (𝓡 2) (fun j x => G j (x, 0)) univ) :
    {p : (κ × TwoSphere) × (κ × TwoSphere) |
      p.1 ≠ p.2 ∧ G p.1.1 (p.1.2, 0) = G p.2.1 (p.2.2, 0)}.Finite := by
  have h : IsTubeFamily (fun i : Empty => i.elim) (fun i : Empty => i.elim)
      (fun j x => G j (x, 0)) G :=
    ⟨fun i => i.elim, hG, fun _ _ => rfl, fun i => i.elim⟩
  have hfin := h.finite_doublePairs fun u hu v hv huv heq => by
    rcases u with ⟨i, -⟩ | ⟨j, x⟩
    · exact i.elim
    · rcases v with ⟨i, -⟩ | ⟨j', x'⟩
      · exact i.elim
      · exact hgen.transverse j x (mem_univ _) j' x' (mem_univ _)
          (fun h' => huv (by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'; rfl)) heq
  refine (hfin.preimage (f := fun p : (κ × TwoSphere) × (κ × TwoSphere) =>
    (spherePoint p.1.1 p.1.2, spherePoint p.2.1 p.2.2)) ?_).subset fun p hp => ⟨trivial, trivial,
      fun h' => hp.1 ?_, hp.2⟩
  · rintro ⟨⟨a, x⟩, ⟨b, y⟩⟩ - ⟨⟨c, z⟩, ⟨d, w⟩⟩ - he
    simp only [spherePoint, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    rfl
  · simpa [spherePoint, Prod.ext_iff] using h'

end DiscEmbedding
