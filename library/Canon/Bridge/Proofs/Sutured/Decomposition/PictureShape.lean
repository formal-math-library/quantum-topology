/-
The discs of index one in a nice picture.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CountAtProduct
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape
import Canon.Lemmas.Sutured.Decomposition.CoarseShape
import Canon.Lemmas.Sutured.Decomposition.FreeEdges
import Canon.Lemmas.Sutured.Decomposition.LiftedPair

/-!
# Discs of index one in a nice picture

A domain of index one in a nice picture between tuples over the outside of the region is a bigon
or a square of the coarse pair.  Its closed disc lies in the surface of the diagram and, for one
of the two colours, misses the free edges of that colour, and no side of the other colour goes
through the inside of the region.  So it lifts to the sheet of that colour.

## Main results

* `Sutured.BalancedDiagram.NicePicture.exists_model`
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open FloerAnalysis.NICE (DiscChart BigonModel SquareModel arc circlePoint norm_of_mem_arc
  norm_circlePoint circlePoint_ne continuous_circlePoint)
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram.NicePicture

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {N : NicePicture D C}

/-- **The model of a domain of index one.** -/
theorem exists_model [Nonempty N.Closed] (hedge : ∀ b, C.freeEdge b ⊆ frontier C.region)
    (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C.freeEdge b)
    {x y : SymmetricProductSpace N.Closed D.size}
    (hx : x ∈ torus (N.coarse.circles false) ∩ torus (N.coarse.circles true))
    (hy : y ∈ torus (N.coarse.circles false) ∩ torus (N.coarse.circles true))
    (hxout : ∀ p ∈ SymmetricProductSpace.points x, p ∉ closure (N.inclusion '' C.region))
    (hyout : ∀ p ∈ SymmetricProductSpace.points y, p ∉ closure (N.inclusion '' C.region))
    {g : N.Closed → ℤ} (hg : N.IsPictureDomain x y g) (hi : N.HasPictureIndex x y g 1) :
    ∃ (b : Bool) (C' : DiscChart N.Closed),
      C'.param '' closedBall 0 1 ⊆ N.inclusion '' (C.freeEdge b)ᶜ ∧
      (∀ q ∈ N.coarse.off, q ∈ C'.param '' ball 0 1 → g q = 1) ∧
      (∀ q ∈ N.coarse.off, q ∉ C'.param '' closedBall 0 1 → g q = 0) ∧
      (∀ u v, u < v → v < u + 2 * Real.pi →
        (∀ ζ ∈ arc u v, C'.param ζ ∈ N.coarse.union (!b)) →
        ∀ ζ ∈ arc u v, C'.param ζ ∉ interior (closure (N.inclusion '' C.region))) ∧
      ((∃ B : BigonModel (N.coarse.circles false) (N.coarse.circles true) x y, B.chart = C') ∨
        ∃ B : SquareModel (N.coarse.circles false) (N.coarse.circles true) x y, B.chart = C') := by
  classical
  have : Fintype N.fine.Dart := Fintype.ofFinite _
  obtain ⟨x', hx', hpx⟩ := N.refinement.exists_extension x hx
  obtain ⟨y', hy', hpy⟩ := N.refinement.exists_extension y hy
  have hrc := N.refinement.isRegionConstant hg.const
  have hN := N.fine.isNiceDomain_of_defect N.isNice N.marked_subset_off N.exists_marked hx' hy'
    hrc (N.refinement.defect_eq hg.const hx hy hg.defect hpx hpy)
    (fun q hq => hg.nonneg q (N.off_subset hq)) hg.marked
  have h4 := hi x' y' hx' hy' hpx hpy
  rw [mul_one] at h4
  obtain ⟨b, hpart⟩ : ∃ b, N.isBounded.layout.IsPart b
      (N.isBounded.layout.restrict (N.fine.dartValue g)) := by
    rcases N.isBounded.isPart_restrict hg.const hpx hpy hxout hyout hN h4 with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨r, hr, h01, hΦ, hcard, h3, hempty⟩ :=
    N.fine.polygon_of_indexSum_eq_four N.isNice hrc hg.marked hx' hy' hN h4
  obtain ⟨C', e, he, hp, hn⟩ := N.fine.exists_polygonDisc hrc h01 hΦ hcard h3
  have he₀ := N.refinement.isPolygonDisc hg.const he
  have hn₀ := (N.refinement.ncard_corners hg.const).trans hn
  have hne : ∀ q, q ∈ SymmetricProductSpace.points x ∨ q ∈ SymmetricProductSpace.points y →
      q ∉ interior (N.coarse.polygonSet g) := by
    rintro q (hq | hq)
    exacts [N.refinement.notMem_interior_polygonSet hg.const hpx
        (fun p hp => hempty p (Or.inl hp)) hq,
      N.refinement.notMem_interior_polygonSet hg.const hpy (fun p hp => hempty p (Or.inr hp)) hq]
  have hcore : C'.param '' closedBall 0 1 = N.coarse.polygonSet g :=
    hp.image_closedBall.trans he₀.image_closedBall
  refine ⟨b, C', ?_, fun q hq hqe => he₀.eq_one_of_mem_image_ball hq (hp.image_ball ▸ hqe),
    fun q hq hqe => he₀.eq_zero_of_notMem_image hq (hp.image_closedBall ▸ hqe), ?_, ?_⟩
  · -- the closed disc: each point is in the closure of an unmarked region of value one
    rw [hcore, N.refinement.polygonSet_eq hg.const]
    intro q hq
    obtain ⟨r, ⟨hr, hr1⟩, hqr⟩ := ((mem_closure_iff_frequently.1 hq).and_eventually
      (N.fine.eventually_mem_closure_regionOf q)).exists
    have hW : Disjoint (N.fine.regionOf r) N.marked := by
      by_contra h
      obtain ⟨w, hw, hwW⟩ := not_disjoint_iff.1 h
      have := hrc r hr w hw
      rw [hg.marked w hwW, hr1] at this
      exact zero_ne_one this
    obtain ⟨p, rfl⟩ := N.closure_subset_range hr hW (hqr hr)
    refine ⟨p, fun hpb => (zero_ne_one : (0 : ℤ) ≠ 1) ?_, rfl⟩
    rw [← hr1]
    refine (N.isBounded.apply_eq_zero_of_frontier hg.const hpart hg.marked hr ?_ (hqr hr) ?_ ?_).symm
    · exact ⟨subset_closure (N.mem_bounded_iff.2 (C.isClosed_region.frontier_subset (hedge b hpb))),
        fun h => (hedge b hpb).2 (N.mem_interior_bounded_iff.1 h)⟩
    · cases b
      exacts [N.edgeB_subset ⟨p, hpb, rfl⟩, N.edgeA_subset ⟨p, hpb, rfl⟩]
    · intro h
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
      exact hfree b i t ⟨p, hpb, ht.symm⟩
  · -- no side of the other colour through the inside
    intro u v huv hvu harc ζ hζ hin
    obtain ⟨s, hs, rfl⟩ := hζ
    set O := {t : ℝ | C'.param (circlePoint t) ∈ interior (closure (N.inclusion '' C.region))}
    have hO : IsOpen O :=
      isOpen_interior.preimage (C'.continuous_param.comp continuous_circlePoint)
    obtain ⟨a, c, hac, hsub⟩ : ∃ a c, a < c ∧ Ioo a c ⊆ Ioo u v ∩ O :=
      ((isOpen_Ioo.inter hO).exists_Ioo_subset <| by
        obtain ⟨t, ht⟩ := mem_closure_iff.1 (closure_Ioo huv.ne ▸ hs : s ∈ closure (Ioo u v)) O hO hin
        exact ⟨t, ht.2, ht.1⟩)
    have hinj : InjOn (fun t => C'.param (circlePoint t)) (Ioo a c) := by
      intro s hs t ht hst
      have hst' := C'.injOn (mem_closedBall_zero_iff.2 (norm_circlePoint s).le)
        (mem_closedBall_zero_iff.2 (norm_circlePoint t).le) hst
      have hus := (hsub hs).1
      have hut := (hsub ht).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      exacts [circlePoint_ne h (by linarith [hus.1, hut.2]) hst',
        circlePoint_ne h (by linarith [hut.1, hus.2]) hst'.symm]
    refine (Ioo_infinite hac).image hinj (N.coarse.finite_crossings_set.subset ?_)
    rintro _ ⟨t, ht, rfl⟩
    set q := C'.param (circlePoint t)
    have hq : q ∈ N.coarse.union (!b) := harc _ ⟨t, Ioo_subset_Icc_self (hsub ht).1, rfl⟩
    by_contra hc
    have hqb : q ∉ N.coarse.union b := fun h => hc (by cases b <;> exact ⟨by assumption, by assumption⟩)
    obtain ⟨m, hm⟩ := N.isBounded.exists_value_near hg.const hpart (hsub ht).2 hq hqb
    have hm' : ∀ᶠ r in 𝓝 q, r ∈ N.fine.off → g r = m := hm
    have hfr : q ∈ frontier (N.fine.polygonSet g) := by
      rw [← he.image_sphere, ← hp.image_sphere]
      exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_circlePoint t), rfl⟩
    have hm1 : m = 1 := by
      obtain ⟨r, ⟨hr, hr1⟩, hrm⟩ :=
        ((mem_closure_iff_frequently.1 (isClosed_closure.frontier_subset hfr)).and_eventually
          hm').exists
      exact (hrm hr).symm.trans hr1
    refine hfr.2 (mem_interior.2 ?_)
    obtain ⟨U, hU, hUo, hqU⟩ := mem_nhds_iff.1 hm'
    refine ⟨U, fun w hw => mem_closure_iff_frequently.2 ?_, hUo, hqU⟩
    exact (((mem_closure_iff_frequently.1 (N.fine.dense_off w)).and_eventually
      (hUo.mem_nhds hw)).mono fun r hr => ⟨hr.1, (hU hr.2 hr.1).trans hm1⟩)
  · rcases hr with rfl | rfl
    · exact Or.inl (he₀.exists_bigonModel hp hx hy hg.defect hne hn₀)
    · exact Or.inr (he₀.exists_squareModel hp hx hy hg.defect hne hn₀)

end Sutured.BalancedDiagram.NicePicture
