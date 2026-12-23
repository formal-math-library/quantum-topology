/-
Domains of index one upstairs and in a nice picture correspond.
-/
import Canon.Bridge.Proofs.Sutured.Decomposition.Lift
import Canon.Lemmas.Sutured.Decomposition.SplitLift

/-!
# Domains of index one and the picture

Summing over the fibres is a bijection from the domains of classes of index one of a pair over a
nice picture onto the domains of index one in the picture: a lift exists and, the lifts of one
domain being one splitting, it is the only one.  So each of them is a bigon or square with a
model, and they are finitely many.  A domain of index at most zero is zero.

## Main definitions and results

* `Sutured.BalancedDiagram.NicePicture.LiftedPair.indexOneDomains` and
  `Sutured.BalancedDiagram.NicePicture.indexOneDomains`
* `Sutured.BalancedDiagram.NicePicture.LiftedPair.bijOn_indexOneDomains`
* `Sutured.BalancedDiagram.NicePicture.LiftedPair.hasModel_of_isCountedDomain`
* `Sutured.BalancedDiagram.NicePicture.LiftedPair.eq_zero_of_index_nonpos`
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram.NicePicture

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {N : NicePicture D C}

variable (N) in
/-- The domains of index one in the picture from `x` to `y`, taken zero on the coarse curves. -/
def indexOneDomains (x y : SymmetricProductSpace N.Closed D.size) : Set (N.Closed → ℤ) :=
  {g | g = N.coarse.off.indicator g ∧ N.IsPictureDomain x y g ∧ N.HasPictureIndex x y g 1}

variable {x y : SymmetricProductSpace N.Closed D.size} {g g' : N.Closed → ℤ}

/-- Only the values off the coarse curves matter. -/
theorem IsPictureDomain.congr (hg : N.IsPictureDomain x y g)
    (h : ∀ q ∈ N.coarse.off, g' q = g q) : N.IsPictureDomain x y g' where
  const q hq r hr := by
    rw [h r (connectedComponentIn_subset _ _ hr), h q hq, hg.const q hq r hr]
  nonneg q hq := (h q hq).symm ▸ hg.nonneg q hq
  marked q hq := (h q (N.marked_subset_coarse_off hq)).trans (hg.marked q hq)
  defect p := by
    simp only [CurvePair.dartValue, h _ (N.coarse.cornerPoint_mem_off _)]
    exact hg.defect p

/-- Functions that agree off the coarse curves have one index. -/
theorem HasPictureIndex.congr {μ : ℤ} (hg : N.HasPictureIndex x y g μ)
    (h : ∀ q ∈ N.coarse.off, g' q = g q) : N.HasPictureIndex x y g' μ := by
  intro _ x' y' hx' hy' hpx hpy
  rw [show N.fine.dartValue g' = N.fine.dartValue g from
    funext fun k => h _ (N.off_subset (N.fine.cornerPoint_mem_off k))]
  exact hg x' y' hx' hy' hpx hpy

/-- A domain in the picture is determined by its values at the corners of the fine pair. -/
theorem IsPictureDomain.eq_of_dartValue (hg : N.IsPictureDomain x y g)
    (hg' : N.IsPictureDomain x y g') (h : N.fine.dartValue g = N.fine.dartValue g') {q : N.Closed}
    (hq : q ∈ N.coarse.off) : g q = g' q := by
  obtain ⟨r, hr, hro⟩ := mem_closure_iff.1 (N.fine.dense_off q) _ (N.coarse.isOpen_regionOf q)
    (mem_connectedComponentIn hq)
  rw [← hg.const q hq r hr, ← hg'.const q hq r hr]
  by_cases hm : Disjoint (N.fine.regionOf r) N.marked
  · obtain ⟨k, hk⟩ := N.isNice.exists_corner hro hm
    have hmem : r ∈ N.fine.cornerRegion k := hk ▸ mem_connectedComponentIn hro
    rw [(N.refinement.isRegionConstant hg.const) _ (N.fine.cornerPoint_mem_off k) r hmem,
      (N.refinement.isRegionConstant hg'.const) _ (N.fine.cornerPoint_mem_off k) r hmem]
    exact congrFun h k
  · obtain ⟨w, hw, hwW⟩ := not_disjoint_iff.1 hm
    rw [← (N.refinement.isRegionConstant hg.const) r hro w hw,
      ← (N.refinement.isRegionConstant hg'.const) r hro w hw, hg.marked w hwW, hg'.marked w hwW]

/-- The completed tuples make a domain in the picture a nice domain. -/
theorem IsPictureDomain.isNiceDomain [Fintype N.fine.Dart] (hg : N.IsPictureDomain x y g)
    (hx : x ∈ torus (N.coarse.circles false) ∩ torus (N.coarse.circles true))
    (hy : y ∈ torus (N.coarse.circles false) ∩ torus (N.coarse.circles true))
    {x' y' : SymmetricProductSpace N.Closed N.num}
    (hx' : x' ∈ torus (N.fine.circles false) ∩ torus (N.fine.circles true))
    (hy' : y' ∈ torus (N.fine.circles false) ∩ torus (N.fine.circles true))
    (hpx : SymmetricProductSpace.points x' = SymmetricProductSpace.points x + N.refinement.pad)
    (hpy : SymmetricProductSpace.points y' = SymmetricProductSpace.points y + N.refinement.pad) :
    N.fine.dartMap.IsNiceDomain (N.fine.IsMarked N.marked) (N.fine.vertexSet x')
      (N.fine.vertexSet y') (N.fine.dartValue g) :=
  N.fine.isNiceDomain_of_defect N.isNice N.marked_subset_off N.exists_marked hx' hy'
    (N.refinement.isRegionConstant hg.const)
    (N.refinement.defect_eq hg.const hx hy hg.defect hpx hpy)
    (fun q hq => hg.nonneg q (N.off_subset hq)) hg.marked

/-- **Finitely many domains of index one.** -/
theorem finite_indexOneDomains
    (hx : x ∈ torus (N.coarse.circles false) ∩ torus (N.coarse.circles true))
    (hy : y ∈ torus (N.coarse.circles false) ∩ torus (N.coarse.circles true)) :
    (N.indexOneDomains x y).Finite := by
  classical
  have : Fintype N.fine.Dart := Fintype.ofFinite _
  obtain ⟨x', hx', hpx⟩ := N.refinement.exists_extension x hx
  obtain ⟨y', hy', hpy⟩ := N.refinement.exists_extension y hy
  refine Finite.of_finite_image (f := fun g => N.fine.dartValue g) (((finite_univ :
    (univ : Set (N.fine.Dart → Bool)).Finite).image fun v k => if v k then (1 : ℤ) else 0).subset ?_)
    fun g hg g' hg' h => ?_
  · rintro _ ⟨g, ⟨-, hg, hi⟩, rfl⟩
    have h4 := hi x' y' hx' hy' hpx hpy
    rw [mul_one] at h4
    obtain ⟨-, -, h01, -⟩ := N.fine.polygon_of_indexSum_eq_four N.isNice
      (N.refinement.isRegionConstant hg.const) hg.marked hx' hy'
      (hg.isNiceDomain hx hy hx' hy' hpx hpy) h4
    refine ⟨fun k => decide (N.fine.dartValue g k = 1), mem_univ _, funext fun k => ?_⟩
    rcases h01 _ (N.fine.cornerPoint_mem_off k) with h | h <;> simp [CurvePair.dartValue, h]
  · rw [hg.1, hg'.1]
    funext q
    by_cases hq : q ∈ N.coarse.off
    · simp only [indicator_of_mem hq]
      exact hg.2.1.eq_of_dartValue hg'.2.1 h hq
    · simp only [indicator_of_notMem hq]

namespace LiftedPair

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  [Nonempty T] (L : N.LiftedPair T)

/-- A non-negative domain with compact support and zero over the marked points of a class of
index `μ`. -/
structure IsCountedDomain (x y : SymmetricProductSpace T D.size) (μ : ℤ) (f : T → ℤ) : Prop where
  /-- It is the domain of a class of index `μ`. -/
  exists_class : ∃ φ, IsDomain (L.pair.circles false) (L.pair.circles true) φ f ∧
    IsMaslovIndex (x := x) (y := y) (L.pair.circles false) (L.pair.circles true) φ μ
  /-- It is non-negative. -/
  nonneg : ∀ z ∈ L.pair.off, 0 ≤ f z
  /-- It has compact support. -/
  exists_compact : ∃ K, IsCompact K ∧ ∀ z ∈ L.pair.off, z ∉ K → f z = 0
  /-- It vanishes over the marked points. -/
  marked : ∀ z, L.proj z ∈ N.marked → f z = 0

/-- The counted domains of index one, taken zero on the curves. -/
def indexOneDomains (x y : SymmetricProductSpace T D.size) : Set (T → ℤ) :=
  {f | f = L.pair.off.indicator f ∧ L.IsCountedDomain x y 1 f}

variable {L} {x y : SymmetricProductSpace T D.size} {f f' : T → ℤ} {μ : ℤ}

/-- Only the values off the curves matter. -/
theorem IsCountedDomain.congr (hf : L.IsCountedDomain x y μ f)
    (h : ∀ z ∈ L.pair.off, f' z = f z) : L.IsCountedDomain x y μ f' := by
  obtain ⟨⟨φ, hφ, hμ⟩, hpos, ⟨K, hK, hsupp⟩, hW⟩ := hf
  have hWoff : ∀ z, L.proj z ∈ N.marked → z ∈ L.pair.off := fun z hz =>
    Sheet.mem_off_of_mem_off L.curve_eq (N.marked_subset_coarse_off hz)
  exact ⟨⟨φ, fun p hp n => by rw [h p hp]; exact hφ p hp n, hμ⟩,
    fun z hz => (h z hz).symm ▸ hpos z hz, ⟨K, hK, fun z hz hzK => (h z hz).trans (hsupp z hz hzK)⟩,
    fun z hz => (h z (hWoff z hz)).trans (hW z hz)⟩

variable (hx : x ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
  (hy : y ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
  (hout : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
    L.proj p ∉ closure (N.inclusion '' C.region))
include hx hy hout

/-- A counted domain sums to a domain in the picture with its index. -/
theorem IsCountedDomain.fibreSum (hf : L.IsCountedDomain x y μ f) :
    N.IsPictureDomain (SymmetricProductSpace.map L.proj x) (SymmetricProductSpace.map L.proj y)
        (Sheet.fibreSum L.proj f) ∧
      N.HasPictureIndex (SymmetricProductSpace.map L.proj x) (SymmetricProductSpace.map L.proj y)
        (Sheet.fibreSum L.proj f) μ := by
  obtain ⟨⟨φ, hφ, hμ⟩, hpos, ⟨K, hK, hsupp⟩, hW⟩ := hf
  have hrc := L.pair.isRegionConstant_of_isDomain hφ
  exact ⟨L.isPictureDomain_fibreSum hx hy hrc hK hsupp hW hpos (L.pair.hasDefect_of_isDomain hφ),
    L.hasPictureIndex_fibreSum hx hy hrc hK hsupp hW hout hμ hφ⟩

variable (hedge : ∀ b, C.freeEdge b ⊆ frontier C.region)
  (hsep : (∀ z ∈ (L.sheet false).source ∩ (L.sheet true).source, ∀ p ∈ interior C.region,
    L.proj z ≠ N.inclusion p) ∨ Function.Injective L.proj)
include hedge hsep

omit hout in
/-- **One lift.** -/
theorem IsCountedDomain.eq_of_fibreSum_eq {ν : ℤ} (hf : L.IsCountedDomain x y μ f)
    (hf' : L.IsCountedDomain x y ν f')
    (heq : ∀ q ∈ N.coarse.off, Sheet.fibreSum L.proj f' q = Sheet.fibreSum L.proj f q) :
    ∀ z ∈ L.pair.off, f' z = f z := by
  obtain ⟨⟨φ, hφ, -⟩, hpos, ⟨K, hK, hsupp⟩, hW⟩ := hf
  obtain ⟨⟨φ', hφ', -⟩, hpos', ⟨K', hK', hsupp'⟩, hW'⟩ := hf'
  have hrc := L.pair.isRegionConstant_of_isDomain hφ
  have hrc' := L.pair.isRegionConstant_of_isDomain hφ'
  rcases hsep with hsep | hinj
  · exact L.eq_of_fibreSum_eq hedge hrc hK hsupp hW hpos hsep hrc' hK' hsupp' hW' hpos'
      ⟨L.map_mem_torus hx.1, L.map_mem_torus hx.2⟩ ⟨L.map_mem_torus hy.1, L.map_mem_torus hy.2⟩
      (L.isPictureDomain_fibreSum hx hy hrc hK hsupp hW hpos (L.pair.hasDefect_of_isDomain hφ)) heq
  intro z hz
  obtain ⟨_, hq, w, hw, rfl⟩ : ∃ q ∈ N.coarse.off, q ∈ L.proj '' L.pair.regionOf z := by
    obtain ⟨q, h1, h2⟩ := mem_closure_iff.1 (N.coarse.dense_off (L.proj z)) _
      (L.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (L.pair.isOpen_regionOf z))
      ⟨z, mem_connectedComponentIn hz, rfl⟩
    exact ⟨q, h2, h1⟩
  have hfib : L.proj ⁻¹' {L.proj w} = {w} := Set.ext fun v => ⟨fun h => hinj h, fun h => h ▸ rfl⟩
  have h := heq _ hq
  rw [Sheet.fibreSum_of_unique hfib, Sheet.fibreSum_of_unique hfib] at h
  rwa [← hrc' z hz w hw, ← hrc z hz w hw]

variable (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C.freeEdge b)
include hfree

/-- **The bijection.**  Summing over the fibres carries the domains of index one upstairs
bijectively onto those in the picture. -/
theorem bijOn_indexOneDomains :
    BijOn (fun f => N.coarse.off.indicator (Sheet.fibreSum L.proj f)) (L.indexOneDomains x y)
      (N.indexOneDomains (SymmetricProductSpace.map L.proj x)
        (SymmetricProductSpace.map L.proj y)) := by
  refine ⟨fun f hf => ?_, fun f hf f' hf' h => ?_, fun g hg => ?_⟩
  · obtain ⟨hg, hi⟩ := hf.2.fibreSum hx hy hout
    exact ⟨by simp only [indicator_indicator, inter_self],
      hg.congr fun q hq => indicator_of_mem hq _, hi.congr fun q hq => indicator_of_mem hq _⟩
  · rw [hf.1, hf'.1]
    funext z
    by_cases hz : z ∈ L.pair.off
    · simp only [indicator_of_mem hz]
      refine hf'.2.eq_of_fibreSum_eq hx hy hedge hsep hf.2 (fun q hq => ?_) z hz
      simpa [indicator_of_mem hq] using congrFun h q
    · simp only [indicator_of_notMem hz]
  · obtain ⟨f, φ, K, hK, hφ, hμ, hpos, hsupp, hW, hpush, -⟩ :=
      L.exists_lift hedge hfree hx hy hout hg.2.1 hg.2.2
    have hf : L.IsCountedDomain x y 1 f :=
      ⟨⟨φ, hφ, hμ⟩, fun z _ => hpos z, ⟨K, hK, hsupp⟩, hW⟩
    refine ⟨L.pair.off.indicator f, ⟨by simp only [indicator_indicator, inter_self],
      hf.congr fun z hz => indicator_of_mem hz _⟩, ?_⟩
    show N.coarse.off.indicator _ = g
    rw [hg.1]
    funext q
    by_cases hq : q ∈ N.coarse.off
    · simp only [indicator_of_mem hq]
      rw [Sheet.fibreSum_congr (π := L.proj) (q := q) (f := L.pair.off.indicator f) (f' := f)
        fun z hz => indicator_of_mem (Sheet.mem_off_of_mem_off L.curve_eq (hz.symm ▸ hq)) f]
      exact hpush q hq
    · rw [indicator_of_notMem hq, indicator_of_notMem hq]

/-- **Every domain of index one has a model.** -/
theorem hasModel_of_isCountedDomain (hf : L.IsCountedDomain x y 1 f) :
    HasModel L.pair x y f := by
  obtain ⟨hg, hi⟩ := hf.fibreSum hx hy hout
  obtain ⟨f₁, φ, K, hK, hφ, hμ, hpos, hsupp, hW, hpush, hmodel⟩ :=
    L.exists_lift hedge hfree hx hy hout hg hi
  have heq := hf.eq_of_fibreSum_eq hx hy hedge hsep
    (⟨⟨φ, hφ, hμ⟩, fun z _ => hpos z, ⟨K, hK, hsupp⟩, hW⟩ : L.IsCountedDomain x y 1 f₁) hpush
  rcases hmodel with ⟨B, h1, h0⟩ | ⟨B, h1, h0⟩
  exacts [Or.inl ⟨B, fun q hq h => (heq q hq).symm.trans (h1 q hq h),
      fun q hq h => (heq q hq).symm.trans (h0 q hq h)⟩,
    Or.inr ⟨B, fun q hq h => (heq q hq).symm.trans (h1 q hq h),
      fun q hq h => (heq q hq).symm.trans (h0 q hq h)⟩]

omit hedge hsep hfree in
/-- **No flat domains.**  A counted domain of index at most zero vanishes and joins a tuple to
itself. -/
theorem eq_zero_of_index_nonpos (hf : L.IsCountedDomain x y μ f) (hμ : μ ≤ 0) :
    (∀ z ∈ L.pair.off, f z = 0) ∧ x = y := by
  classical
  have : Fintype N.fine.Dart := Fintype.ofFinite _
  obtain ⟨hg, hi⟩ := hf.fibreSum hx hy hout
  have hx₀ := And.intro (L.map_mem_torus hx.1) (L.map_mem_torus hx.2)
  have hy₀ := And.intro (L.map_mem_torus hy.1) (L.map_mem_torus hy.2)
  obtain ⟨x', hx', hpx⟩ := N.refinement.exists_extension _ hx₀
  obtain ⟨y', hy', hpy⟩ := N.refinement.exists_extension _ hy₀
  have h0 : N.fine.dartValue (Sheet.fibreSum L.proj f) = 0 := by
    by_contra hne
    have h := (hg.isNiceDomain hx₀ hy₀ hx' hy' hpx hpy).two_le_indexSum hne
    rw [hi x' y' hx' hy' hpx hpy] at h
    omega
  have hgzero : ∀ q ∈ N.coarse.off, Sheet.fibreSum L.proj f q = 0 := fun q hq => by
    obtain ⟨r, hr, hro⟩ := mem_closure_iff.1 (N.fine.dense_off q) _ (N.coarse.isOpen_regionOf q)
      (mem_connectedComponentIn hq)
    rw [← hg.const q hq r hr]
    by_cases hm : Disjoint (N.fine.regionOf r) N.marked
    · obtain ⟨k, hk⟩ := N.isNice.exists_corner hro hm
      rw [(N.refinement.isRegionConstant hg.const) _ (N.fine.cornerPoint_mem_off k) r
        (hk ▸ mem_connectedComponentIn hro : r ∈ N.fine.cornerRegion k)]
      exact congrFun h0 k
    · obtain ⟨w, hw, hwW⟩ := not_disjoint_iff.1 hm
      rw [← (N.refinement.isRegionConstant hg.const) r hro w hw, hg.marked w hwW]
  obtain ⟨⟨φ, hφ, -⟩, hpos, -, -⟩ := hf
  have hrc := L.pair.isRegionConstant_of_isDomain hφ
  have hzero : ∀ z ∈ L.pair.off, f z = 0 := fun z hz => by
    obtain ⟨_, hq, w, hw, rfl⟩ : ∃ q ∈ N.coarse.off, q ∈ L.proj '' L.pair.regionOf z := by
      obtain ⟨q, h1, h2⟩ := mem_closure_iff.1 (N.coarse.dense_off (L.proj z)) _
        (L.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (L.pair.isOpen_regionOf z))
        ⟨z, mem_connectedComponentIn hz, rfl⟩
      exact ⟨q, h2, h1⟩
    have h := hgzero _ hq
    rw [Sheet.fibreSum_eq_sum (L.finite_fibre _)] at h
    rw [← hrc z hz w hw]
    refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv => hpos v ?_).1 h w
      ((L.finite_fibre _).mem_toFinset.2 rfl)
    refine Sheet.mem_off_of_mem_off L.curve_eq ?_
    rwa [show L.proj v = L.proj w from (L.finite_fibre _).mem_toFinset.1 hv]
  refine ⟨hzero, SymmetricProductSpace.ext (Multiset.ext' fun p => ?_)⟩
  by_cases hp : p ∈ L.pair.crossings
  · have h := L.pair.hasDefect_of_isDomain hφ ⟨p, hp⟩
    simp only [CurvePair.dartValue, hzero _ (L.pair.cornerPoint_mem_off _)] at h
    omega
  · rw [Multiset.count_eq_zero_of_notMem fun h => hp (CurvePair.mem_crossings_of_mem_points hx h),
      Multiset.count_eq_zero_of_notMem fun h => hp (CurvePair.mem_crossings_of_mem_points hy h)]

end LiftedPair

end Sutured.BalancedDiagram.NicePicture
