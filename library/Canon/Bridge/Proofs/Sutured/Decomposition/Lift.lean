/-
Every disc of index one in a nice picture has a lift.
-/
import Canon.Bridge.Proofs.Sutured.Decomposition.PictureShape
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.Sutured.Decomposition.SheetModel

/-!
# Lifts of discs

A domain of index one in the picture lifts with its model to the sheet of the colour whose free
edges it misses: a side of that colour lies on the sheet, and one of the other colour stays over
the outside and the edges, where there is one point in each fibre.  The lifted model has a class,
with the indicator of the lifted open disc as domain, and its index is one as its sum over the
fibres is the domain in the picture.

## Main definitions and results

* `Sutured.BalancedDiagram.NicePicture.HasModel`
* `Sutured.BalancedDiagram.NicePicture.LiftedPair.exists_lift`
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open FloerAnalysis.NICE (DiscChart BigonModel SquareModel arc norm_of_mem_arc)
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram.NicePicture

/-- The function is the domain of a bigon or square with a model. -/
def HasModel {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {d : ℕ} (P : CurvePair S d) (x y : SymmetricProductSpace S d) (f : S → ℤ) : Prop :=
  (∃ B : BigonModel (P.circles false) (P.circles true) x y,
    (∀ q ∈ P.off, q ∈ B.chart.param '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ P.off, q ∉ B.chart.param '' closedBall 0 1 → f q = 0) ∨
    ∃ B : SquareModel (P.circles false) (P.circles true) x y,
      (∀ q ∈ P.off, q ∈ B.chart.param '' ball 0 1 → f q = 1) ∧
        ∀ q ∈ P.off, q ∉ B.chart.param '' closedBall 0 1 → f q = 0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {N : NicePicture D C} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  [Nonempty T]

/-- **The lift of a domain of index one.** -/
theorem LiftedPair.exists_lift (L : N.LiftedPair T)
    (hedge : ∀ b, C.freeEdge b ⊆ frontier C.region)
    (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C.freeEdge b)
    {x y : SymmetricProductSpace T D.size}
    (hx : x ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
    (hy : y ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
    (hout : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
      L.proj p ∉ closure (N.inclusion '' C.region))
    {g : N.Closed → ℤ}
    (hg : N.IsPictureDomain (SymmetricProductSpace.map L.proj x)
      (SymmetricProductSpace.map L.proj y) g)
    (hi : N.HasPictureIndex (SymmetricProductSpace.map L.proj x)
      (SymmetricProductSpace.map L.proj y) g 1) :
    ∃ (f : T → ℤ) (φ : WhitneyClass (torus (L.pair.circles false)) (torus (L.pair.circles true))
        x y) (K : Set T),
      IsCompact K ∧ IsDomain (L.pair.circles false) (L.pair.circles true) φ f ∧
      IsMaslovIndex (L.pair.circles false) (L.pair.circles true) φ 1 ∧
      (∀ z, 0 ≤ f z) ∧ (∀ z ∈ L.pair.off, z ∉ K → f z = 0) ∧
      (∀ z, L.proj z ∈ N.marked → f z = 0) ∧
      (∀ q ∈ N.coarse.off, Sheet.fibreSum L.proj f q = g q) ∧ HasModel L.pair x y f := by
  classical
  have : Nonempty N.Closed := ⟨L.proj (Classical.arbitrary T)⟩
  have : Fintype N.fine.Dart := Fintype.ofFinite _
  have hx₀ := And.intro (L.map_mem_torus hx.1) (L.map_mem_torus hx.2)
  have hy₀ := And.intro (L.map_mem_torus hy.1) (L.map_mem_torus hy.2)
  have hmap : ∀ z : SymmetricProductSpace T D.size,
      (∀ p ∈ SymmetricProductSpace.points z, L.proj p ∉ closure (N.inclusion '' C.region)) →
      ∀ q ∈ SymmetricProductSpace.points (SymmetricProductSpace.map L.proj z),
        q ∉ closure (N.inclusion '' C.region) := fun z hz q hq => by
    rw [SymmetricProductSpace.points_map, Multiset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hz p hp
  obtain ⟨b, C', hsub, h1, h0, hno, hmodel⟩ := exists_model hedge hfree hx₀ hy₀
    (hmap x fun p hp => hout p (Or.inl hp)) (hmap y fun p hp => hout p (Or.inr hp)) hg hi
  set e := L.sheet b
  have hK : C'.param '' closedBall 0 1 ⊆ e.target := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hsub hq
    exact L.mem_target b p hp
  have hside : ∀ c i u v, u < v → v < u + 2 * Real.pi →
      (∀ ζ ∈ arc u v, C'.param ζ ∈ N.coarse.circles c i) →
      ∀ ζ ∈ arc u v, e.symm (C'.param ζ) ∈ L.pair.circles c i := by
    intro c i u v huv hvu harc ζ hζ
    have hu : C'.param ζ ∈ e.target :=
      hK ⟨ζ, mem_closedBall_zero_iff.2 (norm_of_mem_arc hζ).le, rfl⟩
    obtain ⟨t, ht⟩ := harc ζ hζ
    refine ⟨t, ?_⟩
    by_cases hcb : c = b
    · subst hcb
      rw [← L.sheet_curve c i t (ht.symm ▸ hu), ht]
    obtain rfl : c = !b := Bool.eq_not.2 hcb
    have hint := hno u v huv hvu (fun ξ hξ => mem_iUnion.2 ⟨i, harc ξ hξ⟩) ζ hζ
    obtain ⟨p, hp⟩ : C'.param ζ ∈ range N.inclusion :=
      image_subset_range _ _ (hsub ⟨ζ, mem_closedBall_zero_iff.2 (norm_of_mem_arc hζ).le, rfl⟩)
    obtain ⟨z, hz⟩ := L.exists_singleton p fun h => hint (hp ▸ N.mem_interior_bounded_iff.2 h)
    rw [hp] at hz
    rw [(Set.ext_iff.1 hz (e.symm (C'.param ζ))).1 (L.proj_symm hu),
      (Set.ext_iff.1 hz (L.pair.curve (!b) i t)).1]
    rw [mem_preimage, mem_singleton_iff, ← ht, ← L.curve_eq]
    rfl
  have hsingle : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
      L.proj ⁻¹' {L.proj p} = {p} := fun p hp => (L.eventually_singleton (hout p hp)).self_of_nhds
  -- the lifted model, the indicator of its open disc, and its class
  obtain ⟨C₁, hC₁, f, hf, hHas, φ, hφ⟩ : ∃ C₁ : DiscChart T,
      (∀ z ∈ closedBall (0 : ℂ) 1, C₁.param z = e.symm (C'.param z)) ∧
      ∃ f : T → ℤ, f = (C₁.param '' ball 0 1).indicator (fun _ => 1) ∧
        HasModel L.pair x y f ∧ ∃ φ : WhitneyClass (torus (L.pair.circles false))
          (torus (L.pair.circles true)) x y,
          IsDomain (L.pair.circles false) (L.pair.circles true) φ f := by
    have hc := NICE.isClosed_circles L.pair
    have hd := NICE.pairwise_disjoint_circles L.pair
    have hones : ∀ C₁ : DiscChart T, (∀ q ∈ L.pair.off, q ∈ C₁.param '' ball 0 1 →
        (C₁.param '' ball 0 1).indicator (fun _ => (1 : ℤ)) q = 1) ∧
        ∀ q ∈ L.pair.off, q ∉ C₁.param '' closedBall 0 1 →
          (C₁.param '' ball 0 1).indicator (fun _ => (1 : ℤ)) q = 0 := fun C₁ =>
      ⟨fun _ _ hq => indicator_of_mem hq _,
        fun _ _ hq => indicator_of_notMem (fun h => hq (image_mono ball_subset_closedBall h)) _⟩
    rcases hmodel with ⟨B, rfl⟩ | ⟨B, rfl⟩
    · obtain ⟨B', hB'⟩ := Sheet.exists_bigonModel_pull L.isLocalDiffeomorph (L.sheet_eqOn b)
        L.curve_eq rfl rfl hx hsingle B hK (hside false B.i _ _ B.lt B.lt' B.side)
        (hside true B.j _ _ B.lt' (by linarith [B.lt]) B.side')
      obtain ⟨w, hW, -, hdom, -⟩ := NICE.exists_singleton_bigon B' (hc false) (hc true) (hd false)
        (hd true) L.pair.dense_off (hones B'.chart).1 (hones B'.chart).2
      exact ⟨B'.chart, hB', _, rfl, Or.inl ⟨B', hones B'.chart⟩, _, hdom⟩
    · have := B.corners.h01
      have := B.corners.h12
      have := B.corners.h23
      have := B.corners.h30
      obtain ⟨B', hB'⟩ := Sheet.exists_squareModel_pull L.isLocalDiffeomorph (L.sheet_eqOn b)
        L.curve_eq rfl rfl hx hsingle B hK
        (hside false B.i _ _ (by linarith) (by linarith) B.side₀)
        (hside false B.j _ _ (by linarith) (by linarith) B.side₂)
        (hside true B.k _ _ (by linarith) (by linarith) B.side₁)
        (hside true B.l _ _ (by linarith) (by linarith) B.side₃)
      obtain ⟨w, hW, -, hdom, -⟩ := NICE.exists_singleton_square B' (hc false) (hc true) (hd false)
        (hd true) L.pair.dense_off (hones B'.chart).1 (hones B'.chart).2
      exact ⟨B'.chart, hB', _, rfl, Or.inr ⟨B', hones B'.chart⟩, _, hdom⟩
  have hlift : ∀ z ∈ C₁.param '' ball 0 1, L.proj z ∈ C'.param '' ball 0 1 ∧
      e.symm (L.proj z) = z := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have ht := hK ⟨ζ, ball_subset_closedBall hζ, rfl⟩
    rw [hC₁ ζ (ball_subset_closedBall hζ), L.proj_symm ht]
    exact ⟨⟨ζ, hζ, rfl⟩, rfl⟩
  have hpush : ∀ q ∈ N.coarse.off, Sheet.fibreSum L.proj f q = g q := by
    intro q hq
    rw [Sheet.fibreSum_eq_sum (L.finite_fibre q), hf]
    by_cases hball : q ∈ C'.param '' ball 0 1
    · obtain ⟨ζ, hζ, rfl⟩ := hball
      have ht := hK ⟨ζ, ball_subset_closedBall hζ, rfl⟩
      rw [Finset.sum_eq_single (e.symm (C'.param ζ)), indicator_of_mem
        (show e.symm (C'.param ζ) ∈ C₁.param '' ball 0 1 from
          ⟨ζ, hζ, hC₁ ζ (ball_subset_closedBall hζ)⟩), h1 _ hq ⟨ζ, hζ, rfl⟩]
      · intro z hz hne
        refine indicator_of_notMem (fun h => hne ?_) _
        rw [← (hlift z h).2, show L.proj z = C'.param ζ from (L.finite_fibre _).mem_toFinset.1 hz]
      · exact fun h => absurd ((L.finite_fibre _).mem_toFinset.2 (L.proj_symm ht)) h
    · rw [Finset.sum_eq_zero fun z hz => indicator_of_notMem (fun h => hball
        ((show L.proj z = q from (L.finite_fibre _).mem_toFinset.1 hz) ▸ (hlift z h).1)) _]
      refine (h0 q hq fun hcl => hball ?_).symm
      -- a point off the coarse curves in the closed disc is in the open one
      have hne1 : g q = 1 := by
        have hcl' : q ∈ closure (C'.param '' ball 0 1) := by
          obtain ⟨ζ, hζ, rfl⟩ := hcl
          rw [← closure_ball (0 : ℂ) one_ne_zero] at hζ
          exact mem_closure_image C'.continuous_param.continuousAt hζ
        obtain ⟨r, hr, hrn⟩ := ((mem_closure_iff_frequently.1 hcl').and_eventually
          ((N.coarse.isOpen_regionOf q).mem_nhds (mem_connectedComponentIn hq))).exists
        rw [← hg.const q hq r hrn]
        exact h1 r (connectedComponentIn_subset _ _ hrn) hr
      rw [← NICE.interior_image C']
      refine mem_interior.2 ⟨N.coarse.regionOf q, fun r hr => by_contra fun h => ?_,
        N.coarse.isOpen_regionOf q, mem_connectedComponentIn hq⟩
      rw [← hg.const q hq r hr, h0 r (connectedComponentIn_subset _ _ hr) h] at hne1
      exact zero_ne_one hne1
  have hpos : ∀ z, 0 ≤ f z := fun z => hf ▸ indicator_nonneg (fun _ _ => zero_le_one) z
  have hK₁ : IsCompact (C₁.param '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image C₁.continuous_param
  have hsupp : ∀ z ∈ L.pair.off, z ∉ C₁.param '' closedBall 0 1 → f z = 0 := fun z _ hz =>
    hf ▸ indicator_of_notMem (fun h => hz (image_mono ball_subset_closedBall h)) _
  have hfW : ∀ z, L.proj z ∈ N.marked → f z = 0 := fun z hz => hf ▸ indicator_of_notMem (fun h => by
    have := h1 _ (N.marked_subset_coarse_off hz) (hlift z h).1
    rw [hg.marked _ hz] at this
    exact zero_ne_one this) _
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (L.pair.isCurveFamily false)
    (L.pair.isCurveFamily true) L.pair.crosses φ
  have hrc := L.pair.isRegionConstant_of_isDomain hφ
  obtain ⟨x', hx', hpx⟩ := N.refinement.exists_extension _ hx₀
  obtain ⟨y', hy', hpy⟩ := N.refinement.exists_extension _ hy₀
  have h4 := L.hasPictureIndex_fibreSum hx hy hrc hK₁ hsupp hfW hout hμ hφ x' y' hx' hy' hpx hpy
  rw [show N.fine.dartValue (Sheet.fibreSum L.proj f) = N.fine.dartValue g from
      funext fun k => hpush _ (N.off_subset (N.fine.cornerPoint_mem_off k)),
    hi x' y' hx' hy' hpx hpy] at h4
  obtain rfl : μ = 1 := by omega
  exact ⟨f, φ, _, hK₁, hφ, hμ, hpos, hsupp, hfW, hpush, hHas⟩

end Sutured.BalancedDiagram.NicePicture
