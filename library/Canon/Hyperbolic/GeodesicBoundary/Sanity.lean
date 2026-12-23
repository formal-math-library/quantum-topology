/-
Tests for hyperbolic structures with totally geodesic boundary.
-/
import Canon.Hyperbolic.GeodesicBoundary
import Canon.Lemmas.Hyperbolic.CongruenceSpheres
import Canon.Lemmas.Hyperbolic.GeodesicBoundaryHalfSpace
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.HalfSpaceRegions
import Canon.Lemmas.Hyperbolic.SegmentCombination
import Canon.Lemmas.MeasureTheory.DisjointTranslates

/-!
# Tests for hyperbolic structures with totally geodesic boundary

* Example: the closed half-space `{Re z ≤ 0}` with the trivial group.  It is bounded by one plane,
  its volume is infinite, and so is that of every structure with the trivial group on it.
* Example: the same half-space modulo the horizontal translations by the integer multiples of `i`,
  a structure with an infinite cyclic group.
* Example: the region above a congruence family of disjoint hemispheres modulo its stabiliser in
  the congruence group of level `5` of the Picard group, a structure of finite volume whose
  region has infinite volume: the volume is that of the orbit space and not that of the region.
* Non-examples: the whole of `H³` (no boundary), a plane (no interior), a horoball (its boundary
  contains no plane), the region between a plane and an equidistant surface (only a part of its
  boundary is a plane), two half-spaces (not convex), and the empty space.
* Values: on the half-space, and on every simply connected space, the volume of the space is the
  volume of each of its structures; the congruence quotient has finite volume as a space; where
  all structures of a space are isometric, its volume is that of each of them.
* Properties: the group is countable and holds no reflection; the boundary of the region is
  mapped to itself by the group; the volume of a structure is positive and is bounded by that of
  any measurable set containing the region; with the trivial group it is the volume of the region;
  in general it is at most that of a measurable set meeting the
  orbit of every point of the region, and at least that of a measurable part of the region
  disjoint from its translates, so that it is the volume of every fundamental domain; on a
  compact space, the setting of the source, it is finite.
-/

namespace Hyperbolic

namespace GeodesicBoundaryStructure

open Set MeasureTheory
open scoped ENNReal Pointwise

/-! ### The example -/

/-- The closed half-space `Re z ≤ 0`. -/
def halfSpace : Set UpperHalfSpace := {p | p.z.re ≤ 0}

theorem isClosed_halfSpace : IsClosed halfSpace :=
  isClosed_le (Complex.continuous_re.comp UpperHalfSpace.continuous_fst_coord) continuous_const

theorem frontier_halfSpace : frontier halfSpace = verticalPlane :=
  UpperHalfSpace.frontier_re_le 0

/-- The half-space with the trivial group. -/
noncomputable def halfSpaceStructure : GeodesicBoundaryStructure halfSpace where
  domain := halfSpace
  Γ := ⊥
  isClosed := isClosed_halfSpace
  interior_nonempty := ⟨UpperHalfSpace.mk (-1) 1 one_pos,
    mem_interior.2 ⟨{p | p.z.re < 0}, fun _ hp => le_of_lt (α := ℝ) hp,
      isOpen_lt (Complex.continuous_re.comp UpperHalfSpace.continuous_fst_coord) continuous_const,
      by norm_num⟩⟩
  convex _ hp _ hq _ h := UpperHalfSpace.re_le_of_dist_add_eq hp hq h
  frontier_nonempty := by
    rw [frontier_halfSpace]
    exact ⟨UpperHalfSpace.mk 0 1 one_pos, rfl⟩
  exists_plane p hp := by
    refine ⟨1, ?_, ?_⟩ <;> rw [frontier_halfSpace] at * <;> simpa using hp
  image_domain g hg := by
    rw [Subgroup.mem_bot.1 hg]
    exact image_id _
  free g hg _ _ := Subgroup.mem_bot.1 hg
  properlyDiscontinuous _ _ :=
    (finite_singleton (1 : UpperHalfSpace ≃ᵢ UpperHalfSpace)).subset
      fun g hg => Subgroup.mem_bot.1 hg.1
  homeomorph :=
    { toFun := fun x => Quot.mk _ x
      invFun := Quot.lift id (by
        rintro x y ⟨g, hg, h⟩
        rw [Subgroup.mem_bot.1 hg] at h
        exact Subtype.ext h)
      left_inv := fun _ => rfl
      right_inv := fun q => Quot.inductionOn q fun _ => rfl
      continuous_toFun := continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_id }

/-- The half-space has a structure with totally geodesic boundary, whose boundary is one plane. -/
theorem exists_structure_halfSpace :
    ∃ S : GeodesicBoundaryStructure halfSpace, frontier S.domain = verticalPlane :=
  ⟨halfSpaceStructure, frontier_halfSpace⟩

/-- The translation of the plane by `i`. -/
noncomputable def unitShift : ℂ ≃ᵢ ℂ :=
  IsometryEquiv.addRight Complex.I

theorem unitShift_zpow_apply (n : ℤ) (z : ℂ) : (unitShift ^ n) z = z + (n : ℂ) * Complex.I := by
  induction n using Int.induction_on generalizing z with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, IsometryEquiv.mul_apply, ih]
    show z + Complex.I + _ = _
    push_cast
    ring
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, IsometryEquiv.mul_apply, ih]
    show z + -Complex.I + _ = _
    push_cast
    ring

/-- Example: the half-space modulo the translations by the multiples of `i`, which carry its
boundary plane to itself. -/
theorem exists_structure_halfSpace_cyclic :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : GeodesicBoundaryStructure M),
      S.domain = halfSpace ∧ S.Γ ≠ ⊥ ∧ planar unitShift ∈ S.Γ := by
  have hz : ∀ f ∈ Subgroup.zpowers unitShift, ∀ z : ℂ, f z = z → f = 1 := by
    rintro _ ⟨n, rfl⟩ z h
    simp only [unitShift_zpow_apply, add_eq_left, mul_eq_zero, Complex.I_ne_zero, or_false,
      Int.cast_eq_zero] at h
    simp [h]
  have hfin : ∀ (w : ℂ) (ρ : ℝ), {f : ℂ ≃ᵢ ℂ | f ∈ Subgroup.zpowers unitShift ∧
      (f '' Metric.closedBall w ρ ∩ Metric.closedBall w ρ).Nonempty}.Finite := by
    intro w ρ
    refine ((finite_Icc (-⌈2 * ρ⌉) ⌈2 * ρ⌉).image (unitShift ^ ·)).subset ?_
    rintro _ ⟨⟨n, rfl⟩, _, ⟨u, hu, rfl⟩, hv⟩
    refine ⟨n, ?_, rfl⟩
    have h := (dist_triangle_right ((unitShift ^ n) u) u w).trans
      (add_le_add (Metric.mem_closedBall.1 hv) (Metric.mem_closedBall.1 hu))
    rw [unitShift_zpow_apply, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_intCast] at h
    have h' : |(n : ℝ)| ≤ (⌈2 * ρ⌉ : ℝ) := le_trans h (by linarith [Int.le_ceil (2 * ρ)])
    obtain ⟨h1, h2⟩ := abs_le.1 h'
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  let Γ := (Subgroup.zpowers unitShift).map planar
  refine ⟨Quot fun x y : halfSpace => ∃ g ∈ Γ, g (x : UpperHalfSpace) = (y : UpperHalfSpace),
    inferInstance,
    { domain := halfSpace
      Γ := Γ
      isClosed := isClosed_halfSpace
      interior_nonempty := halfSpaceStructure.interior_nonempty
      convex := halfSpaceStructure.convex
      frontier_nonempty := halfSpaceStructure.frontier_nonempty
      exists_plane := halfSpaceStructure.exists_plane
      image_domain := ?_
      free := eq_one_of_mem_map_planar_of_fixed hz
      properlyDiscontinuous := finite_map_planar_closedBall_inter hfin
      homeomorph := Homeomorph.refl _ }, rfl, ?_, ?_⟩
  · have key : ∀ (n : ℤ) (p : UpperHalfSpace),
        (planar (unitShift ^ n) p).z.re = p.z.re := fun n p => by
      rw [planar_apply_z, unitShift_zpow_apply]
      simp
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine Subset.antisymm ?_ fun p hp => ⟨planar (unitShift ^ (-n)) p, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (key n p).trans_le hp
    · exact (key (-n) p).trans_le hp
    · show planar (unitShift ^ n) (planar (unitShift ^ (-n)) p) = p
      rw [← IsometryEquiv.mul_apply, ← map_mul, ← zpow_add, add_neg_cancel, zpow_zero, map_one]
      rfl
  · intro h
    have h1 : planar unitShift ∈ Γ := ⟨_, Subgroup.mem_zpowers _, rfl⟩
    rw [show Γ = ⊥ from h, Subgroup.mem_bot, ← map_one planar] at h1
    have h2 := DFunLike.congr_fun (planar_injective h1) 0
    simp [unitShift] at h2
  · exact ⟨_, Subgroup.mem_zpowers _, rfl⟩

/-- The region above the congruence family of hemispheres, with its stabiliser. -/
noncomputable def congruenceStructure :
    GeodesicBoundaryStructure (Quot fun x y : CongruenceSpheres.domain =>
      ∃ g ∈ CongruenceSpheres.stabilizer, g (x : UpperHalfSpace) = (y : UpperHalfSpace)) where
  domain := CongruenceSpheres.domain
  Γ := CongruenceSpheres.stabilizer
  isClosed := CongruenceSpheres.isClosed_domain
  interior_nonempty := ⟨UpperHalfSpace.mk 0 2 two_pos,
    CongruenceSpheres.mem_interior_domain_of_one_lt_t one_lt_two⟩
  convex _ hp _ hq _ h := CongruenceSpheres.domain_convex hp hq h
  frontier_nonempty := CongruenceSpheres.frontier_domain_nonempty
  exists_plane _ hp := CongruenceSpheres.exists_isometry_of_mem_frontier hp
  image_domain _ hg := hg.2
  free g hg p h := Picard.eq_one_of_mem_isomGamma_of_fixed g
    (CongruenceSpheres.levelFive_le_isomGamma hg.1) p h
  properlyDiscontinuous c r := (Picard.finite_closedBall_inter c r).subset
    fun _ hg => ⟨CongruenceSpheres.levelFive_le_isomGamma hg.1.1, hg.2⟩
  homeomorph := Homeomorph.refl _

/-- Example: a structure with a nontrivial group whose volume is finite while its region has
infinite volume. -/
theorem exists_structure_finite_volume :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : GeodesicBoundaryStructure M),
      S.Γ ≠ ⊥ ∧ S.volume < ⊤ ∧ volume S.domain = ⊤ := by
  obtain ⟨V, hV, hle⟩ := CongruenceSpheres.exists_volume_bound
  exact ⟨_, inferInstance, congruenceStructure, CongruenceSpheres.stabilizer_ne_bot,
    lt_of_le_of_lt (iSup₂_le fun B hB => hle B hB.1 hB.2.1 hB.2.2) hV,
    CongruenceSpheres.volume_domain⟩

variable {M : Type*} [TopologicalSpace M] (S : GeodesicBoundaryStructure M)

/-- With the trivial group the volume is the volume of the region. -/
theorem volume_of_bot (h : S.Γ = ⊥) : S.volume = volume S.domain := by
  refine le_antisymm (iSup₂_le fun B hB => measure_mono hB.2.1) ?_
  refine le_iSup₂_of_le S.domain ⟨S.isClosed.measurableSet, subset_rfl, fun g hg hne => ?_⟩ le_rfl
  rw [h, Subgroup.mem_bot] at hg
  exact absurd hg hne

/-- The volume is at most the volume of a measurable set containing the region. -/
theorem volume_le {A : Set UpperHalfSpace} (h : S.domain ⊆ A) : S.volume ≤ volume A :=
  iSup₂_le fun _ hB => measure_mono (hB.2.1.trans h)

/-- The half-space has infinite volume. -/
theorem volume_halfSpace : halfSpaceStructure.volume = ⊤ := by
  rw [volume_of_bot _ rfl]
  change volume halfSpace = ⊤
  by_contra hne
  set L : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ) with hL
  set r := UpperHalfSpace.similarity L 1 one_pos 0 with hr
  have hcover : (univ : Set UpperHalfSpace) ⊆ halfSpace ∪ r '' halfSpace := by
    intro p _
    rcases le_total p.z.re 0 with hp | hp
    · exact Or.inl hp
    · refine Or.inr ⟨UpperHalfSpace.mk (-(starRingEnd ℂ) p.z) p.t p.2, (show (-(starRingEnd ℂ) p.z).re ≤ 0 by simpa using hp), ?_⟩
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change (r (UpperHalfSpace.mk (-(starRingEnd ℂ) p.z) p.t p.2)).z = p.z
        rw [hr, UpperHalfSpace.similarity_apply_z]
        simp [hL, UpperHalfSpace.mk, UpperHalfSpace.z]
      · change (r (UpperHalfSpace.mk (-(starRingEnd ℂ) p.z) p.t p.2)).t = p.t
        rw [hr, UpperHalfSpace.similarity_apply_t, one_mul]
        rfl
  have h := (measure_mono hcover).trans (measure_union_le (μ := volume) halfSpace (r '' halfSpace))
  rw [UpperHalfSpace.volume_univ, UpperHalfSpace.volume_image_isometryEquiv] at h
  exact ENNReal.add_ne_top.2 ⟨hne, hne⟩ (top_le_iff.1 h)

/-! ### Non-examples -/

/-- The boundary is not empty: the region is never the whole of `H³`. -/
theorem domain_ne_univ : S.domain ≠ univ := by
  intro h
  have := S.frontier_nonempty
  rw [h, frontier_univ] at this
  exact this.ne_empty rfl

/-- The region is never empty. -/
theorem domain_ne_empty : S.domain ≠ ∅ := by
  intro h
  have := S.interior_nonempty
  rw [h, interior_empty] at this
  exact this.ne_empty rfl

/-- The group acts freely, so it holds no reflection: complex conjugation of the horizontal
coordinate, which fixes the points over the real axis, is never in it. -/
theorem conj_not_mem : planar Complex.conjLIE.toIsometryEquiv ∉ S.Γ := by
  intro h
  have h1 := S.free _ h (UpperHalfSpace.mk 0 1 one_pos)
    ((planar_apply_eq_self_iff _ _).2 (map_zero Complex.conjLIE))
  rw [← map_one planar] at h1
  have h2 := DFunLike.congr_fun (planar_injective h1) Complex.I
  simp at h2
  exact absurd (congrArg Complex.im h2) (by norm_num)

/-- The group acts properly discontinuously, so it is countable. -/
theorem countable_group : Countable S.Γ := by
  set c := UpperHalfSpace.mk 0 1 one_pos
  refine Set.countable_coe_iff.2 ((countable_iUnion fun n : ℕ =>
    (S.properlyDiscontinuous c n).countable).mono fun g hg => mem_iUnion.2 ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (dist (g c) c)
  exact ⟨n, hg, g c, ⟨c, Metric.mem_closedBall_self n.cast_nonneg, rfl⟩, Metric.mem_closedBall.2 hn⟩

/-- A measurable part of the region that is disjoint from its translates has at most the volume
of the structure. -/
theorem le_volume {B : Set UpperHalfSpace} (hBm : MeasurableSet B) (hBD : B ⊆ S.domain)
    (hB : ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' B) B) : volume B ≤ S.volume :=
  le_iSup₂ (f := fun B _ => volume B) B ⟨hBm, hBD, hB⟩

/-- The volume is positive: a small ball inside the region is disjoint from its translates. -/
theorem volume_pos : 0 < S.volume := by
  obtain ⟨c, hc⟩ := S.interior_nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  set F := {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
    g ∈ S.Γ ∧ (g '' Metric.closedBall c 1 ∩ Metric.closedBall c 1).Nonempty} \ {1} with hF
  have hFfin : F.Finite := (S.properlyDiscontinuous c 1).sdiff
  have hmove : ∀ g ∈ F, 0 < dist (g c) c :=
    fun g hg => dist_pos.2 fun h => hg.2 (S.free g hg.1.1 c h)
  obtain ⟨δ, hδ, hδF⟩ : ∃ δ > (0 : ℝ), ∀ g ∈ F, δ ≤ dist (g c) c := by
    rcases F.eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, fun g hg => absurd (hE ▸ hg) (notMem_empty g)⟩
    · obtain ⟨g, hg, hmin⟩ := F.exists_min_image (fun g => dist (g c) c) hFfin hne
      exact ⟨_, hmove g hg, hmin⟩
  set r := min ε (min 1 (δ / 2)) with hr
  have hr0 : 0 < r := lt_min hε (lt_min one_pos (half_pos hδ))
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hr0))
    (S.le_volume (B := Metric.ball c r) measurableSet_ball
      ((Metric.ball_subset_ball (min_le_left _ _)).trans (hball.trans interior_subset))
      fun g hg hne => Set.disjoint_left.2 ?_)
  rintro _ ⟨p, hp, rfl⟩ hgp
  rw [Metric.mem_ball] at hp hgp
  have hgF : g ∈ F := ⟨⟨hg, g p, ⟨p, Metric.mem_closedBall.2 (hp.le.trans hr1), rfl⟩,
    Metric.mem_closedBall.2 (hgp.le.trans hr1)⟩, hne⟩
  have h1 := dist_triangle (g c) (g p) c
  rw [g.dist_eq, dist_comm c p] at h1
  linarith [hδF g hgF]

/-- The volume is at most that of any measurable set meeting the orbit of every point of the
region: it is the volume of the orbit space and not that of the region. -/
theorem volume_le_of_covers {F : Set UpperHalfSpace} (hF : MeasurableSet F)
    (hcov : ∀ p ∈ S.domain, ∃ g ∈ S.Γ, g p ∈ F) : S.volume ≤ volume F := by
  have := countable_group S
  have : MeasurableConstSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.continuous.measurable⟩
  have : SMulInvariantMeasure S.Γ UpperHalfSpace (volume : Measure UpperHalfSpace) :=
    ⟨fun g _ hs => (UpperHalfSpace.measurePreserving_isometryEquiv g.1).measure_preimage
      hs.nullMeasurableSet⟩
  refine iSup₂_le fun B hB => ?_
  have hB' : ∀ g : S.Γ, g ≠ 1 → Disjoint (g • B) B :=
    fun g hg => hB.2.2 g g.2 fun h => hg (Subtype.ext h)
  have hsub : B ⊆ ⋃ g : S.Γ, B ∩ g⁻¹ • F := by
    intro q hq
    obtain ⟨g, hg, hgq⟩ := hcov q (hB.2.1 hq)
    exact mem_iUnion.2 ⟨⟨g, hg⟩, hq, Set.mem_inv_smul_set_iff.2 hgq⟩
  calc volume B ≤ volume (⋃ g : S.Γ, B ∩ g⁻¹ • F) := measure_mono hsub
    _ ≤ ∑' g : S.Γ, volume (B ∩ g⁻¹ • F) := measure_iUnion_le _
    _ = ∑' g : S.Γ, volume (g • B ∩ F) := tsum_congr fun g => measure_inter_inv_smul _ g B F
    _ = volume (⋃ g : S.Γ, g • B ∩ F) := by
        refine (measure_iUnion ?_ fun g => (hB.1.const_smul g).inter hF).symm
        exact fun g h hgh => ((Set.pairwise_disjoint_smul_of_forall_ne_one hB') hgh).mono
          inter_subset_left inter_subset_left
    _ ≤ volume F := measure_mono (iUnion_subset fun g => inter_subset_right)

/-- The structures of the source, on compact spaces, have finite volume: finitely many balls meet
the orbit of every point of the region. -/
theorem volume_lt_top_of_compactSpace [CompactSpace M] : S.volume < ⊤ := by
  set rel := fun x y : S.domain => ∃ g ∈ S.Γ, g (x : UpperHalfSpace) = (y : UpperHalfSpace)
  have hequiv : Equivalence rel := by
    refine ⟨fun x => ⟨1, one_mem _, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨g, hg, h⟩
      exact ⟨g⁻¹, inv_mem hg, by rw [← h]; exact g.symm_apply_apply _⟩
    · rintro x y z ⟨g, hg, h⟩ ⟨k, hk, h'⟩
      exact ⟨k * g, mul_mem hk hg, by rw [IsometryEquiv.mul_apply, h, h']⟩
  have hq : CompactSpace (Quot rel) := S.homeomorph.compactSpace
  let U : S.domain → Set (Quot rel) := fun c => Quot.mk rel '' {x | dist (x : UpperHalfSpace) c < 1}
  have hU : ∀ c, IsOpen (U c) := by
    intro c
    rw [isOpen_coinduced]
    have e : Quot.mk rel ⁻¹' U c =
        ⋃ g : S.Γ, {y : S.domain | dist ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) y.1) c < 1} := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨g, hg, h⟩ := hequiv.eqvGen_iff.1 (Quot.eqvGen_exact hxy.symm)
        refine mem_iUnion.2 ⟨⟨g, hg⟩, ?_⟩
        show dist (g y.1) c < 1
        rw [h]
        exact hx
      · intro hy
        obtain ⟨g, hg⟩ := mem_iUnion.1 hy
        have hgy : (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) y.1 ∈ S.domain := by
          have := mem_image_of_mem (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) y.2
          rwa [S.image_domain g g.2] at this
        exact ⟨⟨_, hgy⟩, hg, (Quot.sound ⟨g, g.2, rfl⟩).symm⟩
    rw [e]
    exact isOpen_iUnion fun g => isOpen_lt
      (((g : UpperHalfSpace ≃ᵢ UpperHalfSpace).continuous.comp continuous_subtype_val).dist
        continuous_const) continuous_const
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun q _ => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact mem_iUnion.2 ⟨x, x, by simp, rfl⟩
  set K := ⋃ c ∈ t, Metric.closedBall (c : UpperHalfSpace) 1 with hK
  have hKc : IsCompact K := t.isCompact_biUnion fun c _ => isCompact_closedBall _ _
  refine lt_of_le_of_lt (S.volume_le_of_covers hKc.measurableSet fun p hp => ?_) hKc.measure_lt_top
  obtain ⟨c, hc, x, hx, hxp⟩ := mem_iUnion₂.1 (ht (mem_univ (Quot.mk rel ⟨p, hp⟩)))
  obtain ⟨g, hg, h⟩ := hequiv.eqvGen_iff.1 (Quot.eqvGen_exact hxp.symm)
  refine ⟨g, hg, mem_iUnion₂.2 ⟨c, hc, ?_⟩⟩
  rw [show g p = x.1 from h, Metric.mem_closedBall]
  exact le_of_lt hx

/-- A compact space with a structure has finite volume, so the infimum is not the default `⊤`. -/
theorem geodesicBoundaryVolume_lt_top [CompactSpace M]
    (h : Nonempty (GeodesicBoundaryStructure M)) : Hyperbolic.geodesicBoundaryVolume M < ⊤ :=
  h.elim fun S => lt_of_le_of_lt (iInf_le _ S) (volume_lt_top_of_compactSpace S)

/-- A fundamental domain attains the supremum: a measurable part of the region that meets the orbit
of every point of it and is disjoint from its translates has exactly the volume of the structure,
so the volume is that of the orbit space. -/
theorem volume_eq_of_fundamentalDomain {F : Set UpperHalfSpace} (hF : MeasurableSet F)
    (hFD : F ⊆ S.domain) (hdisj : ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' F) F)
    (hcov : ∀ p ∈ S.domain, ∃ g ∈ S.Γ, g p ∈ F) : S.volume = volume F :=
  le_antisymm (volume_le_of_covers S hF hcov) (le_volume S hF hFD hdisj)

/-- Two fundamental domains of one structure have the same volume. -/
theorem volume_eq_volume_of_fundamentalDomains {F F' : Set UpperHalfSpace} (hF : MeasurableSet F)
    (hF' : MeasurableSet F') (hFD : F ⊆ S.domain) (hFD' : F' ⊆ S.domain)
    (hdisj : ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' F) F)
    (hdisj' : ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' F') F')
    (hcov : ∀ p ∈ S.domain, ∃ g ∈ S.Γ, g p ∈ F) (hcov' : ∀ p ∈ S.domain, ∃ g ∈ S.Γ, g p ∈ F') :
    volume F = volume F' :=
  (volume_eq_of_fundamentalDomain S hF hFD hdisj hcov).symm.trans
    (volume_eq_of_fundamentalDomain S hF' hFD' hdisj' hcov')

/-- The empty space has no structure with totally geodesic boundary. -/
theorem isEmpty_structure [IsEmpty M] : IsEmpty (GeodesicBoundaryStructure M) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨p, hp⟩ := S.interior_nonempty
  exact isEmptyElim (S.homeomorph.symm (Quot.mk _ ⟨p, interior_subset hp⟩))

/-- The volume of the empty space is the default `⊤`. -/
theorem geodesicBoundaryVolume_of_isEmpty [IsEmpty M] :
    Hyperbolic.geodesicBoundaryVolume M = ⊤ := by
  have := isEmpty_structure (M := M)
  exact iInf_of_empty _

/-- The boundary planes belong to the region. -/
theorem frontier_subset_domain : frontier S.domain ⊆ S.domain :=
  S.isClosed.frontier_subset

/-- The region is never a plane. -/
theorem domain_ne_verticalPlane : S.domain ≠ verticalPlane := by
  intro h
  obtain ⟨p, hp⟩ := S.interior_nonempty
  rw [h] at hp
  have hsub : verticalPlane ⊆ halfSpace := fun q hq => le_of_eq (α := ℝ) hq
  have hp' : p ∈ frontier halfSpace := by
    rw [frontier_halfSpace]
    exact interior_subset hp
  exact hp'.2 (interior_mono hsub hp)

theorem frontier_horoball_subset :
    frontier {p : UpperHalfSpace | 1 ≤ p.t} ⊆ {p | p.t = 1} :=
  (frontier_le_subset_eq continuous_const UpperHalfSpace.continuous_snd_coord).trans fun _ h => Eq.symm h

/-- The horosphere `t = 1` contains no plane: three points of a line of the plane would be three
points of the horosphere whose distances add up. -/
theorem not_image_verticalPlane_subset (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ¬ g '' verticalPlane ⊆ {p | p.t = 1} := by
  intro h
  have hmem : ∀ (u : ℝ) (hu : 0 < u), (g (UpperHalfSpace.mk 0 u hu)).t = 1 := fun u hu => h ⟨_, rfl, rfl⟩
  have hadd : dist (UpperHalfSpace.mk 0 1 one_pos) (UpperHalfSpace.mk 0 4 four_pos) =
      dist (UpperHalfSpace.mk 0 1 one_pos) (UpperHalfSpace.mk 0 2 two_pos) + dist (UpperHalfSpace.mk 0 2 two_pos) (UpperHalfSpace.mk 0 4 four_pos) := by
    change UpperHalfSpace.hyperbolicDist _ _ = UpperHalfSpace.hyperbolicDist _ _ +
      UpperHalfSpace.hyperbolicDist _ _
    have e : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        UpperHalfSpace.hyperbolicDist (UpperHalfSpace.mk 0 a ha) (UpperHalfSpace.mk 0 b hb) = |Real.log a - Real.log b| :=
      fun a b ha hb => HalfSpaceAux.rawDist_vertical 0 ha hb
    rw [e, e, e, Real.log_one, show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul two_ne_zero two_ne_zero]
    have := Real.log_pos one_lt_two
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
    ring
  rw [← g.dist_eq, ← g.dist_eq (UpperHalfSpace.mk 0 1 one_pos) (UpperHalfSpace.mk 0 2 two_pos),
    ← g.dist_eq (UpperHalfSpace.mk 0 2 two_pos) (UpperHalfSpace.mk 0 4 four_pos)] at hadd
  have hd : ∀ p q : UpperHalfSpace, p.t = 1 → q.t = 1 →
      dist p q = 2 * Real.arsinh (‖p.z - q.z‖ / 2) := by
    intro p q hp hq
    change UpperHalfSpace.hyperbolicDist p q = _
    simp [UpperHalfSpace.hyperbolicDist, hp, hq, Complex.norm_def]
  have hne : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b), a ≠ b →
      0 < ‖(g (UpperHalfSpace.mk 0 a ha)).z - (g (UpperHalfSpace.mk 0 b hb)).z‖ := by
    intro a b ha hb hab
    refine norm_pos_iff.2 (sub_ne_zero.2 fun he => hab ?_)
    have h' : g (UpperHalfSpace.mk 0 a ha) = g (UpperHalfSpace.mk 0 b hb) :=
      Subtype.ext (Prod.ext he ((hmem a ha).trans (hmem b hb).symm))
    exact congrArg UpperHalfSpace.t (g.injective h')
  rw [hd _ _ (hmem 1 one_pos) (hmem 4 four_pos), hd _ _ (hmem 1 one_pos) (hmem 2 two_pos),
    hd _ _ (hmem 2 two_pos) (hmem 4 four_pos)] at hadd
  set a := ‖(g (UpperHalfSpace.mk 0 1 one_pos)).z - (g (UpperHalfSpace.mk 0 2 two_pos)).z‖ / 2 with ha
  set b := ‖(g (UpperHalfSpace.mk 0 2 two_pos)).z - (g (UpperHalfSpace.mk 0 4 four_pos)).z‖ / 2 with hb
  set c := ‖(g (UpperHalfSpace.mk 0 1 one_pos)).z - (g (UpperHalfSpace.mk 0 4 four_pos)).z‖ / 2 with hc
  have ha0 : 0 < a := div_pos (hne _ _ _ _ (by norm_num)) two_pos
  have hb0 : 0 < b := div_pos (hne _ _ _ _ (by norm_num)) two_pos
  have hcab : c ≤ a + b := by
    have := norm_sub_le_norm_sub_add_norm_sub (g (UpperHalfSpace.mk 0 1 one_pos)).z (g (UpperHalfSpace.mk 0 2 two_pos)).z
      (g (UpperHalfSpace.mk 0 4 four_pos)).z
    rw [ha, hb, hc]
    linarith
  have hlt : a + b < Real.sinh (Real.arsinh a + Real.arsinh b) := by
    rw [Real.sinh_add, Real.sinh_arsinh, Real.sinh_arsinh]
    have h1 : 1 < Real.cosh (Real.arsinh b) :=
      Real.one_lt_cosh.2 (by simpa using hb0.ne')
    have h2 : 1 < Real.cosh (Real.arsinh a) :=
      Real.one_lt_cosh.2 (by simpa using ha0.ne')
    nlinarith
  have : Real.arsinh a + Real.arsinh b = Real.arsinh c := by linarith
  rw [this, Real.sinh_arsinh] at hlt
  linarith

/-- The region is never a horoball. -/
theorem domain_ne_horoball : S.domain ≠ {p | 1 ≤ p.t} := by
  intro h
  obtain ⟨p, hp⟩ := S.frontier_nonempty
  obtain ⟨g, -, hg⟩ := S.exists_plane p hp
  rw [h] at hg
  exact not_image_verticalPlane_subset g (hg.trans frontier_horoball_subset)

/-- The region is never the union of two half-spaces: it contains the geodesic between any two of
its points, here the semicircle through `(±2, 1)` and `(0, √5)`. -/
theorem domain_ne_twoHalfSpaces : S.domain ≠ {p | 1 ≤ |p.z.re|} := by
  intro h
  have h5 : (0 : ℝ) < √5 := by positivity
  have hp : ∀ (u : ℝ), u ^ 2 = 4 → UpperHalfSpace.mk (u : ℂ) 1 one_pos ∈ S.domain := by
    intro u hu
    rw [h]
    change 1 ≤ |(u : ℂ).re|
    rw [Complex.ofReal_re]
    nlinarith [abs_nonneg u, sq_abs u]
  have key := S.convex (UpperHalfSpace.mk ((-2 : ℝ) : ℂ) 1 one_pos) (hp _ (by norm_num))
    (UpperHalfSpace.mk ((2 : ℝ) : ℂ) 1 one_pos) (hp _ (by norm_num)) (UpperHalfSpace.mk 0 (√5) h5) ?_
  · rw [h] at key
    change 1 ≤ |(0 : ℂ).re| at key
    norm_num at key
  have hsq : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hcosh : ∀ p q : UpperHalfSpace, Real.cosh (dist p q) =
      1 + (Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * p.t * q.t) :=
    fun p q => HalfSpaceAux.cosh_rawDist p.z q.z p.2 q.2
  set d₁ := dist (UpperHalfSpace.mk ((-2 : ℝ) : ℂ) 1 one_pos) (UpperHalfSpace.mk 0 (√5) h5)
  set d₂ := dist (UpperHalfSpace.mk 0 (√5) h5) (UpperHalfSpace.mk ((2 : ℝ) : ℂ) 1 one_pos)
  have e1 : Real.cosh d₁ = √5 := by
    rw [hcosh]
    simp only [UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t]
    simp [Complex.normSq]
    field_simp
    nlinarith
  have e2 : Real.cosh d₂ = √5 := by
    rw [hcosh]
    simp only [UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t]
    simp [Complex.normSq]
    field_simp
    nlinarith
  have e12 : d₁ = d₂ := Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg (e1.trans e2.symm)
  refine Real.cosh_strictMonoOn.injOn (add_nonneg dist_nonneg dist_nonneg) dist_nonneg ?_
  change Real.cosh (d₁ + d₂) = _
  have hs := Real.cosh_sq d₁
  rw [← e12, ← two_mul, Real.cosh_two_mul, e1, hcosh]
  simp only [UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t]
  simp [Complex.normSq]
  rw [e1] at hs
  nlinarith

/-- The region between a plane and an equidistant surface is never the region of a structure,
although it is convex and its boundary contains a plane: no plane through a point of the
equidistant surface lies in the boundary. -/
theorem domain_ne_slab : S.domain ≠ {p | -p.t ≤ p.z.re ∧ p.z.re ≤ 0} := by
  intro h
  have hre : Continuous fun p : UpperHalfSpace => p.z.re :=
    Complex.continuous_re.comp UpperHalfSpace.continuous_fst_coord
  have hsub : ∀ p ∈ frontier S.domain, p.z.re / p.t = -1 ∨ p.z.re / p.t = 0 := by
    intro p hp
    have hmem := frontier_subset_domain S hp
    rw [h] at hmem
    rcases eq_or_lt_of_le hmem.1 with h1 | h1
    · exact Or.inl (by rw [← h1, neg_div, div_self p.t_pos.ne'])
    · rcases eq_or_lt_of_le hmem.2 with h2 | h2
      · exact Or.inr (by rw [h2, zero_div])
      · refine absurd (mem_interior.2 ⟨{q | -q.t < q.z.re ∧ q.z.re < 0}, ?_, ?_, h1, h2⟩) hp.2
        · rw [h]
          exact fun q hq => ⟨hq.1.le, hq.2.le⟩
        · exact (isOpen_lt UpperHalfSpace.continuous_snd_coord.neg hre).inter
            (isOpen_lt hre continuous_const)
  set p := UpperHalfSpace.mk (-1) 1 one_pos with hpdef
  have hp : p ∈ frontier S.domain := by
    refine ⟨subset_closure ?_, fun hint => ?_⟩
    · rw [h]
      exact ⟨by simp [hpdef], by simp [hpdef]⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage
        (f := fun s : ℝ => UpperHalfSpace.mk (-1 - s) 1 one_pos)
        (((continuous_const.sub Complex.continuous_ofReal).prodMk continuous_const).subtype_mk _)) 0
        (by simpa [hpdef] using hint)
      have h1 := interior_subset (hball (show ε / 2 ∈ Metric.ball 0 ε by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        linarith))
      rw [h] at h1
      have h2 := h1.1
      simp only [UpperHalfSpace.mk_t, UpperHalfSpace.mk_z, Complex.sub_re, Complex.neg_re,
        Complex.one_re, Complex.ofReal_re] at h2
      linarith
  obtain ⟨g, ⟨m, hm, hgm⟩, hg⟩ := S.exists_plane p hp
  have hmt := m.t_pos
  set a := UpperHalfSpace.mk m.z (m.t / 2) (half_pos hmt)
  set b := UpperHalfSpace.mk m.z (2 * m.t) (by positivity)
  have hd : ∀ (u v : ℝ) (hu : 0 < u) (hv : 0 < v),
      dist (UpperHalfSpace.mk m.z u hu) (UpperHalfSpace.mk m.z v hv) = |Real.log u - Real.log v| :=
    fun u v hu hv => HalfSpaceAux.rawDist_vertical m.z hu hv
  have hL := Real.log_pos one_lt_two
  have h1 : dist a m = Real.log 2 := by
    rw [show m = UpperHalfSpace.mk m.z m.t hmt from rfl, hd, Real.log_div hmt.ne' two_ne_zero]
    simp [abs_of_pos hL]
  have h2 : dist m b = Real.log 2 := by
    rw [show m = UpperHalfSpace.mk m.z m.t hmt from rfl, hd, Real.log_mul two_ne_zero hmt.ne']
    simp [abs_of_pos hL]
  have h3 : dist a b = 2 * Real.log 2 := by
    rw [hd, Real.log_mul two_ne_zero hmt.ne', Real.log_div hmt.ne' two_ne_zero,
      show Real.log m.t - Real.log 2 - (Real.log 2 + Real.log m.t) = -(2 * Real.log 2) by ring,
      abs_neg, abs_of_pos (by positivity)]
  have hk := UpperHalfSpace.sinh_dist_mul_re_div_t (p := g a) (q := g b) (x := g m)
    (by rw [g.dist_eq, g.dist_eq, g.dist_eq, h1, h2, h3]; ring)
  rw [g.dist_eq, g.dist_eq, g.dist_eq, h1, h2, h3, hgm, Real.sinh_two_mul] at hk
  have hf : p.z.re / p.t = -1 := by simp [hpdef]
  rw [hf] at hk
  have hs := Real.sinh_pos_iff.2 hL
  have hc := Real.one_lt_cosh.2 hL.ne'
  have ha := hsub (g a) (hg ⟨a, hm, rfl⟩)
  have hb := hsub (g b) (hg ⟨b, hm, rfl⟩)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hk <;> nlinarith

/-- The volume of a space is at most that of each of its structures. -/
theorem geodesicBoundaryVolume_le : Hyperbolic.geodesicBoundaryVolume M ≤ S.volume :=
  iInf_le _ S

/-- An isometry of `H³` carrying one structure onto another preserves the volume. -/
theorem volume_eq_of_isometry {N : Type*} [TopologicalSpace N] (T : GeodesicBoundaryStructure N)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (hd : T.domain = g '' S.domain)
    (hΓ : ∀ k, k ∈ T.Γ ↔ g⁻¹ * k * g ∈ S.Γ) : T.volume = S.volume := by
  have himage : ∀ (e : UpperHalfSpace ≃ᵢ UpperHalfSpace) (B : Set UpperHalfSpace),
      MeasurableSet B → MeasurableSet (e '' B) := fun e B hB =>
    e.toHomeomorph.measurableEmbedding.measurableSet_image.2 hB
  refine le_antisymm (iSup₂_le fun B hB => ?_) (iSup₂_le fun B hB => ?_)
  · rw [← UpperHalfSpace.volume_image_isometryEquiv g.symm B]
    refine S.le_volume (himage _ B hB.1) ?_ fun k hk hne => ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hd.subset (hB.2.1 hx)
      simpa using hy
    · have hk' : g * k * g⁻¹ ∈ T.Γ := (hΓ _).2 (by simpa [mul_assoc] using hk)
      have hd' := hB.2.2 _ hk' (by simpa using hne)
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hxy⟩
      refine Set.disjoint_left.1 hd' ⟨x, hx, rfl⟩ ?_
      show g (k (g.symm x)) ∈ B
      rw [← hxy, g.apply_symm_apply]
      exact hy
  · rw [← UpperHalfSpace.volume_image_isometryEquiv g B]
    refine T.le_volume (himage _ B hB.1) ((image_mono hB.2.1).trans hd.ge) fun k hk hne => ?_
    have hd' := hB.2.2 _ ((hΓ k).1 hk) fun h => hne <| by
      simpa [mul_assoc] using congrArg (fun u => g * u * g⁻¹) h
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hxy⟩
    refine Set.disjoint_left.1 hd' ⟨x, hx, rfl⟩ ?_
    show g.symm (k (g x)) ∈ B
    rw [← hxy, g.symm_apply_apply]
    exact hy

/-- The source's volume: where all structures on a space are isometric to one of them, as Mostow
rigidity gives for compact ones, the volume of the space is the volume of that structure. -/
theorem geodesicBoundaryVolume_eq_of_rigid
    (h : ∀ T : GeodesicBoundaryStructure M, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      T.domain = g '' S.domain ∧ ∀ k, k ∈ T.Γ ↔ g⁻¹ * k * g ∈ S.Γ) :
    Hyperbolic.geodesicBoundaryVolume M = S.volume :=
  le_antisymm (geodesicBoundaryVolume_le S) <| le_iInf fun T => by
    obtain ⟨g, hd, hΓ⟩ := h T
    rw [volume_eq_of_isometry S T g hd hΓ]

/-- Frontier points go to frontier points: the boundary planes are permuted by the group. -/
theorem image_frontier {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ) :
    g '' frontier S.domain = frontier S.domain := by
  have := g.toHomeomorph.image_frontier S.domain
  simpa [S.image_domain g hg] using this

/-- The volume of the half-space as a manifold with totally geodesic boundary is the volume of
its structure, which is infinite: the infimum runs over a non-empty family of structures and all of
them have that volume. -/
theorem geodesicBoundaryVolume_halfSpace :
    Hyperbolic.geodesicBoundaryVolume halfSpace = halfSpaceStructure.volume ∧
      halfSpaceStructure.volume = ⊤ :=
  geodesicBoundaryVolume_re_le 0 halfSpaceStructure

/-- The congruence quotient has finite volume as a manifold with totally geodesic boundary. -/
theorem geodesicBoundaryVolume_congruence_lt_top :
    Hyperbolic.geodesicBoundaryVolume (Quot fun x y : CongruenceSpheres.domain =>
      ∃ g ∈ CongruenceSpheres.stabilizer, g (x : UpperHalfSpace) = (y : UpperHalfSpace)) < ⊤ := by
  obtain ⟨V, hV, hle⟩ := CongruenceSpheres.exists_volume_bound
  exact lt_of_le_of_lt (geodesicBoundaryVolume_le congruenceStructure)
    (lt_of_le_of_lt (iSup₂_le fun B hB => hle B hB.1 hB.2.1 hB.2.2) hV)

end GeodesicBoundaryStructure

end Hyperbolic
