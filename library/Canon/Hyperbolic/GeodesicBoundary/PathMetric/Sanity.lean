/-
Tests for the path metric, completeness and holonomy of hyperbolic manifolds with boundary.
-/
import Canon.Hyperbolic.GeodesicBoundary.Atlas.Sanity
import Canon.Hyperbolic.GeodesicBoundary.PathMetric
import Canon.Lemmas.CompleteStructure.DevelopingMap
import Canon.Lemmas.GeodesicBoundary.Forward
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Published3.Geometry.InducedLength

/-!
# Tests for the path metric, completeness and holonomy

**The path distance.** It is the length distance that any development induces, and on a manifold
without boundary it is the distance that the library has there. For a convex subset of `H³` it is
the hyperbolic distance, and for a subset that is not convex it can be larger. On a hyperbolic
manifold it is finite, and it is the distance of a metric with the given topology. On an orbit space
`D/Γ` it is the distance of the orbits, and for the projection `D → D/Γ` it is the distance of `D`.

**Completeness.** A convex subset of `H³` is complete exactly when it is closed. So closed
half-spaces are complete, and a slab without one of its two bounding planes is not. Compact
hyperbolic manifolds and orbit spaces are complete. A hyperbolic manifold is complete exactly when,
for some radius, all its closed balls of this radius are compact.

**The holonomy.** Each developing map of the universal covering has exactly one holonomy, and
another developing map has a conjugate one. For manifolds without boundary it is the holonomy that
the library has there. For an orbit space `D/Γ` it is an isomorphism onto `Γ`; the value at a
translation is computed. A constant map has no holonomy.

**The distance of orbits.** It depends only on the orbits, is symmetric and satisfies the triangle
inequality; it is attained, and it is zero exactly for points of one orbit. For the translations by
the multiples of `i` some values are computed.
-/

namespace ComparisonTheorems.GeodesicBoundary.PathMetricTests

open Set Topology Hyperbolic Filter

open AtlasTests

/-! ### The path distance and developments -/

/-- **The path distance is the length distance that a development induces**: lengths can be measured
with one development instead of one for each path. -/
theorem pathEDist_eq_inducedLengthEDist {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    {S : Atlas M} {p : C(E, M)} {dev : E → H3} (h : S.IsDevelopment p dev) :
    S.pathEDist p = Published3.inducedLengthEDist dev := by
  funext x y
  refine iInf_congr fun γ => le_antisymm ?_ ?_
  · refine (iInf₂_le (dev ∘ γ) fun t φ hφ ht => ?_).trans_eq rfl
    obtain ⟨g, hg⟩ := h (γ t) φ hφ ht
    exact ⟨g, γ.continuous.continuousAt.eventually hg⟩
  · refine le_iInf₂ fun δ hδ => le_of_eq ?_
    refine eVariationOn_univ_eq_of_eventually_eq_isometry fun t => ?_
    obtain ⟨φ, hφ, ht⟩ := S.exists_mem_source (p (γ t))
    obtain ⟨g, hg⟩ := h (γ t) φ hφ ht
    obtain ⟨k, hk⟩ := hδ t φ hφ ht
    refine ⟨g * k⁻¹, (g * k⁻¹).isometry, ?_⟩
    filter_upwards [γ.continuous.continuousAt.eventually hg, hk] with s hs hs'
    have hs : dev (γ s) = g (φ (p (γ s))) := hs
    have hs' : δ s = k (φ (p (γ s))) := hs'
    rw [Function.comp_apply, hs, hs']
    exact congrArg g (k.symm_apply_apply _).symm

/-- On a manifold without boundary that is given as an orbit space with a developing map, the path
distance is the distance of the library. -/
theorem exists_pathEDist_eq_hyperbolicEDist {X E Γ : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [Group Γ] [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}
    (P : DevelopingPair e) :
    ∃ S : Atlas X, S.boundary = ∅ ∧
      S.IsDevelopment ⟨fun p => e.symm (Quotient.mk _ p),
        P.isQuotientCoveringMap_proj.continuous⟩ P.dev ∧
      ∀ x y, S.pathEDist (.id X) x y = P.hyperbolicEDist x y :=
  exists_atlas_of_developingPair P

/-! ### Subsets of hyperbolic space -/

section Subset

variable {D : Set H3} {S : Atlas D} (hS : S.IsDevelopment (.id D) Subtype.val)
include hS

/-- In a convex region the path distance is the hyperbolic distance. -/
theorem pathEDist_eq_edist_of_convex
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D) (x y : D) :
    S.pathEDist (.id D) x y = edist (x : H3) y := by
  rw [pathEDist_eq_inducedLengthEDist hS]
  refine le_antisymm ?_ (le_iInf fun γ => ?_)
  · obtain ⟨_, -, c, -, hc⟩ := Hyperbolic.exists_path_eVariationOn_le (x : H3) (y : H3)
    have hmem : ∀ t, c t ∈ D := fun t => hconv x x.2 y y.2 _ <|
      le_antisymm ?_ (dist_triangle _ _ _)
    · exact iInf_le_of_le ⟨⟨fun t => ⟨c t, hmem t⟩, c.continuous.subtype_mk _⟩,
        Subtype.ext c.source, Subtype.ext c.target⟩ hc
    · have := (c.edist_add_edist_le_eVariationOn t).trans hc
      rwa [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg] at this
  · have := eVariationOn.edist_le γ (mem_univ (0 : unitInterval)) (mem_univ 1)
    rwa [γ.source, γ.target] at this

/-- A convex region is complete exactly when it is closed in `H³`. -/
theorem isComplete_iff_isClosed
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D) :
    S.IsComplete ↔ IsClosed D := by
  have hd := fun x y => pathEDist_eq_edist_of_convex hS hconv x y
  let m₀ : EMetricSpace D := inferInstance
  constructor
  · rintro ⟨m, hm, hc⟩
    have e : m.toPseudoEMetricSpace = m₀.toPseudoEMetricSpace := PseudoEMetricSpace.ext <| by
      ext x y
      exact (hm x y).trans (hd x y)
    have hc₀ : @CompleteSpace D m₀.toUniformSpace := by
      rwa [← show m.toUniformSpace = m₀.toUniformSpace from congrArg (·.toUniformSpace) e]
    exact (completeSpace_coe_iff_isComplete.1 hc₀).isClosed
  · intro h
    have : CompleteSpace UpperHalfSpace := inferInstance
    exact ⟨inferInstance, fun x y => (hd x y).symm, h.completeSpace_coe⟩

end Subset

/-- A closed half-space is complete. -/
theorem isComplete_of_isClosedHalfSpace {P : Set H3} (hP : IsClosedHalfSpace P) {S : Atlas P}
    (hS : S.IsDevelopment (.id P) Subtype.val) : S.IsComplete :=
  (isComplete_iff_isClosed hS fun _ hp _ hq _ => mem_of_dist_add_eq hP hp hq).2
    (isClosed_of_isClosedHalfSpace hP)

/-- The slab `0 ≤ Re z < 1`, which misses one of its two bounding planes, is a hyperbolic manifold
with totally geodesic boundary that is not complete. -/
theorem exists_not_isComplete : ∃ (D : Set H3) (S : HyperbolicManifold D),
    S.IsDevelopment (.id D) Subtype.val ∧ ¬ S.IsComplete := by
  let U : Set H3 := {p | p.z.re < 1}
  have hU : IsOpen U := isOpen_lt continuous_re continuous_const
  obtain ⟨S, hS⟩ := exists_atlas_of_isOpen_inter hU isClosedHalfSpace_side
  have hconv : ∀ p ∈ U ∩ side, ∀ q ∈ U ∩ side, ∀ x, dist p x + dist x q = dist p q →
      x ∈ U ∩ side := fun p hp q hq x h =>
    ⟨UpperHalfSpace.re_lt_of_dist_add_eq hp.1 hq.1 h,
      mem_of_dist_add_eq isClosedHalfSpace_side hp.2 hq.2 h⟩
  have h0 : (UpperHalfSpace.mk 0 1 one_pos : H3) ∈ U ∩ side :=
    ⟨show (0 : ℂ).re < 1 by norm_num, le_refl (0 : ℝ)⟩
  obtain ⟨S', rfl⟩ := exists_hyperbolicManifold_of_convex hS hconv
    ⟨_, h0, subset_closure h0, fun h => side_notMem_nhds (show (0 : ℂ).re = 0 from rfl)
      (mem_of_superset (mem_interior_iff_mem_nhds.1 h) inter_subset_right)⟩
  refine ⟨_, S', hS, fun h => ?_⟩
  -- the point `(1, 1)` lies in the closure of the slab
  obtain ⟨⟨z, ⟨hzD, hz0⟩, hz1⟩, -⟩ := UpperHalfSpace.exists_re_lt_and_gt_mem
    (p := UpperHalfSpace.mk 1 1 one_pos) (c := 1) rfl
    (((isComplete_iff_isClosed hS hconv).1 h).isOpen_compl.inter
      (isOpen_lt continuous_const continuous_re))
    ⟨fun hy => lt_irrefl (1 : ℝ) hy.1, show (0 : ℝ) < (1 : ℂ).re from one_pos⟩
  exact hzD ⟨hz1, (show (0 : ℝ) < z.z.re from hz0).le⟩

/-- In a region that is not convex the path distance of two points can be larger than their distance
in hyperbolic space: the region is the half-space `0 ≤ Re z` without the part `Re z ≤ 3` of the
horosphere `t = 1`, and the points lie on both sides of this part. -/
theorem exists_edist_lt_pathEDist :
    ∃ (D : Set H3) (S : Atlas D) (x y : D), S.IsDevelopment (.id D) Subtype.val ∧ Joined x y ∧
      edist (x : H3) y < S.pathEDist (.id D) x y := by
  let U : Set H3 := {p | p.t ≠ 1} ∪ {p | 3 < p.z.re}
  have hU : IsOpen U := (isOpen_ne.preimage UpperHalfSpace.continuous_snd_coord).union
    (isOpen_lt continuous_const continuous_re)
  obtain ⟨S, hS⟩ := exists_atlas_of_isOpen_inter hU isClosedHalfSpace_side
  have h0 : (0 : ℝ) ≤ (0 : ℂ).re := le_rfl
  let x : ↥(U ∩ side) := ⟨UpperHalfSpace.mk 0 2 two_pos, Or.inl (show (2 : ℝ) ≠ 1 by norm_num), h0⟩
  let y : ↥(U ∩ side) := ⟨UpperHalfSpace.mk 0 (1 / 2) one_half_pos,
    Or.inl (show (1 / 2 : ℝ) ≠ 1 by norm_num), h0⟩
  refine ⟨_, S, x, y, hS, ?_, ?_⟩
  · -- both points are joined to the point `(4, 1)` by a straight segment
    have key : ∀ (a : ℝ) (ha : -1 < a) (q : ↥(U ∩ side)), a ≠ 0 → (q : UpperHalfSpace).z = 0 →
        (q : UpperHalfSpace).t = 1 + a →
        Joined (⟨UpperHalfSpace.mk 4 1 one_pos, Or.inr (show (3 : ℝ) < (4 : ℂ).re by norm_num),
          show (0 : ℝ) ≤ (4 : ℂ).re by norm_num⟩ : ↥(U ∩ side)) q := by
      intro a ha q ha0 hz ht
      have hpos : ∀ s : unitInterval, 0 < 1 + a * (s : ℝ) := fun s => by
        rcases le_total 0 a with h | h
        · linarith [mul_nonneg h s.2.1]
        · nlinarith [s.2.1, s.2.2]
      refine ⟨⟨⟨fun s => ⟨UpperHalfSpace.mk ((4 - 4 * s : ℝ) : ℂ) (1 + a * s) (hpos s), ?_, ?_⟩,
        ?_⟩, ?_, ?_⟩⟩
      · by_cases hs : (s : ℝ) = 0
        · refine Or.inr ?_
          change (3 : ℝ) < ((4 - 4 * s : ℝ) : ℂ).re
          rw [Complex.ofReal_re, hs]
          norm_num
        · refine Or.inl ?_
          change 1 + a * (s : ℝ) ≠ 1
          exact fun h => mul_ne_zero ha0 hs (by linarith)
      · change (0 : ℝ) ≤ ((4 - 4 * s : ℝ) : ℂ).re
        rw [Complex.ofReal_re]
        linarith [s.2.2]
      · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
        · exact Complex.continuous_ofReal.comp (by fun_prop)
        · fun_prop
      · refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
        · simp [UpperHalfSpace.mk]
        · simp [UpperHalfSpace.mk]
      · refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
        · exact Eq.trans (by simp [UpperHalfSpace.mk]) hz.symm
        · exact Eq.trans (by simp [UpperHalfSpace.mk]) ht.symm
    exact (key 1 (by norm_num) x one_ne_zero rfl (show (2 : ℝ) = 1 + 1 by norm_num)).symm.trans
      (key (-1 / 2) (by norm_num) y (by norm_num) rfl (show (1 / 2 : ℝ) = 1 + -1 / 2 by norm_num))
  · -- the part that is cut out is at a distance greater than `r` from `x`
    set r := dist (x : H3) (UpperHalfSpace.mk 3 1 one_pos) with hr
    have hcosh : ∀ p : UpperHalfSpace, Real.cosh (dist (x : H3) p) =
        1 + (p.z.re ^ 2 + p.z.im ^ 2 + (2 - p.t) ^ 2) / (4 * p.t) := fun p => by
      refine (UpperHalfSpace.cosh_dist _ _).trans ?_
      simp only [x, UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t, Complex.normSq_apply]
      norm_num [← sq]
    have hxy : dist (x : H3) y < r := by
      rw [hr, ← Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg dist_nonneg, hcosh, hcosh]
      simp only [y, UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t]
      norm_num
    have hfar : ∀ p : UpperHalfSpace, p.t = 1 → 3 < p.z.re → r < dist (x : H3) p := by
      intro p ht hp
      rw [hr, ← Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg dist_nonneg, hcosh, hcosh, ht]
      simp only [UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t] at hp ⊢
      norm_num
      nlinarith [sq_nonneg p.1.1.im]
    rw [edist_dist, pathEDist_eq_inducedLengthEDist hS]
    refine (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hxy)).2 hxy |>.trans_le ?_
    refine le_iInf fun γ => ?_
    -- this function does not increase distances near the points of the region
    let F : ↥(U ∩ side) → ℝ := fun p => if 1 < (p : H3).t then min (dist (x : H3) p) r else r
    have ht : Continuous fun q : ↥(U ∩ side) => (q : H3).t :=
      UpperHalfSpace.continuous_snd_coord.comp continuous_subtype_val
    have hF : ∀ p : ↥(U ∩ side), ∃ W ∈ 𝓝 p, ∀ q ∈ W, ∀ q' ∈ W,
        edist (F q) (F q') ≤ edist (q : H3) q' := by
      intro p
      rcases lt_trichotomy (p : H3).t 1 with h | h | h
      · have hr : ∀ q : ↥(U ∩ side), (q : H3).t < 1 → F q = r := fun q hq => if_neg hq.le.not_gt
        refine ⟨{q | (q : H3).t < 1}, (isOpen_lt ht continuous_const).mem_nhds h,
          fun q hq q' hq' => ?_⟩
        rw [hr q hq, hr q' hq', edist_self]
        exact bot_le
      · have hp : r < dist (x : H3) p := hfar p h (p.2.1.resolve_left (not_not.2 h))
        have hr : ∀ q : ↥(U ∩ side), r < dist (x : H3) q → F q = r := fun q hq => by
          simp only [F, min_eq_right hq.le, ite_self]
        refine ⟨{q | r < dist (x : H3) q}, (isOpen_lt continuous_const
          (continuous_const.dist continuous_subtype_val)).mem_nhds hp, fun q hq q' hq' => ?_⟩
        rw [hr q hq, hr q' hq', edist_self]
        exact bot_le
      · refine ⟨{q | 1 < (q : H3).t}, (isOpen_lt continuous_const ht).mem_nhds h,
          fun q hq q' hq' => ?_⟩
        simp only [F, if_pos (show 1 < (q : H3).t from hq), if_pos (show 1 < (q' : H3).t from hq')]
        rw [edist_dist, edist_dist, Real.dist_eq]
        refine ENNReal.ofReal_le_ofReal ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), dist_comm (x : H3), dist_comm (x : H3)]
        exact abs_dist_sub_le _ _ _
    have key := le_eVariationOn (e := fun p q : ↥(U ∩ side) => edist (F p) (F q))
      (fun _ _ _ => edist_triangle _ _ _) (c := γ) (f := Subtype.val ∘ γ) fun t => by
        obtain ⟨W, hW, hle⟩ := hF (γ t)
        exact ⟨_, γ.continuous.continuousAt.preimage_mem_nhds hW, fun s hs s' hs' => hle _ hs _ hs'⟩
    have hx : F x = 0 := (if_pos (show (1 : ℝ) < 2 by norm_num)).trans
      (by rw [dist_self]; exact min_eq_left dist_nonneg)
    have hy : F y = r := if_neg (show ¬ (1 : ℝ) < 1 / 2 by norm_num)
    rwa [γ.source, γ.target, hx, hy, edist_dist, dist_zero_left, Real.norm_of_nonneg dist_nonneg]
      at key

/-! ### Hyperbolic manifolds -/

section Manifold

variable {M : Type*} [t : TopologicalSpace M]

/-- The path distance of a hyperbolic manifold is finite, and it is the distance of a metric that
gives the topology of the manifold. -/
theorem exists_metricSpace_edist_eq_pathEDist (S : HyperbolicManifold M) :
    ∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ x y : M, edist x y = S.pathEDist (.id M) x y := by
  have := S.t2Space
  have := S.connectedSpace
  exact ⟨S.isPathDistance_pathEDist.metricSpace S.isHalfSpaceAtlas, rfl, fun x y =>
    congrFun₂ (S.isPathDistance_pathEDist.isPathDistance_edist S.isHalfSpaceAtlas) x y⟩

/-- A compact hyperbolic manifold with totally geodesic boundary is complete. -/
theorem isComplete_of_compactSpace [CompactSpace M] (S : HyperbolicManifold M) : S.IsComplete := by
  obtain ⟨m, rfl, hm⟩ := exists_metricSpace_edist_eq_pathEDist S
  exact ⟨inferInstance, hm, inferInstance⟩

/-- A space with an atlas of half-space charts is locally compact. -/
theorem weaklyLocallyCompactSpace (S : Atlas M) : WeaklyLocallyCompactSpace M := by
  refine ⟨fun x => ?_⟩
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
  obtain ⟨P, hP, U, hU, ht⟩ := S.exists_halfSpace φ hφ
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU (ht.subset (φ.map_source hx)).1
  have hKP := hK.inter_right (isClosed_of_isClosedHalfSpace hP)
  refine ⟨φ.symm '' (K ∩ P), hKP.image_of_continuousOn
    ((S.continuousOn_symm φ hφ).mono fun y hy => ht.superset ⟨hKU hy.1, hy.2⟩), ?_⟩
  have hs := (S.isOpen_source φ hφ).mem_nhds hx
  filter_upwards [hs, ((S.continuousOn φ hφ).continuousAt hs).eventually
    (mem_interior_iff_mem_nhds.1 hxK)] with y hy hyK
  exact ⟨φ y, ⟨hyK, (ht.subset (φ.map_source hy)).2⟩, φ.left_inv hy⟩

/-- **Completeness and compact balls.** A hyperbolic manifold with totally geodesic boundary is
complete exactly when, for some radius, all its closed balls of this radius are compact. -/
theorem isComplete_iff_exists_isCompact (S : HyperbolicManifold M) :
    S.IsComplete ↔ ∃ ε > 0, ∀ x, IsCompact {y | S.pathEDist (.id M) x y ≤ ε} := by
  obtain ⟨m, rfl, hm⟩ := exists_metricSpace_edist_eq_pathEDist S
  simp only [← hm]
  constructor
  · intro h
    have : CompleteSpace M := by
      obtain ⟨m', hm', hc⟩ := h
      have e : m'.toPseudoEMetricSpace = m.toPseudoMetricSpace.toPseudoEMetricSpace :=
        PseudoEMetricSpace.ext <| by
          ext x y
          exact (hm' x y).trans (hm x y).symm
      rwa [← show m'.toUniformSpace = m.toUniformSpace from congrArg (·.toUniformSpace) e]
    have hd : IsPathDistance S.toGXStructure.atlas fun x y : M => edist x y :=
      (funext₂ hm : (fun x y : M => edist x y) = _) ▸ S.isPathDistance_pathEDist
    have := weaklyLocallyCompactSpace S.toAtlas
    have := (hd.hasPointsBetween S.isHalfSpaceAtlas).properSpace
    refine ⟨1, one_pos, fun x => ?_⟩
    convert isCompact_closedBall x 1 using 1
    ext y
    rw [mem_ofPred_eq, Metric.mem_closedBall', edist_dist, ENNReal.ofReal_le_one]
  · rintro ⟨ε, hε, h⟩
    refine ⟨inferInstance, hm, EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.1 hu ε hε
    obtain ⟨a, -, ha⟩ := (h (u N)).isComplete (map u atTop) hu <| le_principal_iff.2 <|
      eventually_map.2 <| (eventually_ge_atTop N).mono fun n hn => by
        rw [edist_comm]
        exact (hN n hn).le
    exact ⟨a, ha⟩

end Manifold

section OrbitSpace

variable {M : Type*} [TopologicalSpace M] {T : GeodesicBoundaryStructure M} {S : Atlas M}
  (hS : S.IsDevelopingMap (regionProj T) Subtype.val)
include hS

/-- An orbit space of a region is complete. -/
theorem isComplete_of_isDevelopingMap_regionProj : S.IsComplete :=
  isComplete_of_isDevelopment hS.isDevelopment

/-- The distance of an orbit space is that of the orbits. -/
theorem pathEDist_regionProj_regionProj (x y : region T) :
    S.pathEDist (.id M) (regionProj T x) (regionProj T y) = orbitEDist T.Γ x y :=
  pathEDist_id_eq_orbitEDist hS.isDevelopment x y

/-- For the projection of the region, the path distance is the distance of the region. -/
theorem pathEDist_regionProj (x y : region T) :
    S.pathEDist (regionProj T) x y = edist (x : H3) y := by
  have := pathConnectedSpace_of_structure T
  have := t2Space_of_structure T
  exact (isComplete_of_isDevelopment hS.isDevelopment).pathEDist_eq hS x y

end OrbitSpace

/-! ### The holonomy -/

section Holonomy

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] {S : Atlas M} {p : C(E, M)}
  {dev : E → H3} {hol : deckTransformations p →* (H3 ≃ᵢ H3)}

/-- **Existence and uniqueness.** Each developing map `dev` of the universal covering has exactly
one holonomy, and each covering transformation `τ` has exactly one isometry `g` with
`dev ∘ τ = g ∘ dev`. -/
theorem existsUnique_isHolonomy (h : S.IsDevelopingMap p dev) : (∃! hol, S.IsHolonomy p dev hol) ∧
      ∀ τ ∈ deckTransformations p, ∃! g : H3 ≃ᵢ H3, dev ∘ τ = g ∘ dev := by
  refine ⟨Atlas.existsUnique_isHolonomy h, fun τ hτ => ?_⟩
  obtain ⟨hol, hhol, -⟩ := Atlas.existsUnique_isHolonomy h
  obtain ⟨-, hp, _, -⟩ := h.isUniversalCovering
  refine ⟨hol ⟨τ, hτ⟩, hhol.comp_eq ⟨τ, hτ⟩, fun g hg => ?_⟩
  exact (Atlas.isDevelopment_iff.1 h.isDevelopment).eq_of_eventually hp.isLocalHomeomorph
    S.isHalfSpaceAtlas.isSideChart S.isHalfSpaceAtlas.exists_mem_source
    (e := Classical.arbitrary E)
    (.of_forall fun x => congrFun (hg.symm.trans (hhol.comp_eq ⟨τ, hτ⟩)) x)

/-- A map has at most one holonomy. -/
theorem eq_of_isHolonomy {hol' : deckTransformations p →* (H3 ≃ᵢ H3)}
    (h : S.IsHolonomy p dev hol) (h' : S.IsHolonomy p dev hol') : hol = hol' :=
  (Atlas.existsUnique_isHolonomy h.isDevelopingMap).unique h h'

/-- **Another developing map of the same covering has a conjugate holonomy**: it is the first one
followed by an isometry `k`, and the holonomies differ by conjugation with `k`. -/
theorem exists_isHolonomy_conj {dev' : E → H3} (h : S.IsHolonomy p dev hol)
    (h' : S.IsDevelopingMap p dev') : ∃ k : H3 ≃ᵢ H3, dev' = k ∘ dev ∧
      S.IsHolonomy p dev' ((MulAut.conj k).toMonoidHom.comp hol) := by
  obtain ⟨k, rfl⟩ := exists_eq_comp_of_isDevelopingMap h.isDevelopingMap h'
  refine ⟨k, rfl, h', fun τ => funext fun x => ?_⟩
  show k (dev (τ.1 x)) = k (hol τ (k.symm (k (dev x))))
  rw [k.symm_apply_apply]
  exact congrArg k (congrFun (h.comp_eq τ) x)

/-- For hyperbolic structures without boundary this is the holonomy of the library. -/
theorem isHolonomy_iff_of_hyperbolicStructure {H : HyperbolicStructure M}
    (hS : ∀ ψ ∈ S.atlas, ∃ φ ∈ H.atlas, ψ.source ⊆ φ.source ∧ ∀ x, ψ x = φ x) {e₀ : E}
    {φ₀ : Developing.ChartAt H (p e₀)} (hD : Developing.IsDevelopingMap H p e₀ φ₀ dev) :
    S.IsHolonomy p dev hol ↔ Developing.IsHolonomy H p dev hol :=
  ⟨fun h => ⟨⟨e₀, φ₀, hD⟩, h.comp_eq⟩, fun h =>
    ⟨(isDevelopingMap_iff_of_hyperbolicStructure hS).2 ⟨e₀, φ₀, 1, hD⟩, h.comp_eq⟩⟩

variable (T : GeodesicBoundaryStructure M)

/-- An element of the group `Γ` of an orbit space `D/Γ` restricts to a covering transformation
of `D`. -/
theorem exists_deckTransformation {g : H3 ≃ᵢ H3} (hg : g ∈ T.Γ) :
    ∃ τ : deckTransformations (regionProj T), ∀ x : region T, ((τ.1 x : region T) : H3) = g x := by
  have hmem : ∀ {g}, g ∈ T.Γ → ∀ x : region T, g x ∈ region T := fun {g} hg x =>
    (T.image_domain g hg).subset (mem_image_of_mem g x.2)
  have hcont : ∀ {g} (hg : g ∈ T.Γ), Continuous fun x : region T => (⟨g x, hmem hg x⟩ : region T) :=
    fun {g} hg => (g.continuous.comp continuous_subtype_val).subtype_mk _
  exact ⟨⟨⟨⟨fun x => ⟨g x, hmem hg x⟩, fun x => ⟨g⁻¹ x, hmem (inv_mem hg) x⟩,
    fun x => Subtype.ext (g.symm_apply_apply x), fun x => Subtype.ext (g.apply_symm_apply x)⟩,
    hcont hg, hcont (inv_mem hg)⟩, funext fun x => ((proj_eq_proj_iff T).2 ⟨g, hg, rfl⟩).symm⟩,
    fun _ => rfl⟩

variable {T}

/-- **The holonomy of an orbit space.** The inclusion of the region `D` of an orbit space `D/Γ` is a
developing map, and its holonomy is an isomorphism from the group of covering transformations
onto `Γ`. -/
theorem injective_and_range_eq_of_isHolonomy
    {hol : deckTransformations (regionProj T) →* (H3 ≃ᵢ H3)}
    (hhol : S.IsHolonomy (regionProj T) Subtype.val hol) :
    Function.Injective hol ∧ hol.range = T.Γ := by
  obtain ⟨x₀, hx₀⟩ := T.interior_nonempty
  obtain ⟨hp, _, -⟩ := isUniversalCovering_regionProj T ⟨x₀, interior_subset hx₀⟩
  have heq : ∀ τ (x : region T), ((τ.1 x : region T) : H3) = hol τ x := fun τ =>
    congrFun (hhol.comp_eq τ)
  have huniq : ∀ {g k : H3 ≃ᵢ H3}, (∀ x : region T, g x = k x) → g = k := fun h =>
    UpperHalfSpace.isometryEquiv_eq_of_eqOn isOpen_interior ⟨x₀, hx₀⟩
      fun a ha => h ⟨a, interior_subset ha⟩
  refine ⟨(injective_iff_map_eq_one hol).2 fun τ hτ => ?_, ?_⟩
  · refine Subtype.ext (Homeomorph.ext fun x => Subtype.ext ((heq τ x).trans ?_))
    rw [hτ]
    rfl
  ext g
  constructor
  · rintro ⟨τ, rfl⟩
    -- an element of the group agrees with the covering transformation at one point
    obtain ⟨γ, hγ, h₀⟩ := (proj_eq_proj_iff T (p := ⟨x₀, interior_subset hx₀⟩)
      (q := τ.1 ⟨x₀, interior_subset hx₀⟩)).1 (congrFun τ.2 _).symm
    obtain ⟨τ', hτ'⟩ := exists_deckTransformation T hγ
    have hττ' := hp.eq_of_comp_eq τ.1.continuous τ'.1.continuous
      (funext fun x => (congrFun τ.2 x).trans (congrFun τ'.2 x).symm) ⟨x₀, interior_subset hx₀⟩
      (Subtype.ext (h₀.symm.trans (hτ' _).symm))
    rwa [huniq (g := hol τ) (k := γ) fun x => (heq τ x).symm.trans
      ((congrArg Subtype.val (congrFun hττ' x)).trans (hτ' x))]
  · intro hg
    obtain ⟨τ, hτ⟩ := exists_deckTransformation T hg
    exact ⟨τ, huniq fun x => (heq τ x).symm.trans (hτ x)⟩

/-- **Example.** For the half-space modulo the translations by the multiples of `i`, the covering
transformation that translates the half-space by `i` has as its holonomy the translation of `H³`
by `i`. -/
theorem exists_isHolonomy_translation :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : GeodesicBoundaryStructure M)
      (S : HyperbolicManifold M) (hol : deckTransformations (regionProj T) →* (H3 ≃ᵢ H3))
      (τ : deckTransformations (regionProj T)), S.IsHolonomy (regionProj T) Subtype.val hol ∧
        (∀ x : region T, ((τ.1 x : region T) : H3).z = (x : H3).z + Complex.I) ∧
        ∀ x, (hol τ x).z = x.z + Complex.I := by
  obtain ⟨M, _, T, -, -, hT⟩ := GeodesicBoundaryStructure.exists_structure_halfSpace_cyclic
  obtain ⟨S, hS⟩ := exists_hyperbolicManifold_of_structure T
  obtain ⟨hol, hhol, -⟩ := Atlas.existsUnique_isHolonomy hS
  obtain ⟨τ, hτ⟩ := exists_deckTransformation T hT
  have heq : hol τ = planar GeodesicBoundaryStructure.unitShift :=
    UpperHalfSpace.isometryEquiv_eq_of_eqOn isOpen_interior T.interior_nonempty fun a ha =>
      (congrFun (hhol.comp_eq τ) ⟨a, interior_subset ha⟩).symm.trans (hτ _)
  refine ⟨M, _, T, S, hol, τ, hhol, fun x => ?_, fun x => ?_⟩
  · rw [hτ, planar_apply_z]
    rfl
  · rw [heq, planar_apply_z]
    rfl

/-- The trivial homomorphism is not the holonomy of an orbit space by a non-trivial group. -/
theorem exists_not_isHolonomy_one :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : GeodesicBoundaryStructure M)
      (S : HyperbolicManifold M), S.IsDevelopingMap (regionProj T) Subtype.val ∧
        ¬ S.IsHolonomy (regionProj T) Subtype.val 1 := by
  obtain ⟨M, _, T, S, hS, -, hΓ⟩ := exists_hyperbolicManifold_finite_volume
  exact ⟨M, _, T, S, hS, fun h => hΓ <|
    (injective_and_range_eq_of_isHolonomy h).2.symm.trans MonoidHom.range_one⟩

/-- A constant map has no holonomy, as it is no developing map. -/
theorem not_isHolonomy_const (c : H3) : ¬ S.IsHolonomy p (fun _ => c) hol := by
  rintro ⟨⟨⟨e, hp, -, -⟩, h⟩, -⟩
  have : Nonempty E := ⟨e⟩
  exact not_isDevelopment_const hp.isLocalHomeomorph c h

end Holonomy

section OrbitDistance

/-! ### The distance of orbits -/

/-- For the trivial group the distance of orbits is the distance of points. -/
theorem orbitEDist_bot (x y : H3) : orbitEDist ⊥ x y = edist x y :=
  le_antisymm (iInf_le _ 1) (le_iInf fun g => by rw [Subgroup.mem_bot.1 g.2]; rfl)

variable {M : Type*} [TopologicalSpace M] (Γ : Subgroup (H3 ≃ᵢ H3))

/-- The distance depends only on the orbits. -/
theorem orbitEDist_apply_apply {g k : H3 ≃ᵢ H3} (hg : g ∈ Γ) (hk : k ∈ Γ) (x y : H3) :
    orbitEDist Γ (g x) (k y) = orbitEDist Γ x y := by
  refine Function.Surjective.iInf_congr (fun a : Γ => ⟨k⁻¹ * a * g, by
    exact mul_mem (mul_mem (inv_mem hk) a.2) hg⟩) (fun b => ⟨⟨k * b * g⁻¹, by
    exact mul_mem (mul_mem hk b.2) (inv_mem hg)⟩, Subtype.ext (by simp [mul_assoc])⟩) fun a => ?_
  show edist (k.symm (a.1 (g x))) y = edist (a.1 (g x)) (k y)
  rw [← k.edist_eq, k.apply_symm_apply]

/-- The distance of orbits is symmetric. -/
theorem orbitEDist_comm (x y : H3) : orbitEDist Γ x y = orbitEDist Γ y x := by
  refine (Equiv.inv Γ).surjective.iInf_congr _ fun g => ?_
  show edist (g.1.symm y) x = edist (g.1 x) y
  rw [← g.1.edist_eq, g.1.apply_symm_apply, edist_comm]

/-- The triangle inequality for the distance of orbits. -/
theorem orbitEDist_triangle (x y z : H3) :
    orbitEDist Γ x z ≤ orbitEDist Γ x y + orbitEDist Γ y z := by
  simp only [orbitEDist, ENNReal.iInf_add, ENNReal.add_iInf]
  exact le_iInf fun g => le_iInf fun k => (iInf_le _ (g * k)).trans <|
    (edist_triangle _ (g.1 y) z).trans (add_le_add (le_of_eq (g.1.edist_eq _ _)) le_rfl)

/-- For the group of an orbit space the distance of two orbits is attained. -/
theorem exists_orbitEDist_eq (T : GeodesicBoundaryStructure M) (x y : H3) :
    ∃ g ∈ T.Γ, orbitEDist T.Γ x y = edist (g x) y := by
  -- only finitely many points of the first orbit are as close to `y` as `x` is
  have hfin : {g : T.Γ | edist (g.1 x) y ≤ edist x y}.Finite := by
    refine ((T.properlyDiscontinuous y (dist x y)).preimage Subtype.val_injective.injOn).subset ?_
    intro g hg
    rw [mem_ofPred_eq, edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hg
    exact ⟨g.2, g.1 x, ⟨x, Metric.mem_closedBall.2 le_rfl, rfl⟩, hg⟩
  obtain ⟨g, hg, hmin⟩ := hfin.exists_minimalFor (fun g : T.Γ => edist (g.1 x) y) _
    ⟨1, show edist x y ≤ edist x y from le_rfl⟩
  refine ⟨g, g.2, le_antisymm (iInf_le _ g) (le_iInf fun k => ?_)⟩
  by_contra hk
  have hk' := (lt_of_not_ge hk)
  exact hk (hmin (hk'.le.trans hg) hk'.le)

/-- For the group of an orbit space two points are at distance zero exactly when they lie on one
orbit. -/
theorem orbitEDist_eq_zero_iff (T : GeodesicBoundaryStructure M) (x y : H3) :
    orbitEDist T.Γ x y = 0 ↔ ∃ g ∈ T.Γ, g x = y := by
  constructor
  · intro h
    obtain ⟨g, hg, hd⟩ := exists_orbitEDist_eq T x y
    exact ⟨g, hg, edist_eq_zero.1 (hd.symm.trans h)⟩
  · rintro ⟨g, hg, rfl⟩
    exact le_antisymm ((iInf_le _ ⟨g, hg⟩).trans (edist_self _).le) bot_le

/-- Modulo the translations by the multiples of `i`, the orbits of `(0, 1)` and `(i, 1)` agree.
Those of `(0, 1)` and `(3i/2, 1)` are as far apart as the points `(0, 1)` and `(i/2, 1)`, which is
less than the distance of `(0, 1)` and `(3i/2, 1)`. -/
theorem orbitEDist_translations :
    let Γ := Subgroup.zpowers (planar GeodesicBoundaryStructure.unitShift)
    let q : ℝ → H3 := fun s => UpperHalfSpace.mk (s * Complex.I) 1 one_pos
    orbitEDist Γ (q 0) (q 1) = 0 ∧ orbitEDist Γ (q 0) (q (3 / 2)) = edist (q 0) (q (1 / 2)) ∧
      edist (q 0) (q (1 / 2)) < edist (q 0) (q (3 / 2)) := by
  intro Γ q
  have hq : ∀ s u : ℝ, edist (q s) (q u) = ENNReal.ofReal (2 * Real.arsinh (|s - u| / 2)) := by
    intro s u
    have h : Complex.normSq (s * Complex.I - u * Complex.I) + (1 - 1 : ℝ) ^ 2 = (s - u) ^ 2 := by
      rw [← sub_mul, map_mul, Complex.normSq_I, ← Complex.ofReal_sub, Complex.normSq_ofReal]
      ring
    rw [edist_dist, UpperHalfSpace.dist_eq]
    simp only [q, UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t, h, Real.sqrt_sq_eq_abs,
      mul_one, Real.sqrt_one]
  have hΓ : ∀ (n : ℤ) (s : ℝ),
      (planar GeodesicBoundaryStructure.unitShift ^ n) (q s) = q (s + n) := by
    intro n s
    rw [← map_zpow]
    refine UpperHalfSpace.ext ?_ rfl
    rw [planar_apply_z, GeodesicBoundaryStructure.unitShift_zpow_apply]
    simp only [q, UpperHalfSpace.mk, UpperHalfSpace.z]
    push_cast
    ring
  have hmono : ∀ {a b : ℝ}, a ≤ b → 2 * Real.arsinh (a / 2) ≤ 2 * Real.arsinh (b / 2) := fun h =>
    mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.2 (by linarith)) two_pos.le
  refine ⟨le_antisymm (iInf_le_of_le ⟨_, 1, rfl⟩ ?_) bot_le, le_antisymm
    (iInf_le_of_le ⟨_, 1, rfl⟩ ?_) (le_iInf ?_), ?_⟩
  · show edist ((planar GeodesicBoundaryStructure.unitShift ^ (1 : ℤ)) (q 0)) (q 1) ≤ 0
    rw [hΓ]
    norm_num
  · show edist ((planar GeodesicBoundaryStructure.unitShift ^ (1 : ℤ)) (q 0)) (q (3 / 2)) ≤ _
    rw [hΓ, hq, hq]
    norm_num
  · rintro ⟨_, n, rfl⟩
    show _ ≤ edist ((planar GeodesicBoundaryStructure.unitShift ^ n) (q 0)) (q (3 / 2))
    rw [hΓ, hq, hq]
    refine ENNReal.ofReal_le_ofReal (hmono ?_)
    rw [zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_add, le_abs]
    rcases le_or_gt n 1 with h | h
    · right
      have : (n : ℝ) ≤ 1 := by exact_mod_cast h
      linarith
    · left
      have : (2 : ℝ) ≤ n := by exact_mod_cast h
      linarith
  · rw [hq, hq, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    refine mul_lt_mul_of_pos_left (Real.arsinh_lt_arsinh.2 ?_) two_pos
    norm_num [abs_of_pos, abs_of_neg]

end OrbitDistance

end ComparisonTheorems.GeodesicBoundary.PathMetricTests
