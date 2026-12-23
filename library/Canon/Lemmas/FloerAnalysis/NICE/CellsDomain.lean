/-
The functions on corners given by the domains of a nice diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.NICE.CellsFace
import Canon.Lemmas.SingularHomology.Betti
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Domains on corners

A function that is constant on the regions of two crossing curve families gives a function on
their corners.  For the domain of a class this function has the corners of the two ends, its
values at a crossing give the point measure, and when every region outside the marked ones is a
bigon or a square its values on the bigon corners give the Euler measure.

## Main results

* `FloerAnalysis.Cells.CurvePair.pointMeasureAt_eq`: the point measure.
* `FloerAnalysis.Cells.CurvePair.eulerMeasure_eq`: the Euler measure.
* `FloerAnalysis.Cells.CurvePair.dartValue_defect`: the corners of a domain.
* `FloerAnalysis.Cells.CurvePair.square_or_bigon`: the orbits of `next` outside the marking.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

namespace FloerAnalysis.Cells

/-- An open disc has Euler characteristic one. -/
theorem eulerCharacteristic_of_homeomorph_ball {X : Type*} [TopologicalSpace X] {R : Set X}
    (h : Nonempty (R ≃ₜ ball (0 : ℂ) 1)) : AlgebraicTopology.eulerCharacteristic ↥R = 1 := by
  obtain ⟨e⟩ := h
  have : ContractibleSpace ↥(ball (0 : ℂ) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace ↥R := e.toHomotopyEquiv.contractibleSpace
  rw [AlgebraicTopology.eulerCharacteristic, finsum_eq_single _ 0 fun n hn => by
    rw [AlgebraicTopology.bettiNumber_of_contractibleSpace hn]; simp,
    AlgebraicTopology.bettiNumber_zero_of_pathConnectedSpace]
  simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d)

/-- The point sets of the curves of one family. -/
abbrev circles (c : Bool) : Fin d → Set S := range ∘ P.curve c

/-- A function is constant on every region. -/
def IsRegionConstant (f : S → ℤ) : Prop :=
  ∀ q ∈ P.off, ∀ r ∈ P.regionOf q, f r = f q

variable [RiemannSurface S]

/-- The chart of a frame is a crossing chart. -/
theorem isCrossingChart_frame (p : P.Crossing) :
    Manifold3.IsCrossingChart univ (P.union false) (P.union true) (p : S)
      (CornerChart.onUniv (P.frame p).chart) := by
  set F := P.frame p
  have h0 : (0 : ℂ) ∈ F.chart.target := by simp [F.target_eq]
  refine CornerChart.isCrossingChart_onUniv F.target_eq
    (mem_of_eq_of_mem F.symm_zero.symm (F.chart.map_target h0))
    ((congrArg F.chart F.symm_zero).symm.trans (F.chart.right_inv h0)) fun q hq => ?_
  have h := F.mem_union_iff (F.chart q) (F.target_eq ▸ F.chart.map_source hq)
  rwa [F.chart.left_inv hq] at h

/-- The middle of a quarter of a frame is the middle of the corner. -/
theorem quadrantPoint_frame (p : P.Crossing) (j : ZMod 4) :
    quadrantPoint (CornerChart.onUniv (P.frame p).chart) j = P.cornerPoint (p, j) :=
  rfl

/-- The crossings are the points with a crossing chart. -/
theorem isCrossing_iff {p : S} :
    IsCrossing (P.circles false) (P.circles true) p ↔ p ∈ P.crossings := by
  refine ⟨?_, fun hp => ⟨_, P.isCrossingChart_frame ⟨p, hp⟩⟩⟩
  rintro ⟨c, -, h0, hax⟩
  obtain ⟨ha, hb⟩ := hax 0 (mem_ball_self one_pos)
  exact ⟨h0 ▸ ha.2 Complex.zero_im, h0 ▸ hb.2 Complex.zero_re⟩

/-- The middle of a corner is off the curves. -/
theorem cornerPoint_mem_off (e : P.Dart) : P.cornerPoint e ∈ P.off :=
  P.quarter_subset_off e (P.cornerPoint_mem_quarter e)

/-- The middle of a corner lies in a region exactly when that is the region of the corner. -/
theorem cornerPoint_mem_regionOf_iff {e : P.Dart} {x : S} :
    P.cornerPoint e ∈ P.regionOf x ↔ P.cornerRegion e = P.regionOf x :=
  ⟨fun h => (connectedComponentIn_eq h).symm,
    fun h => h ▸ mem_connectedComponentIn (P.cornerPoint_mem_off e)⟩

/-- The corners of a region, counted with the charts of the frames. -/
theorem cornerCount_eq {x : S} (hx : x ∈ P.off) :
    cornerCount (P.circles false) (P.circles true) (P.regionOf x) =
      {e : P.Dart | P.cornerRegion e = P.regionOf x}.ncard := by
  set w : {p : S // IsCrossing (P.circles false) (P.circles true) p} →
      OpenPartialHomeomorph (univ : Set S) ℂ :=
    fun p => CornerChart.onUniv (P.frame ⟨p.1, P.isCrossing_iff.1 p.2⟩).chart
  refine (IND.cornerCount_eq_ncard (a := P.circles false) (b := P.circles true)
    (R := P.regionOf x) ⟨x, hx, rfl⟩ w fun p => P.isCrossingChart_frame _).trans ?_
  let E : {p : S // IsCrossing (P.circles false) (P.circles true) p} × ZMod 4 ≃ P.Dart :=
    (Equiv.subtypeEquivRight fun p => P.isCrossing_iff).prodCongr (Equiv.refl _)
  rw [← ncard_image_of_injective _ E.injective, E.image_eq_preimage_symm]
  congr 1
  ext e
  rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ← P.cornerPoint_mem_regionOf_iff]
  rfl

/-- A polygon region has as many corners as it has quarters of frames. -/
theorem ncard_of_isPolygonRegion {x : S} {n : ℕ}
    (h : Manifold3.IsPolygonRegion univ (P.union false) (P.union true) n (P.regionOf x)) :
    {e : P.Dart | P.cornerRegion e = P.regionOf x}.ncard = n := by
  obtain ⟨⟨y, hy, hxy⟩, -, -, hall⟩ := Manifold3.isPolygonRegion_iff_forall.1 h
  have hxoff : y ∈ P.off := hy.2
  have hreg : P.regionOf x = P.regionOf y := by
    rw [hxy, ← Set.compl_eq_univ_sdiff]; rfl
  let c : (P.union false ∩ P.union true : Set S) → OpenPartialHomeomorph (univ : Set S) ℂ :=
    fun p => CornerChart.onUniv (P.frame p).chart
  have hn := hall c fun p => P.isCrossingChart_frame p
  rw [Set.ncard, hreg]
  rw [← ENat.toNat_natCast n, ← hn, hreg]
  congr 1
  refine congrArg Set.encard (Set.ext fun (e : P.Dart) => ?_)
  have hset : cornerSet (c e.1) e.2 = P.quarter e := by
    rw [cornerSet, quarter]
    rfl
  show P.cornerRegion e = P.regionOf y ↔ cornerSet (c e.1) e.2 ⊆ P.regionOf y
  rw [hset, ← P.cornerPoint_mem_regionOf_iff]
  refine ⟨fun he q hq => ?_, fun he => he (P.cornerPoint_mem_quarter e)⟩
  rw [regionOf, connectedComponentIn_eq he]
  exact P.quarter_subset_cornerRegion e hq

/-- A corner is marked when a marked point lies in its region. -/
def IsMarked (W : Set S) (e : P.Dart) : Prop :=
  ¬ Disjoint (P.cornerRegion e) W

/-- Marking is constant on regions. -/
theorem isMarked_next_iff (W : Set S) (e : P.Dart) :
    P.IsMarked W (P.dartMap.next e) ↔ P.IsMarked W e := by
  rw [IsMarked, cornerRegion_next, IsMarked]

/-- Every region without a marked point is a bigon or a square. -/
def IsNice (W : Set S) : Prop :=
  Manifold3.IsNiceDiagram univ (P.curve false) (P.curve true) W

variable {P}

omit [RiemannSurface S] in
/-- A region without a marked point is a polygon. -/
theorem IsNice.isPolygonRegion {W : Set S} (hn : P.IsNice W) {x : S} (hx : x ∈ P.off)
    (hW : Disjoint (P.regionOf x) W) :
    Manifold3.IsPolygonRegion univ (P.union false) (P.union true) 2 (P.regionOf x) ∨
      Manifold3.IsPolygonRegion univ (P.union false) (P.union true) 4 (P.regionOf x) := by
  have heq : connectedComponentIn
      (univ \ (P.union false ∪ P.union true)) x = P.regionOf x := by
    rw [← Set.compl_eq_univ_sdiff]; rfl
  have := hn x ⟨mem_univ _, hx⟩
  simp only [← heq] at hW ⊢
  exact this hW

/-- Every region without a marked point has a corner. -/
theorem IsNice.exists_corner {W : Set S} (hn : P.IsNice W) {x : S} (hx : x ∈ P.off)
    (hW : Disjoint (P.regionOf x) W) : ∃ e, P.cornerRegion e = P.regionOf x := by
  rcases hn.isPolygonRegion hx hW with h | h <;>
  · have := P.ncard_of_isPolygonRegion h
    exact nonempty_of_ncard_ne_zero (s := {e : P.Dart | _}) (by rw [this]; decide)

/-- The unmarked corners of a region form one orbit, of two or of four corners. -/
theorem IsNice.pow_next_iff [CompactSpace S] {W : Set S} (hn : P.IsNice W) {e : P.Dart}
    (he : ¬ P.IsMarked W e) :
    ∃ n, (n = 2 ∨ n = 4) ∧ {a : P.Dart | P.cornerRegion a = P.cornerRegion e}.ncard = n ∧
      Nonempty (P.cornerRegion e ≃ₜ ball (0 : ℂ) 1) ∧
      ∀ k : ℕ, P.dartMap.next^[k] e = e ↔ n ∣ k := by
  classical
  have : Fintype P.Dart := Fintype.ofFinite _
  obtain ⟨n, hn24, hpoly⟩ : ∃ n, (n = 2 ∨ n = 4) ∧
      Manifold3.IsPolygonRegion univ (P.union false) (P.union true) n (P.cornerRegion e) := by
    rcases hn.isPolygonRegion (P.cornerPoint_mem_off e) (not_not.1 he) with h | h
    exacts [⟨2, Or.inl rfl, h⟩, ⟨4, Or.inr rfl, h⟩]
  have hcard : {a : P.Dart | P.cornerRegion a = P.cornerRegion e}.ncard = n :=
    P.ncard_of_isPolygonRegion hpoly
  refine ⟨n, hn24, hcard, hpoly.2.1, fun k => ?_⟩
  set s := {a : P.Dart | P.cornerRegion a = P.cornerRegion e}
  have hcyc : P.dartMap.next.IsCycleOn s := by
    refine ⟨⟨fun a ha => (P.cornerRegion_next a).trans ha, P.dartMap.next.injective.injOn,
      fun a ha => ⟨P.dartMap.next.symm a, ?_, Equiv.apply_symm_apply _ _⟩⟩,
      fun a ha b hb => P.sameCycle_of_isDisc hpoly.2.1 ha hb⟩
    have h := P.cornerRegion_next (P.dartMap.next.symm a)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans ha
  rw [← Equiv.Perm.coe_pow, Equiv.Perm.IsCycleOn.pow_apply_eq (s := s.toFinset)
    (by simpa using hcyc) (by simp [s]), ← Set.ncard_eq_toFinset_card', hcard]

/-- An unmarked corner is a square corner or a bigon corner. -/
theorem IsNice.square_or_bigon [CompactSpace S] {W : Set S} (hn : P.IsNice W) {e : P.Dart}
    (he : ¬ P.IsMarked W e) :
    P.dartMap.IsSquareAt e ∨ P.dartMap.next (P.dartMap.next e) = e := by
  obtain ⟨n, rfl | rfl, -, -, hk⟩ := hn.pow_next_iff he
  · exact Or.inr ((hk 2).2 dvd_rfl)
  · exact Or.inl ⟨(hk 4).2 dvd_rfl, fun h => by simpa using (hk 2).1 h⟩

variable (P)

/-- The values of a function at the middles of the corners. -/
def dartValue (f : S → ℤ) (e : P.Dart) : ℤ := f (P.cornerPoint e)

variable {P} {f : S → ℤ}

/-- A function constant on regions gives a function on corners constant on regions. -/
theorem IsRegionConstant.dartValue_eq (hf : P.IsRegionConstant f) {e e' : P.Dart}
    (h : P.cornerRegion e = P.cornerRegion e') : P.dartValue f e = P.dartValue f e' :=
  hf _ (P.cornerPoint_mem_off e') _
    (P.cornerPoint_mem_regionOf_iff.2 h)

/-- The corner values are constant along `next`. -/
theorem IsRegionConstant.isFaceConstant (hf : P.IsRegionConstant f) :
    P.dartMap.IsFaceConstant (P.dartValue f) :=
  fun e => hf.dartValue_eq (P.cornerRegion_next e)

/-- The value on a side is the value of the covering corner. -/
theorem IsRegionConstant.eventually_sidePoint (hf : P.IsRegionConstant f) (e : P.Dart) (v : Bool) :
    ∀ᶠ u in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0,
      f (sidePoint (P.curve (P.family e) (P.curveIndex e))
        (P.angleOf e + sgn (P.forward e) * u) (sgn v * ε)) =
      P.dartValue f (if v = P.forward e then e else (e.1, e.2 - 1)) := by
  filter_upwards [Ioo_mem_nhdsGT (P.frame e.1).radius_pos] with u hu
  filter_upwards [P.eventually_mem_quarter e hu v] with ε hε
  exact hf _ (P.cornerPoint_mem_off _) _ (P.quarter_subset_cornerRegion _ hε)

/-- The point measure is the mean of the values at the four corners. -/
theorem pointMeasureAt_eq (hf : P.IsRegionConstant f) (p : P.Crossing) :
    pointMeasureAt (P.circles false) (P.circles true) f (p : S) =
      ((∑ j, P.dartValue f (p, j) : ℤ) : ℚ) / 4 := by
  have hc : IsCrossing (P.circles false) (P.circles true) (p : S) := P.isCrossing_iff.2 p.2
  obtain ⟨e₁, e₂, h₁, h₂, h⟩ := CornerChart.exists_quarterFlip (A := P.union false)
    (B := P.union true) (f := f) (fun q hq r hr => hf q hq r hr)
    (Classical.choose_spec hc : Manifold3.IsCrossingChart univ _ _ (p : S) (crossingChart hc))
    (P.isCrossingChart_frame p)
  rw [pointMeasureAt, dif_pos hc, Int.cast_sum]
  congr 1
  refine Fintype.sum_equiv (IND.involutive_quarterFlip h₁ h₂).toPerm _ _ fun j => ?_
  exact congrArg (fun z : ℤ => (z : ℚ)) (h j)

open Classical in
/-- Four times the Euler measure of a function that vanishes on the marked regions of a nice
pair is the sum of its values on the corners of the bigons. -/
theorem eulerMeasure_eq [CompactSpace S] [Fintype P.Dart] {W : Set S} (hn : P.IsNice W)
    (hf : P.IsRegionConstant f) (hzero : ∀ q ∈ W, f q = 0) :
    4 * eulerMeasure (P.circles false) (P.circles true) f =
      ((∑ e with P.dartMap.next (P.dartMap.next e) = e, P.dartValue f e : ℤ) : ℚ) := by
  set a := P.circles false
  set b := P.circles true
  have hmarked : ∀ e, P.IsMarked W e → P.dartValue f e = 0 := fun e he => by
    obtain ⟨q, hq, hqW⟩ := not_disjoint_iff.1 he
    rw [dartValue, ← hf _ (P.cornerPoint_mem_off e) q hq, hzero q hqW]
  have hterm : ∀ R ∈ regions a b, (regionValue f R : ℚ) *
      ((AlgebraicTopology.eulerCharacteristic ↥R : ℚ) - (cornerCount a b R : ℚ) / 4) =
      ((∑ e with P.cornerRegion e = R, if P.dartMap.next (P.dartMap.next e) = e
        then P.dartValue f e else 0 : ℤ) : ℚ) / 4 := by
    rintro R ⟨x, hx, rfl⟩
    change _ * ((AlgebraicTopology.eulerCharacteristic ↥(P.regionOf x) : ℚ) - _) = _
    have hval : regionValue f (P.regionOf x) = f x := by
      rw [regionValue, dif_pos ⟨x, mem_connectedComponentIn hx⟩]
      exact hf x hx _ (Exists.choose_spec _)
    have hdv : ∀ e, P.cornerRegion e = P.regionOf x → P.dartValue f e = f x := fun e he =>
      hf x hx _ (P.cornerPoint_mem_regionOf_iff.2 he)
    rw [show connectedComponentIn (offCurves a b) x = P.regionOf x from rfl, hval]
    by_cases hd : Disjoint (P.regionOf x) W
    · obtain ⟨e₀, he₀⟩ := hn.exists_corner hx hd
      have hmk : ¬ P.IsMarked W e₀ := by rw [IsMarked, he₀]; exact not_not.2 hd
      obtain ⟨n, hn24, hcard, hball, hk⟩ := hn.pow_next_iff hmk
      rw [he₀] at hcard hball
      rw [eulerCharacteristic_of_homeomorph_ball hball, P.cornerCount_eq hx, hcard]
      have hsum : (∑ e with P.cornerRegion e = P.regionOf x,
          if P.dartMap.next (P.dartMap.next e) = e then P.dartValue f e else 0) =
          if n = 2 then 2 * f x else 0 := by
        have hval' : ∀ e ∈ ({e | P.cornerRegion e = P.regionOf x} : Finset P.Dart),
            (if P.dartMap.next (P.dartMap.next e) = e then P.dartValue f e else 0) =
              if n = 2 then f x else 0 := fun e he => by
          have he' := (Finset.mem_filter.1 he).2
          have hmk' : ¬ P.IsMarked W e := by rw [IsMarked, he']; exact not_not.2 hd
          obtain ⟨m, -, hm, -, hk'⟩ := hn.pow_next_iff hmk'
          rw [he', hcard] at hm
          subst hm
          have h2 := hk' 2
          rcases hn24 with rfl | rfl
          · rw [if_pos (show P.dartMap.next (P.dartMap.next e) = e from h2.2 dvd_rfl), if_pos rfl,
              hdv e he']
          · rw [if_neg (fun h : P.dartMap.next (P.dartMap.next e) = e => by simpa using h2.1 h),
              if_neg (by decide)]
        rw [Finset.sum_congr rfl hval', Finset.sum_const]
        have hc : ({e | P.cornerRegion e = P.regionOf x} : Finset P.Dart).card = n := by
          rw [← hcard, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
        rw [hc]
        rcases hn24 with rfl | rfl <;> simp
      rw [hsum]
      rcases hn24 with rfl | rfl
      · simp
        ring
      · simp
    · have h0 : f x = 0 := by
        obtain ⟨q, hq, hqW⟩ := not_disjoint_iff.1 hd
        rw [← hf x hx q hq, hzero q hqW]
      rw [h0, Finset.sum_eq_zero fun e he => by
        split_ifs
        · rw [hdv e (Finset.mem_filter.1 he).2, h0]
        · rfl]
      simp
  rw [eulerMeasure, finsum_mem_congr rfl hterm,
    finsum_mem_eq_sum_of_subset _ (t := Finset.univ.image P.cornerRegion) ?_ ?_, ← Finset.sum_div,
    ← Int.cast_sum,
    Finset.sum_fiberwise_of_maps_to fun e he => Finset.mem_image_of_mem _ he,
    ← Finset.sum_filter]
  · ring
  · rintro R ⟨-, hR⟩
    rw [Finset.coe_image]
    by_contra hne
    refine hR ?_
    simp only
    rw [Finset.sum_eq_zero fun e he => ?_]
    · simp
    · exact absurd ⟨e, Finset.mem_coe.2 (Finset.mem_univ e), (Finset.mem_filter.1 he).2⟩ hne
  · rw [Finset.coe_image]
    rintro _ ⟨e, -, rfl⟩
    exact ⟨_, P.cornerPoint_mem_off e, rfl⟩

variable [Nonempty S] {x y : SymmetricProductSpace S d}
  {φ : WhitneyClass (torus (P.circles false)) (torus (P.circles true)) x y}

/-- The domain of a class is constant on the regions. -/
theorem isRegionConstant_of_isDomain (hf : IsDomain (P.circles false) (P.circles true) φ f) :
    P.IsRegionConstant f :=
  fun _ hq _ hr => hf.eq_of_mem_connectedComponentIn
    (fun k => (isCompact_range ((P.isCurveFamily false).continuous k)).isClosed)
    (fun k => (isCompact_range ((P.isCurveFamily true).continuous k)).isClosed) hq hr

open Classical in
/-- The corners of the domain of a class from `x` to `y`: at a crossing the values following the
ends of the second family exceed those following the ends of the first by the number of points
of `y` there less that of `x`. -/
theorem dartValue_defect (hf : IsDomain (P.circles false) (P.circles true) φ f) (p : P.Crossing) :
    P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) - P.dartValue f (p, 2) =
      ((SymmetricProductSpace.points y).count (p : S) : ℤ) -
        (SymmetricProductSpace.points x).count (p : S) := by
  obtain ⟨s, t, -, -, hs, ht, -, -, hjump, -⟩ :=
    exists_boundary_jumps (P.isCurveFamily false) (P.isCurveFamily true) hf
  have hrc := isRegionConstant_of_isDomain hf
  set i := P.curveIndex (p, 0)
  set θ := P.angleOf (p, 0)
  have hp : P.curve false i (Circle.exp θ) = p := P.path_angleOf (p, 0)
  obtain ⟨Ns, δs, hδs, hsl, hsr⟩ := DomainBoundary.exists_floor_eventually (s i) θ
  obtain ⟨Nt, δt, hδt, htl, htr⟩ := DomainBoundary.exists_floor_eventually (t i) θ
  have hr : Tendsto (fun u : ℝ => θ + u) (𝓝[>] 0) (𝓝[>] θ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const_add θ).tendsto' 0 θ (add_zero θ)), ?_⟩
    exact eventually_nhdsWithin_of_forall fun u hu => lt_add_of_pos_right θ (mem_Ioi.1 hu)
  have hl : Tendsto (fun u : ℝ => θ - u) (𝓝[>] 0) (𝓝[<] θ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_sub_left θ).tendsto' 0 θ (sub_zero θ)), ?_⟩
    exact eventually_nhdsWithin_of_forall fun u hu => sub_lt_self θ (mem_Ioi.1 hu)
  have hoff : ∀ᶠ φ' in 𝓝[≠] θ, ∀ j, P.curve false i (Circle.exp φ') ∉ range (P.curve true j) := by
    filter_upwards [P.eventually_not_mem_crossings false i θ] with φ' h j hj
    exact h ⟨P.path_mem_union _ _ _, mem_iUnion.2 ⟨j, hj⟩⟩
  have hf0 : P.family (p, 0) = false ∧ P.forward (p, 0) = true := ⟨rfl, rfl⟩
  have hf2 : P.family (p, 2) = false ∧ P.forward (p, 2) = false := ⟨rfl, rfl⟩
  have h2i : P.curveIndex (p, 2) = i ∧ P.angleOf (p, 2) = θ := ⟨rfl, rfl⟩
  obtain ⟨u, ⟨⟨⟨hu1, hu2⟩, hu3⟩, hu4⟩, ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩⟩ :=
    (((((hrc.eventually_sidePoint (p, 0) true).and (hrc.eventually_sidePoint (p, 0) false)).and
      (hr.eventually (hsr.and htr))).and
        ((hr.mono_right (nhdsWithin_mono _ fun φ' hφ' => (ne_of_gt (mem_Ioi.1 hφ') : φ' ≠ θ))).eventually hoff)).and
      ((((hrc.eventually_sidePoint (p, 2) true).and (hrc.eventually_sidePoint (p, 2) false)).and
      (hl.eventually (hsl.and htl))).and
        ((hl.mono_right (nhdsWithin_mono _ fun φ' hφ' => (ne_of_lt (mem_Iio.1 hφ') : φ' ≠ θ))).eventually hoff))).exists
  rw [hf0.2, sgn_true, one_mul] at hu1 hu2
  rw [hf2.2, h2i.1, h2i.2, sgn_false, neg_one_mul, ← sub_eq_add_neg] at hw1 hw2
  simp only [if_pos, Bool.true_eq_false, Bool.false_eq_true, if_false,
    one_mul, sgn_true, sgn_false, neg_one_mul] at hu1 hu2 hw1 hw2
  obtain ⟨ε, ⟨e1, e2⟩, e3⟩ := ((hu1.and hu2).and (hjump i _ hu4)).exists
  obtain ⟨η, ⟨g1, g2⟩, g3⟩ := ((hw1.and hw2).and (hjump i _ hw4)).exists
  simp only [crossCount, hu3.1, hu3.2] at e3
  simp only [crossCount, hw3.1, hw3.2] at g3
  rw [show P.family (p, 0) = false from rfl] at e1 e2
  rw [show P.family (p, 2) = false from rfl] at g1 g2
  rw [e1, e2] at e3
  rw [g1, g2] at g3
  rw [show (0 : ZMod 4) - 1 = 3 from rfl] at e3
  rw [show (2 : ZMod 4) - 1 = 1 from rfl] at g3
  have cx := count_points_mk_curves (P.isCurveFamily false) s i θ
  have cy := count_points_mk_curves (P.isCurveFamily false) t i θ
  rw [hs, hp] at cx
  rw [ht, hp] at cy
  rw [cx, cy]
  split_ifs with h1 h2 h2
  · rw [hδs.1 h2, hδt.1 h1] at e3; omega
  · rw [hδs.2 h2, hδt.1 h1] at e3; omega
  · rw [hδs.1 h2, hδt.2 h1] at e3; omega
  · rw [hδs.2 h2, hδt.2 h1] at e3; omega

end CurvePair

end FloerAnalysis.Cells
