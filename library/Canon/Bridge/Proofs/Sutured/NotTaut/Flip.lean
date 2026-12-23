/-
Removing the parts of the zero set of a regular function that bound pieces missing the ends.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flipping the pieces that do not reach the ends

Let zero be a regular value of a smooth function on a compact manifold with boundary, also along
the boundary, and let the negative boundary points be joined below zero to one set and the positive
ones above zero to another.  The components of a side that miss their set lie in the interior; by
adding a large bump on their closures their sign changes.  Two such steps leave a function whose
zero set is a clopen part of the old one and whose two sides all reach their sets.

## Main results

* `Sutured.exists_neg_side_near`: near a regular zero the negative side is connected.
* `Sutured.exists_flip_neg`: every negative component reaches its set after one step.
* `Sutured.exists_flip`: both sides reach their sets after two steps.
* `Sutured.NotTaut.exists_flip`: the same for a sided height and `R₋`, `R₊`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {G : M → ℝ}

/-- Near a regular zero of a function the negative side lies in one component, whose closure holds
the zero and which has a boundary point if the zero is one. -/
theorem exists_neg_side_near (hG : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ G) {p : M} (hp : G p = 0)
    {v : EuclideanSpace ℝ (Fin n)} (hv0 : (𝓡∂ n).IsBoundaryPoint p → v 0 = 0)
    (hv : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) G p v ≠ (0 : ℝ)) :
    ∃ b, G b < 0 ∧ ((𝓡∂ n).IsBoundaryPoint p → (𝓡∂ n).IsBoundaryPoint b) ∧
      p ∈ closure (connectedComponentIn {x | G x < 0} b) ∧
      ∀ᶠ y in 𝓝 p, G y < 0 → y ∈ connectedComponentIn {x | G x < 0} b := by
  wlog hpos : (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) G p v generalizing v
  · have hneg : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) G p (-v) = -(mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) G p v : ℝ) :=
      ((mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) G p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).map_neg v
    refine this (v := -v) (fun h => by simp [hv0 h]) (fun h => hv ?_) ?_
    · rw [hneg] at h
      exact neg_eq_zero.1 h
    · rw [hneg]
      exact neg_pos.2 ((le_of_not_gt hpos).lt_of_ne hv)
  set φ := extChartAt (𝓡∂ n) p with hφ
  set z₀ := φ p with hz₀
  set R : Set (EuclideanSpace ℝ (Fin n)) := range (𝓡∂ n) with hR
  set g : EuclideanSpace ℝ (Fin n) → ℝ := G ∘ φ.symm with hg
  have hRconv : Convex ℝ R := (𝓡∂ n).convex_range
  have hz₀R : z₀ ∈ R := extChartAt_target_subset_range p (mem_extChartAt_target p)
  have hgs : ContDiffOn ℝ ∞ g φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hG.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  have hud : UniqueDiffOn ℝ φ.target := uniqueDiffOn_extChartAt_target p
  set d : EuclideanSpace ℝ (Fin n) → ℝ := fun z => fderivWithin ℝ g φ.target z v with hd
  have hdc : ContinuousOn d φ.target :=
    (hgs.continuousOn_fderivWithin hud (by simp)).clm_apply continuousOn_const
  have hder : ∀ z ∈ φ.target, HasFDerivWithinAt g (fderivWithin ℝ g φ.target z) R z := fun z hz =>
    ((hgs.differentiableOn (by simp)) z hz).hasFDerivWithinAt.mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem hz)
  have hd0 : 0 < d z₀ := by
    have h : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) G p = fderivWithin ℝ g R z₀ := by
      rw [((hG p).mdifferentiableAt (by simp)).mfderiv]
      rfl
    rw [h, (hder z₀ (mem_extChartAt_target p)).fderivWithin
      (((𝓡∂ n).uniqueDiffOn) z₀ hz₀R)] at hpos
    exact hpos
  -- translations along `v` keep the half space near `z₀`
  obtain ⟨r₁, hr₁, hmove⟩ : ∃ r₁ > 0, ∀ z ∈ R, ∀ t : ℝ, z + t • v ∈ ball z₀ r₁ → z + t • v ∈ R := by
    rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint p with h | h
    · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
        (mem_interior_iff_mem_nhds.1 ((𝓡∂ n).isInteriorPoint_iff.1 h))
      exact ⟨r, hr, fun z _ t ht => interior_subset (s := R)
        (interior_mono (extChartAt_target_subset_range p)
          (mem_interior.2 ⟨ball z₀ r, hsub, isOpen_ball, ht⟩))⟩
    · refine ⟨1, one_pos, fun z hz t _ => ?_⟩
      rw [hR, range_modelWithCornersEuclideanHalfSpace] at hz ⊢
      show (0 : ℝ) ≤ (z + t • v) 0
      simpa [hv0 h] using hz
  obtain ⟨r, hr, hrsub, hrd⟩ : ∃ r > 0, r ≤ r₁ ∧ ∀ z ∈ ball z₀ r ∩ R, z ∈ φ.target ∧ 0 < d z := by
    have h : ∀ᶠ z in 𝓝[R] z₀, z ∈ φ.target ∧ 0 < d z := by
      have h1 : φ.target ∈ 𝓝[R] z₀ := extChartAt_target_mem_nhdsWithin p
      refine (eventually_mem_set.2 h1).and ?_
      rw [← nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 (by
        filter_upwards [mem_nhdsWithin_iff_eventually.1 h1] with z hz
        exact ⟨fun h => extChartAt_target_subset_range p h, hz⟩))]
      exact (hdc z₀ (mem_extChartAt_target p)).eventually (eventually_gt_nhds hd0)
    obtain ⟨r, hr, hsub⟩ := mem_nhdsWithin_iff.1 h
    exact ⟨min r r₁, lt_min hr hr₁, min_le_right _ _,
      fun z hz => hsub ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩⟩
  have hzr : ∀ z ∈ R, ∀ t : ℝ, z + t • v ∈ ball z₀ r → z + t • v ∈ R := fun z hz t ht =>
    hmove z hz t (ball_subset_ball hrsub ht)
  set a : ℝ := r / (4 * (‖v‖ + 1)) with ha
  have hapos : 0 < a := by positivity
  have hav : a * ‖v‖ ≤ r / 4 := by
    rw [ha, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg v]
  have hline : ∀ z ∈ ball z₀ (r / 2) ∩ R, ∀ t ∈ Icc (-a) a, z + t • v ∈ ball z₀ r ∩ R := by
    intro z hz t ht
    have h : z + t • v ∈ ball z₀ r := by
      rw [mem_ball, dist_eq_norm]
      have h1 := mem_ball_iff_norm.1 hz.1
      have h2 : ‖t • v‖ ≤ a * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨ht.1, ht.2⟩) (norm_nonneg v)
      have h3 := norm_add_le (z - z₀) (t • v)
      rw [show z + t • v - z₀ = z - z₀ + t • v by abel]
      linarith
    exact ⟨h, hzr z hz.2 t h⟩
  have hmono : ∀ z ∈ ball z₀ (r / 2) ∩ R,
      StrictMonoOn (fun t : ℝ => g (z + t • v)) (Icc (-a) a) := by
    intro z hz
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (f' := fun t => d (z + t • v)) ?_ ?_ fun t ht => (hrd _ (hline z hz t
        (interior_subset ht))).2
    · exact hgs.continuousOn.comp (by fun_prop) fun t ht => (hrd _ (hline z hz t ht)).1
    · intro t ht
      have hc : HasDerivWithinAt (fun t : ℝ => z + t • v) v (interior (Icc (-a) a)) t := by
        simpa using (((hasDerivAt_id t).smul_const v).const_add z).hasDerivWithinAt
      exact (hder _ (hrd _ (hline z hz t (interior_subset ht))).1).comp_hasDerivWithinAt t hc
        fun s hs => (hline z hz s (interior_subset hs)).2
  have hz₀m : z₀ ∈ ball z₀ (r / 2) ∩ R := ⟨mem_ball_self (half_pos hr), hz₀R⟩
  have h0a : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, hapos.le⟩
  have hma : (-a : ℝ) ∈ Icc (-a) a := ⟨le_rfl, by linarith⟩
  have hg0 : g (z₀ + (0 : ℝ) • v) = 0 := by
    rw [zero_smul, add_zero, hg, comp_apply, hz₀, φ.left_inv (mem_extChartAt_source p), hp]
  -- a convex bottom on which `g` is negative
  obtain ⟨ρ, hρ, hρr, hbot⟩ : ∃ ρ > 0, ρ ≤ r / 2 ∧ ∀ z ∈ ball z₀ ρ ∩ R, g (z + (-a) • v) < 0 := by
    have hc : ContinuousWithinAt (fun z => g (z + (-a) • v)) (ball z₀ (r / 2) ∩ R) z₀ :=
      (hgs.continuousOn.comp (by fun_prop) fun z hz => (hrd _ (hline z hz _ hma)).1) z₀ hz₀m
    have hlt : g (z₀ + (-a) • v) < 0 := hg0 ▸ hmono z₀ hz₀m hma h0a (by linarith)
    obtain ⟨ρ, hρ, hsub⟩ := mem_nhdsWithin_iff.1 (hc.eventually (eventually_lt_nhds hlt))
    exact ⟨min ρ (r / 2), lt_min hρ (half_pos hr), min_le_right _ _, fun z hz =>
      hsub ⟨ball_subset_ball (min_le_left _ _) hz.1,
        ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩⟩
  have hD : ∀ z ∈ ball z₀ ρ ∩ R, z ∈ ball z₀ (r / 2) ∩ R := fun z hz =>
    ⟨ball_subset_ball hρr hz.1, hz.2⟩
  have hz₀D : z₀ ∈ ball z₀ ρ ∩ R := ⟨mem_ball_self hρ, hz₀R⟩
  have htarget : ∀ z ∈ ball z₀ ρ ∩ R, ∀ t ∈ Icc (-a) a, z + t • v ∈ φ.target := fun z hz t ht =>
    (hrd _ (hline z (hD z hz) t ht)).1
  set b : M := φ.symm (z₀ + (-a) • v) with hb
  set B : Set M := (fun z => φ.symm (z + (-a) • v)) '' (ball z₀ ρ ∩ R) with hB
  have hBpre : IsPreconnected B :=
    ((convex_ball z₀ ρ).inter hRconv).isPreconnected.image _
      ((continuousOn_extChartAt_symm p).comp (by fun_prop) fun z hz => htarget z hz _ hma)
  have hBneg : B ⊆ {x | G x < 0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact hbot z hz
  have hreach : ∀ z ∈ ball z₀ ρ ∩ R, ∀ t ∈ Icc (-a) a, g (z + t • v) < 0 →
      φ.symm (z + t • v) ∈ connectedComponentIn {x | G x < 0} b := by
    intro z hz t ht hneg
    set S : Set M := (fun s : ℝ => φ.symm (z + s • v)) '' Icc (-a) t
    have hsub : Icc (-a) t ⊆ Icc (-a) a := Icc_subset_Icc_right ht.2
    have hSpre : IsPreconnected S := isPreconnected_Icc.image _
      ((continuousOn_extChartAt_symm p).comp (by fun_prop) fun s hs => htarget z hz s (hsub hs))
    have hSneg : S ⊆ {x | G x < 0} := by
      rintro _ ⟨s, hs, rfl⟩
      exact ((hmono z (hD z hz)).monotoneOn (hsub hs) ht hs.2).trans_lt hneg
    exact (IsPreconnected.union (φ.symm (z + (-a) • v)) (show _ ∈ B from ⟨z, hz, rfl⟩)
      (show _ ∈ S from ⟨-a, ⟨le_rfl, ht.1⟩, rfl⟩) hBpre hSpre).subset_connectedComponentIn
      (Or.inl ⟨z₀, hz₀D, rfl⟩) (union_subset hBneg hSneg)
      (Or.inr ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  refine ⟨b, hBneg ⟨z₀, hz₀D, rfl⟩, fun h => ?_, ?_, ?_⟩
  · have hm := htarget z₀ hz₀D (-a) hma
    have hbs : b ∈ (chartAt (EuclideanHalfSpace n) p).source := by
      have h1 := φ.map_target hm
      rwa [hφ, extChartAt_source] at h1
    rw [(𝓡∂ n).isBoundaryPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p) hbs]
    show φ b ∈ frontier φ.target
    rw [show φ b = z₀ + (-a) • v from φ.right_inv hm]
    refine ⟨subset_closure hm, fun hi => ?_⟩
    have h0 := (𝓡∂ n).isBoundaryPoint_iff.1 h
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h0
    have hi' := interior_mono (extChartAt_target_subset_range p) hi
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hi'
    have hz0 : z₀ 0 = 0 := by
      change _ = z₀ 0 at h0
      exact h0.symm
    have h1 : (0 : ℝ) < (z₀ + (-a) • v) 0 := hi'
    simp [hv0 h, hz0] at h1
  · have hc : ContinuousWithinAt (fun t : ℝ => φ.symm (z₀ + t • v)) (Icc (-a) 0) 0 :=
      ((continuousOn_extChartAt_symm p).comp (by fun_prop) fun t ht =>
        htarget z₀ hz₀D t ⟨ht.1, ht.2.trans hapos.le⟩) 0 ⟨by linarith, le_rfl⟩
    have he : φ.symm (z₀ + (0 : ℝ) • v) = p := by
      rw [zero_smul, add_zero, hz₀, φ.left_inv (mem_extChartAt_source p)]
    rw [← he]
    refine closure_mono ?_ ((hc.mono Ico_subset_Icc_self).mem_closure_image
      (by rw [closure_Ico (by linarith)]; exact ⟨by linarith, le_rfl⟩))
    rintro _ ⟨t, ht, rfl⟩
    exact hreach z₀ hz₀D t ⟨ht.1, by linarith [ht.2]⟩
      (hg0 ▸ hmono z₀ hz₀m ⟨ht.1, by linarith [ht.2]⟩ h0a ht.2)
  · filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ n) p,
      (continuousAt_extChartAt (I := 𝓡∂ n) p).preimage_mem_nhds (ball_mem_nhds z₀ hρ)]
      with y hy hyb hneg
    have hz : φ y ∈ ball z₀ ρ ∩ R :=
      ⟨hyb, extChartAt_target_subset_range p (φ.map_source hy)⟩
    have h := hreach _ hz 0 h0a (by rwa [zero_smul, add_zero, hg, comp_apply, φ.left_inv hy])
    rwa [zero_smul, add_zero, φ.left_inv hy] at h

variable [T2Space M] [CompactSpace M]

/-- One step: the negative components that miss `A` become positive.  Every positive point is then
joined above zero to one that was positive. -/
theorem exists_flip_neg (hG : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ G)
    (hreg : ∀ p, G p = 0 → ∃ v : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint p → v 0 = 0) ∧ mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) G p v ≠ (0 : ℝ))
    (hcomp : ∀ x : M, (connectedComponent x ∩ (𝓡∂ n).boundary M).Nonempty) {A : Set M}
    (hA : ∀ z ∈ (𝓡∂ n).boundary M, G z < 0 →
      (connectedComponentIn {x | G x < 0} z ∩ A).Nonempty) :
    ∃ G' : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ G' ∧
      (∃ U : Set M, IsOpen U ∧ (𝓡∂ n).boundary M ⊆ U ∧ EqOn G' G U) ∧
      (∃ T : Set M, IsOpen T ∧ {x | G' x = 0} = {x | G x = 0} ∩ T) ∧
      (∀ p, G' p = 0 → G' =ᶠ[𝓝 p] G) ∧
      (∀ z, 0 < G z → 0 < G' z) ∧
      (∀ z, G' z < 0 → (connectedComponentIn {x | G' x < 0} z ∩ A).Nonempty) ∧
      ∀ z, 0 < G' z → ∃ b, 0 < G b ∧ b ∈ connectedComponentIn {x | 0 < G' x} z := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace n) M
  have hno : IsOpen {x | G x < 0} := isOpen_lt hG.continuous continuous_const
  -- the closed set of the zeros and negative points of the bad components
  set good : Set M := {z | G z < 0 ∧ (connectedComponentIn {x | G x < 0} z ∩ A).Nonempty}
  have hgood : IsOpen good := by
    refine isOpen_iff_mem_nhds.2 fun z hz => mem_of_superset
      ((hno.connectedComponentIn).mem_nhds (mem_connectedComponentIn hz.1)) fun y hy => ?_
    exact ⟨connectedComponentIn_subset {x | G x < 0} _ hy, connectedComponentIn_eq hy ▸ hz.2⟩
  choose! β hβneg hβbd hβcl hβev using fun p (hp : G p = 0) =>
    let ⟨v, hv0, hv⟩ := hreg p hp
    exists_neg_side_near hG hp hv0 hv
  set K : Set M := {z | (G z < 0 ∧ z ∉ good) ∨ (G z = 0 ∧ β z ∉ good)} with hKdef
  have hside : ∀ p, G p = 0 → ∀ᶠ y in 𝓝 p, G y < 0 → (y ∈ good ↔ β p ∈ good) := fun p hp => by
    filter_upwards [hβev p hp] with y hy hyn
    have heq := connectedComponentIn_eq (hy hyn)
    exact ⟨fun h => ⟨hβneg p hp, heq ▸ h.2⟩, fun h => ⟨hyn, heq ▸ h.2⟩⟩
  have hzero : ∀ p, G p = 0 → ∀ᶠ y in 𝓝 p, G y = 0 → (β y ∈ good ↔ β p ∈ good) := fun p hp => by
    filter_upwards [(hside p hp).eventually_nhds] with y hy hy0
    obtain ⟨w, ⟨hw, hwβ⟩, hwc⟩ := mem_closure_iff_nhds.1 (hβcl y hy0) _
      (hy.and (hside y hy0))
    have hwn : G w < 0 := connectedComponentIn_subset {x | G x < 0} _ hwc
    exact (hwβ hwn).symm.trans (hw hwn)
  have hK : IsClosed K := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    rw [mem_compl_iff, hKdef, mem_ofPred_eq, not_or, not_and, not_and, not_not, not_not] at hz
    rcases lt_trichotomy (G z) 0 with h | h | h
    · filter_upwards [hgood.mem_nhds (hz.1 h)] with y hy
      rintro (⟨-, hy'⟩ | ⟨hy', -⟩)
      · exact hy' hy
      · exact hy.1.ne hy'
    · filter_upwards [hside z h, hzero z h] with y hy1 hy2
      rintro (⟨hn, hy'⟩ | ⟨h0, hy'⟩)
      · exact hy' ((hy1 hn).2 (hz.2 h))
      · exact hy' ((hy2 h0).2 (hz.2 h))
    · filter_upwards [hG.continuous.continuousAt.eventually (eventually_gt_nhds h)] with y hy
      rintro (⟨hy', -⟩ | ⟨hy', -⟩) <;> linarith
  have hKbd : ∀ z ∈ (𝓡∂ n).boundary M, z ∉ K := by
    rintro z hz (⟨hn, hz'⟩ | ⟨h0, hz'⟩)
    · exact hz' ⟨hn, hA z hz hn⟩
    · exact hz' ⟨hβneg z h0, hA _ (hβbd z h0 hz) (hβneg z h0)⟩
  -- the rest of the points with `G ≤ 0`
  set K' : Set M := {z | G z ≤ 0 ∧ z ∉ K} with hK'def
  have hK' : IsClosed K' := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    rw [mem_compl_iff, hK'def, mem_ofPred_eq, not_and, not_not] at hz
    rcases le_or_gt (G z) 0 with h | h
    swap
    · filter_upwards [hG.continuous.continuousAt.eventually (eventually_gt_nhds h)] with y hy
      exact fun hy' => hy.not_ge hy'.1
    rcases hz h with ⟨hn, hzg⟩ | ⟨h0, hzg⟩
    · filter_upwards [(hno.connectedComponentIn).mem_nhds (mem_connectedComponentIn hn)] with y hy
      have hyn : G y < 0 := connectedComponentIn_subset {x | G x < 0} _ hy
      exact fun hy' => hy'.2 (Or.inl ⟨hyn, fun hg' => hzg ⟨hn, connectedComponentIn_eq hy ▸ hg'.2⟩⟩)
    · filter_upwards [hside z h0, hzero z h0] with y hy1 hy2
      rintro ⟨hy, hyK⟩
      rcases hy.lt_or_eq with hn | he
      · exact hyK (Or.inl ⟨hn, fun hg' => hzg ((hy1 hn).1 hg')⟩)
      · exact hyK (Or.inr ⟨he, fun hg' => hzg ((hy2 he).1 hg')⟩)
  -- a bump that is one on the bad closed set
  have hbdc : IsClosed ((𝓡∂ n).boundary M) := (𝓡∂ n).isClosed_boundary (n := ∞) (by simp)
  obtain ⟨φ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ n) (n := ⊤)
    (hK'.union hbdc) hK
    (disjoint_left.2 fun z hz hzK => hz.elim (fun h => h.2 hzK) fun h => hKbd z h hzK)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuous.continuousOn
  set C' : ℝ := |C| + 1
  set G' : M → ℝ := fun z => G z + C' * φ z with hG'
  have hC' : 0 < C' := by positivity
  have heK' : ∀ z ∈ K', G' z = G z := fun z hz => by
    show G z + C' * φ z = G z
    rw [(eventually_nhdsSet_iff_forall.1 h0 z (Or.inl hz)).self_of_nhds, mul_zero, add_zero]
  have heK : ∀ z ∈ K, 0 < G' z := fun z hz => by
    show 0 < G z + C' * φ z
    rw [(eventually_nhdsSet_iff_forall.1 h1 z hz).self_of_nhds, mul_one]
    have h := hC z (mem_univ z)
    rw [Real.norm_eq_abs] at h
    linarith [neg_le_of_abs_le h, le_abs_self C]
  have hpos : ∀ z, 0 < G z → 0 < G' z := fun z hz =>
    add_pos_of_pos_of_nonneg hz (mul_nonneg hC'.le (h01 z).1)
  have hzeroK' : ∀ z, G' z ≤ 0 → z ∈ K' := fun z hz => by
    rcases le_or_gt (G z) 0 with h | h
    · exact ⟨h, fun hzK => (heK z hzK).not_ge hz⟩
    · exact absurd hz (hpos z h).not_ge
  have hnegset : {x | G' x < 0} = good := by
    ext z
    constructor
    · intro hz
      have h : z ∈ K' := hzeroK' z (le_of_lt hz)
      have hn : G z < 0 := by rwa [← heK' z h]
      exact of_not_not fun hzg => h.2 (Or.inl ⟨hn, hzg⟩)
    · intro hz
      show G' z < 0
      rw [heK' z ⟨hz.1.le, fun hzK => hzK.elim (fun h => h.2 hz) fun h => hz.1.ne h.1⟩]
      exact hz.1
  refine ⟨G', hG.add (contMDiff_const.mul φ.contMDiff), ?_, ⟨Kᶜ, hK.isOpen_compl, ?_⟩,
    fun p hp => ?_, hpos, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨U, hUo, hU, hφ⟩ := (eventually_nhdsSet_iff_exists).1 h0
    exact ⟨U, hUo, subset_union_right.trans hU, fun z hz => by
      show G z + C' * φ z = G z
      rw [hφ z hz, mul_zero, add_zero]⟩
  · ext z
    constructor
    · intro hz
      have hz' : G' z = 0 := hz
      have h := hzeroK' z hz'.le
      exact ⟨(heK' z h).symm.trans hz', h.2⟩
    · rintro ⟨hz, hzK⟩
      have hz' : G z = 0 := hz
      exact (heK' z ⟨hz'.le, hzK⟩).trans hz'
  · filter_upwards [eventually_nhdsSet_iff_forall.1 h0 p (Or.inl (hzeroK' p hp.le))] with y hy
    show G y + C' * φ y = G y
    rw [hy, mul_zero, add_zero]
  · have hzg : z ∈ good := hnegset.subset hz
    obtain ⟨q, hq, hqA⟩ := hzg.2
    refine ⟨q, isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (F := {x | G x < 0}) hzg.1) (fun y hy => ?_) hq, hqA⟩
    refine hnegset.symm.subset ⟨connectedComponentIn_subset {x | G x < 0} _ hy, ?_⟩
    rw [← connectedComponentIn_eq hy]
    exact hzg.2
  · -- a positive point is joined to a point that was positive
    by_cases hGz : 0 < G z
    · exact ⟨z, hGz, mem_connectedComponentIn hz⟩
    have hzK : z ∈ K := of_not_not fun hzK => hGz (by
      rwa [← heK' z ⟨not_lt.1 hGz, hzK⟩])
    obtain ⟨p, hp, hpz⟩ : ∃ p, G p = 0 ∧ p ∈ K ∧ p ∈ connectedComponentIn {x | 0 < G' x} z := by
      rcases hzK with ⟨hn, hzg⟩ | ⟨h0', hzg⟩
      swap
      · exact ⟨z, h0', Or.inr ⟨h0', hzg⟩, mem_connectedComponentIn hz⟩
      set V := connectedComponentIn {x | G x < 0} z
      have hVK : closure V ⊆ K := closure_minimal (fun y hy => Or.inl
        ⟨connectedComponentIn_subset {x | G x < 0} _ hy, fun hyg => hzg ⟨hn,
          connectedComponentIn_eq hy ▸ hyg.2⟩⟩) hK
      obtain ⟨p, hpc, hp⟩ : ∃ p ∈ closure V, G p = 0 := by
        by_contra hne
        push Not at hne
        have hle : closure V ⊆ {x | G x ≤ 0} := closure_minimal
          (fun y hy => le_of_lt (α := ℝ) (connectedComponentIn_subset {x | G x < 0} z hy))
          (isClosed_le hG.continuous continuous_const)
        have hV : closure V ⊆ V := isPreconnected_connectedComponentIn.closure
          |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hn))
            fun y hy => lt_of_le_of_ne (hle hy) (hne y hy)
        obtain ⟨w, hwV, hwbd⟩ := hcomp z
        have hw : w ∈ V := (IsClopen.connectedComponent_subset
          ⟨closure_subset_iff_isClosed.1 hV, hno.connectedComponentIn⟩
          (mem_connectedComponentIn hn)) hwV
        exact hKbd w hwbd (hVK (subset_closure hw))
      refine ⟨p, hp, hVK hpc, ?_⟩
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn (F := {x | G x < 0}) hn))
        (show closure V ⊆ {x | 0 < G' x} from fun y hy => heK y (hVK hy)) hpc
    obtain ⟨v, hv0, hv⟩ := hreg p hp
    obtain ⟨b, hb, -, hpb, -⟩ := exists_neg_side_near hG.neg (G := fun x => -G x) (p := p)
      (by simp [hp]) (v := v) hv0 (by
        show mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (-G) p v ≠ (0 : ℝ)
        rw [mfderiv_neg]
        exact fun h => hv (neg_eq_zero.1 h))
    have hb' : 0 < G b := by simpa using hb
    refine ⟨b, hb', ?_⟩
    rw [connectedComponentIn_eq hpz.2]
    set V' := connectedComponentIn {x | -G x < 0} b
    have hV' : IsPreconnected (insert p V') := isPreconnected_connectedComponentIn.subset_closure
      (subset_insert _ _) (insert_subset hpb subset_closure)
    exact hV'.subset_connectedComponentIn (mem_insert p V') (insert_subset (heK p hpz.1)
      fun y hy => hpos y (by simpa using connectedComponentIn_subset {x | -G x < 0} _ hy))
      (Or.inr (mem_connectedComponentIn hb))

/-- **Flip.**  A regular function whose boundary points reach the two ends on their sides is
changed away from the boundary so that all points do; the zero set becomes a clopen part. -/
theorem exists_flip (hG : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ G)
    (hreg : ∀ p, G p = 0 → ∃ v : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint p → v 0 = 0) ∧ mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) G p v ≠ (0 : ℝ))
    (hcomp : ∀ x : M, (connectedComponent x ∩ (𝓡∂ n).boundary M).Nonempty) {A B : Set M}
    (hA : ∀ z ∈ (𝓡∂ n).boundary M, G z < 0 →
      (connectedComponentIn {x | G x < 0} z ∩ A).Nonempty)
    (hB : ∀ z ∈ (𝓡∂ n).boundary M, 0 < G z →
      (connectedComponentIn {x | 0 < G x} z ∩ B).Nonempty) :
    ∃ G' : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ G' ∧
      (∃ U : Set M, IsOpen U ∧ (𝓡∂ n).boundary M ⊆ U ∧ EqOn G' G U) ∧
      (∃ T : Set M, IsOpen T ∧ {x | G' x = 0} = {x | G x = 0} ∩ T) ∧
      (∀ p, G' p = 0 → G' =ᶠ[𝓝 p] G) ∧
      (∀ z, G' z < 0 → (connectedComponentIn {x | G' x < 0} z ∩ A).Nonempty) ∧
      ∀ z, 0 < G' z → (connectedComponentIn {x | 0 < G' x} z ∩ B).Nonempty := by
  obtain ⟨G₁, hG₁, ⟨U₁, hU₁o, hU₁, he₁⟩, ⟨T₁, hT₁, hzero₁⟩, hloc₁, hpos₁, hneg₁, -⟩ :=
    exists_flip_neg hG hreg hcomp hA
  have hreg₁ : ∀ p, -G₁ p = 0 → ∃ v : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint p → v 0 = 0) ∧
        mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (fun x => -G₁ x) p v ≠ (0 : ℝ) := by
    intro p hp
    have hp₁ : G₁ p = 0 := neg_eq_zero.1 hp
    obtain ⟨v, hv0, hv⟩ := hreg p ((hloc₁ p hp₁).self_of_nhds ▸ hp₁)
    refine ⟨v, hv0, ?_⟩
    show mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (-G₁) p v ≠ (0 : ℝ)
    rw [mfderiv_neg, (hloc₁ p hp₁).mfderiv_eq]
    exact fun h => hv (neg_eq_zero.1 h)
  obtain ⟨G₂, hG₂, ⟨U₂, hU₂o, hU₂, he₂⟩, ⟨T₂, hT₂, hzero₂⟩, hloc₂, hpos₂, hneg₂, hjoin₂⟩ :=
    exists_flip_neg (G := fun x => -G₁ x) hG₁.neg hreg₁ hcomp (A := B) (by
      intro z hz hn
      have hn₁ : 0 < G₁ z := by simpa using hn
      have hzG : 0 < G z := he₁ (hU₁ hz) ▸ hn₁
      obtain ⟨q, hq, hqB⟩ := hB z hz hzG
      refine ⟨q, isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (F := {x | 0 < G x}) hzG) (fun y hy => ?_) hq, hqB⟩
      exact neg_neg_iff_pos.2 (hpos₁ y (connectedComponentIn_subset {x | 0 < G x} z hy)))
  refine ⟨fun x => -G₂ x, hG₂.neg, ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, subset_inter hU₁ hU₂, fun z hz => ?_⟩,
    ⟨T₁ ∩ T₂, hT₁.inter hT₂, ?_⟩, fun p hp => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · show -G₂ z = G z
    rw [he₂ hz.2, neg_neg, he₁ hz.1]
  · ext z
    have h1 := Set.ext_iff.1 hzero₁ z
    have h2 := Set.ext_iff.1 hzero₂ z
    simp only [mem_ofPred_eq, mem_inter_iff, neg_eq_zero] at h1 h2 ⊢
    rw [h2, h1, and_assoc]
  · have hp₂ : G₂ p = 0 := neg_eq_zero.1 hp
    have hp₁ : G₁ p = 0 := neg_eq_zero.1 ((hloc₂ p hp₂).self_of_nhds.symm.trans hp₂)
    filter_upwards [hloc₂ p hp₂, hloc₁ p hp₁] with y hy hy'
    show -G₂ y = G y
    rw [hy, neg_neg, hy']
  · -- below zero every point is joined to one that was below zero after the first step
    have hz' : 0 < G₂ z := neg_neg_iff_pos.1 hz
    obtain ⟨b, hb, hbz⟩ := hjoin₂ z hz'
    have hb₁ : G₁ b < 0 := neg_pos.1 hb
    obtain ⟨q, hq, hqA⟩ := hneg₁ b hb₁
    rw [show {x | -G₂ x < 0} = {x | 0 < G₂ x} by ext x; simp, connectedComponentIn_eq hbz]
    exact ⟨q, isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (F := {x | G₁ x < 0}) hb₁) (fun y hy =>
        hpos₂ y (neg_pos.2 (connectedComponentIn_subset {x | G₁ x < 0} b hy))) hq, hqA⟩
  · rw [show {x | 0 < -G₂ x} = {x | G₂ x < 0} by ext x; simp]
    exact hneg₂ z (neg_pos.1 hz)

namespace NotTaut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N] {o : Manifold.Orientation (𝓡∂ 3) N}
  {γ : SuturedManifold o} {F : N → ℝ}

/-- **Flip of a sided height.**  A sided height whose boundary points reach `R₋` and `R₊` on
their sides is changed away from the boundary into one all of whose points do. -/
theorem exists_flip (hF : IsSidedHeight γ F)
    (hN : ∀ x : N, (connectedComponent x ∩ (𝓡∂ 3).boundary N).Nonempty)
    (hneg : ∀ y ∈ (𝓡∂ 3).boundary N, F y < 0 →
      (connectedComponentIn {x | F x < 0} y ∩ γ.rMinus).Nonempty)
    (hpos : ∀ y ∈ (𝓡∂ 3).boundary N, 0 < F y →
      (connectedComponentIn {x | 0 < F x} y ∩ γ.rPlus).Nonempty) :
    ∃ F' : N → ℝ, IsSidedHeight γ F' ∧ (∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary N), F' q = F q) ∧
      (∃ O, IsOpen O ∧ F' ⁻¹' {0} = F ⁻¹' {0} ∩ O) ∧
      (∀ x, F' x < 0 → (connectedComponentIn {x | F' x < 0} x ∩ γ.rMinus).Nonempty) ∧
      ∀ x, 0 < F' x → (connectedComponentIn {x | 0 < F' x} x ∩ γ.rPlus).Nonempty := by
  obtain ⟨F', hF', ⟨U, hUo, hU, he⟩, ⟨O, hO, hzero⟩, hloc, hn, hp⟩ :=
    Sutured.exists_flip hF.contMDiff hF.regular hN hneg hpos
  have hR : γ.rPlus ∪ γ.rMinus ⊆ (𝓡∂ 3).boundary N := by
    rw [γ.boundary_eq]
    exact subset_union_left.trans subset_union_left
  refine ⟨F', ⟨hF.toIsRegularHeight.of_eventuallyEq hF' hloc, fun x hx => ?_, fun x hx => ?_⟩,
    eventually_nhdsSet_iff_exists.2 ⟨U, hUo, hU, he⟩, ⟨O, hO, hzero⟩, hn, hp⟩
  · rw [he (hU (hR (Or.inr hx)))]
    exact hF.neg_of_mem x hx
  · rw [he (hU (hR (Or.inl hx)))]
    exact hF.pos_of_mem x hx

end NotTaut

end Sutured

end
