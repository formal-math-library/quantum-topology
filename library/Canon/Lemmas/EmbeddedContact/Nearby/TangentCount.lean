/-
The intersection number of a holomorphic curve with a disc that is tangent to it.
-/
import Canon.Lemmas.EmbeddedContact.Index.Pieces
import Canon.Lemmas.EmbeddedContact.Local.Branches
import Canon.Lemmas.EmbeddedContact.Nearby.LocalCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveCount

/-!
# Tangent discs

All intersections of an immersed holomorphic disc with a holomorphic curve are positive.  So the
disc meets the curve at least twice, if it is tangent to the curve at some point.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.forall_mem_image`: a disc that has a part in a curve
  lies in it.
* `EmbeddedContact.IsIntersectionCount.two_le`: tangent discs.
-/

open Complex Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {D : ℂ → ℝ × M}
  {U V : Set ℂ} {a : ℂ} {u : Parametrisation M}

namespace Parametrisation.IsTamedCurve

omit [T2Space M] in
/-- **An immersed disc through a point of a curve** has a part in the curve, or the point is
isolated. -/
theorem eventually_mem_image_or (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X)
    (hD : IsHolomorphicMap X U D) (hU : IsOpen U) (ha : a ∈ U)
    (hd : curveDeriv (planeMap ∅ D) a ≠ 0) {ζ : u.Domain} (hζ : ζ ∈ u.interior)
    (h0 : u.map ζ = D a) : (∀ᶠ z in 𝓝 a, D z ∈ u.image) ∨
      ∀ᶠ r in 𝓝 (a, ζ), D r.1 = u.map r.2 → r = (a, ζ) := by
  have := hu.2.1
  let χ := chartAt ℂ ζ
  have hχ : ζ ∈ χ.source := mem_chart_source ℂ ζ
  have hU₁ : IsOpen (χ.target ∩ χ.symm ⁻¹' u.interior) :=
    χ.isOpen_inter_preimage_symm hu.isOpen_interior
  have hb : χ ζ ∈ χ.target ∩ χ.symm ⁻¹' u.interior :=
    ⟨χ.map_source hχ, by rwa [mem_preimage, χ.left_inv hχ]⟩
  rcases IsHolomorphicMap.exists_factor hX (hu.isHolomorphicMap_chart ζ) hU₁ hD hU hb ha
    (by rw [comp_apply, χ.left_inv hχ, h0]) hd with ⟨N, hN, N', hN', h1⟩ | ⟨θ, hθ, hθa, h1⟩
  · right
    obtain ⟨c, hc, Φ, J, hΦ, -, hΦD, -⟩ := hD.exists_isBox hX hU ha hd
    have h2 : ∀ᶠ z in 𝓝 a, D z = D a → z = a := by
      filter_upwards [ball_mem_nhds a (mul_pos hc three_pos)] with z hz h2
      have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
      have h3 : ‖(c : ℂ)⁻¹ * (z - a)‖ < 3 := by
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hc.le, inv_mul_lt_iff₀ hc]
        exact mem_ball_iff_norm.1 hz
      have h4 := hΦD _ h3
      rw [mul_inv_cancel_left₀ hc', add_sub_cancel, h2] at h4
      have h5 := hΦD 0 (by simp)
      rw [mul_zero, add_zero, ← h4] at h5
      have h6 := congrArg Prod.fst (hΦ.injOn (by simp) (by simpa using h3) h5)
      exact sub_eq_zero.1 ((mul_eq_zero.1 h6.symm).resolve_left (inv_ne_zero hc'))
    filter_upwards [continuousAt_fst.eventually (h2.and hN'), continuousAt_snd.eventually
      ((χ.open_source.eventually_mem hχ).and ((χ.continuousAt hχ).eventually_mem hN))]
      with r h3 h4 h5
    have h6 : r.2 = ζ := χ.injOn h4.1 hχ (h1 _ h4.2 _ h3.2 (by
      rw [comp_apply, χ.left_inv h4.1, h5]))
    exact Prod.ext (h3.1 (by rw [h5, h6, h0])) h6
  · left
    have h2 : ∀ᶠ w in 𝓝 (χ ζ), D (θ w) ∈ u.image := by
      filter_upwards [h1, hU₁.mem_nhds hb] with w h2 h3 using ⟨_, h3.2, h2⟩
    rcases hθ.eventually_constant_or_nhds_le_map_nhds with h3 | h3
    · have h4 : ∀ᶠ y in 𝓝 ζ, u.map y = u.map ζ := eventually_of_chartAt (by
        filter_upwards [h1, h3] with w h1 h3
        rw [h0, ← hθa, ← h3]
        exact h1)
      have := neBot_nhdsNE ζ
      obtain ⟨y, h5, h6⟩ := ((eventually_nhdsWithin_of_eventually_nhds h4).and
        (hu.eventually_map_ne hX hζ)).exists
      exact absurd h5 h6
    · rw [hθa] at h3
      exact h3 h2

/-- **A disc with a part in a curve** lies in the curve. -/
theorem forall_mem_image (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X)
    (hD : IsHolomorphicMap X U D) (hU : IsOpen U) (hV : IsPreconnected V) (hVU : V ⊆ U)
    (hd : ∀ z ∈ V, curveDeriv (planeMap ∅ D) z ≠ 0) (ha : a ∈ V)
    (h : ∀ᶠ z in 𝓝 a, D z ∈ u.image) : ∀ z ∈ V, D z ∈ u.image := by
  have := hu.2.1
  refine fun z hz => (hV.subset_of_closure_inter_subset (isOpen_setOfPred_eventually_nhds
    (p := fun z => D z ∈ u.image)) ⟨a, ha, h⟩ (fun y hy => ?_) hz).self_of_nhds
  by_contra hyA
  have hDy : ContinuousAt D y := (hD.1.contMDiffAt (hU.mem_nhds (hVU hy.2))).continuousAt
  have h1 : ∀ᶠ z in 𝓝 y, ∀ w ∈ {w ∈ u.interior | |(u.map w).1| ≤ |(D y).1| + 1},
      D z = u.map w → z = y := by
    refine (hu.isCompact_height _).eventually_forall_of_forall_eventually
      (P := fun z w => D z = u.map w → z = y) fun ζ hζ => ?_
    by_cases h0 : u.map ζ = D y
    · exact ((hu.eventually_mem_image_or hX hD hU (hVU hy.2) (hd y hy.2) hζ.1 h0).resolve_left
        hyA).mono fun r hr h2 => congrArg Prod.fst (hr h2)
    · have h2 : ContinuousAt u.map ζ :=
        (hu.2.2.2.2.1.contMDiffAt (hu.isOpen_interior.mem_nhds hζ.1)).continuousAt
      have h3 : ContinuousAt (fun r : ℂ × u.Domain => (D r.1, u.map r.2)) (y, ζ) :=
        (hDy.comp (f := Prod.fst) (x := (y, ζ)) continuousAt_fst).prodMk
          (h2.comp (f := Prod.snd) (x := (y, ζ)) continuousAt_snd)
      exact (h3.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds (Ne.symm h0))).mono
        fun r hr h2 => absurd h2 hr
  have h2 : ∀ᶠ z in 𝓝 y, |(D z).1| < |(D y).1| + 1 :=
    hDy.fst.abs.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨z, hz, h3, h4⟩ := ((mem_closure_iff_frequently.1 hy.1).and_eventually (h1.and h2)).exists
  obtain ⟨w, hw, h5⟩ := Eventually.self_of_nhds hz
  refine hyA (h3 w ⟨hw, ?_⟩ h5.symm ▸ hz)
  rw [h5]
  exact h4.le

end Parametrisation.IsTamedCurve

/-- **A tangent disc** meets a curve at least twice. -/
theorem IsIntersectionCount.two_le [CompactSpace M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hX : IsTamedStructure α X) (hu : u.IsTamedCurve α X) {c : (ℂ → ℝ × M) → ℤ}
    (hc : IsIntersectionCount α u c) (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) {R : ℝ}
    (hR : 1 < R) (hDX : IsHolomorphicMap X (ball 0 R) D) (hDu : ∀ z, ‖z‖ = 1 → D z ∉ u.image)
    (hD1 : ∀ z : ℂ, ‖z‖ ≤ 1 → curveDeriv (planeMap ∅ D) z ≠ 0) {ζ : u.Domain}
    (hζ : ζ ∈ u.interior) (h0 : u.map ζ = D 0)
    (ht : range (curveDeriv u ζ) ⊆ range (curveDeriv (planeMap ∅ D) (0 : ℂ))) : 2 ≤ c D := by
  classical
  have := hu.2.1
  have := hu.2.2.2.1
  have hΩ : IsOpen (ball (0 : ℂ) 1 ×ˢ u.interior) := isOpen_ball.prod hu.isOpen_interior
  have hB : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  let S : Set (ℂ × u.Domain) := {r | r ∈ ball (0 : ℂ) 1 ×ˢ u.interior ∧ D r.1 = u.map r.2}
  have hS : IsCompact S := by
    convert (hu.isCompact_common_disc (H := fun q => D q.2) (hD.continuous.comp continuous_snd)
      fun _ _ => hDu).image continuous_snd using 1
    ext r
    exact ⟨fun h => ⟨(0, r), ⟨⟨le_rfl, zero_le_one⟩, h⟩, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h.2⟩
  -- the common points are isolated
  have hi (r : ℂ × u.Domain) (hr : r ∈ S) : ∀ᶠ q in 𝓝 r, D q.1 = u.map q.2 → q = r := by
    have h1 : r.1 ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hr.1.1
    refine (hu.eventually_mem_image_or hX.toIsInvariantStructure hDX isOpen_ball (hB h1)
      (hD1 _ (mem_closedBall_zero_iff.1 h1)) hr.1.2 hr.2.symm).resolve_left fun h2 => ?_
    exact hDu 1 norm_one (hu.forall_mem_image hX.toIsInvariantStructure hDX isOpen_ball
      (convex_closedBall (0 : ℂ) 1).isPreconnected hB
      (fun z hz => hD1 z (mem_closedBall_zero_iff.1 hz)) h1 h2 1 (by simp))
  have hSf : S.Finite := by
    obtain ⟨t, -, ht⟩ := hS.elim_nhds_subcover _ hi
    refine t.finite_toSet.subset fun q hq => ?_
    obtain ⟨r, hr, h2⟩ := mem_iUnion₂.1 (ht hq)
    exact (h2 hq.2 : q = r) ▸ hr
  obtain ⟨O, hO, hOd⟩ := hSf.t2_separation
  have h1 (r : ℂ × u.Domain) (hr : r ∈ S) := hu.exists_hasIntersectionNumber hα hX hD hDX
    isOpen_ball (hB (ball_subset_closedBall hr.1.1))
    (hD1 _ (mem_closedBall_zero_iff.1 (ball_subset_closedBall hr.1.1))) hr.1.2 hr.2.symm (hi r hr)
    (inter_mem ((hO r).2.mem_nhds (hO r).1) (hΩ.mem_nhds hr.1))
  choose! Ω hΩO hΩo hrΩ m hm hmn hm2 using h1
  have h2 : HasIntersectionNumber α (ball 0 1 ×ˢ u.interior) D u.map
      (∑ r ∈ hSf.toFinset, (m r : ℤ)) := by
    refine (HasIntersectionNumber.biUnion (fun r hr q hq hrq => ?_) fun r hr =>
      hmn r (hSf.mem_toFinset.1 hr)).mono (iUnion₂_subset fun r hr =>
        (hΩO r (hSf.mem_toFinset.1 hr)).trans inter_subset_right) fun r hr h2 =>
          mem_biUnion (hSf.mem_toFinset.2 ⟨hr, h2⟩) (hrΩ r ⟨hr, h2⟩)
    rw [hSf.coe_toFinset] at hr hq
    exact (hOd hr hq hrq).mono ((hΩO r hr).trans inter_subset_left)
      ((hΩO q hq).trans inter_subset_left)
  have h3 : ((0 : ℂ), ζ) ∈ S := ⟨⟨mem_ball_self one_pos, hζ⟩, h0.symm⟩
  rw [(hc D hD hDu).unique hα he hΩ ?_ h2]
  · exact (Nat.cast_le.2 (hm2 _ h3 ht)).trans (Finset.single_le_sum (f := fun r => (m r : ℤ))
      (fun _ _ => Nat.cast_nonneg _) (hSf.mem_toFinset.2 h3))
  · exact (hD.continuous.comp continuous_fst).continuousOn.prodMk
      (hu.2.2.2.2.1.continuousOn.comp continuousOn_snd fun r hr => hr.2)

end EmbeddedContact
