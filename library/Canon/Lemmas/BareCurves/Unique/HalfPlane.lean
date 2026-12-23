/-
Zeros of families of maps near the translations of a half plane.
-/
import Canon.Lemmas.BareCurves.Unique.Limits
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# An implicit function theorem in the half plane

The equation `z = y` for points `y` and `z` of a half plane is solved by `z = y`. If it is changed
a little, with its first derivatives, and keeps the edge, then it still has a solution `z` for each
`y`, which is smooth in `y` and carries the edge to the edge.

## Main results

* `BareCurves.eventually_exists_eq_zero`: the solutions exist.
* `BareCurves.eventually_apply_eq_zero`: they carry the edge to the edge.
* `BareCurves.tendstoDeriv_of_eq_zero`: they tend to the identity with their derivatives.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff NNReal

noncomputable section

namespace BareCurves

/-- The half plane. -/
theorem mem_range_halfPlane {y : EuclideanSpace ℝ (Fin 2)} : y ∈ range (𝓡∂ 2) ↔ 0 ≤ y 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- The projection to the half plane. -/
def toHalfPlane (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[max (y 0) 0, y 1]

/-- The projection to the half plane does not increase distances. -/
theorem norm_toHalfPlane_sub_le (y y' : EuclideanSpace ℝ (Fin 2)) :
    ‖toHalfPlane y - toHalfPlane y'‖ ≤ ‖y - y'‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_two, toHalfPlane, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have h := abs_max_sub_max_le_abs (y 0) (y' 0) 0
  have h1 := sq_le_sq.2 (h.trans_eq (abs_abs _).symm |>.trans_eq (abs_abs _))
  simpa using h1

/-- **Zeros in a half plane.** A map that is close to a translation has a zero in the half plane if
it moves the points of the edge inwards. -/
theorem exists_eq_zero {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hp : 0 ≤ p 0) (hF : ∀ q, 0 ≤ q 0 → ‖q - p‖ ≤ r →
      ∀ q', 0 ≤ q' 0 → ‖q' - p‖ ≤ r → ‖F q - F q' - (q - q')‖ ≤ 1 / 2 * ‖q - q'‖)
    (h0 : ‖F p‖ ≤ r / 2) (hb : ∀ q, q 0 = 0 → ‖q - p‖ ≤ r → F q 0 ≤ 0) :
    ∃ q, 0 ≤ q 0 ∧ ‖q - p‖ ≤ r ∧ F q = 0 := by
  have hr : 0 ≤ r := by linarith [norm_nonneg (F p)]
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {q | 0 ≤ q 0} ∩ closedBall p r
  have hs : IsComplete s := ((isClosed_le continuous_const
    (PiLp.continuous_apply 2 _ 0)).inter isClosed_closedBall).isComplete
  have hps : p ∈ s := ⟨hp, mem_closedBall_self hr⟩
  let f (q : EuclideanSpace ℝ (Fin 2)) := toHalfPlane (q - F q)
  have hP {q : EuclideanSpace ℝ (Fin 2)} (hq : 0 ≤ q 0) : toHalfPlane q = q := by
    ext k
    fin_cases k <;> simp [toHalfPlane, hq]
  have hf {q q'} (hq : q ∈ s) (hq' : q' ∈ s) : ‖f q - f q'‖ ≤ 1 / 2 * ‖q - q'‖ := by
    refine (norm_toHalfPlane_sub_le _ _).trans ?_
    have h := hF q hq.1 (mem_closedBall_iff_norm.1 hq.2) q' hq'.1 (mem_closedBall_iff_norm.1 hq'.2)
    rw [← norm_neg] at h
    refine (congrArg norm ?_).trans_le h
    abel
  have hfs : MapsTo f s s := fun q hq => by
    refine ⟨by simp [f, toHalfPlane], mem_closedBall_iff_norm.2 ?_⟩
    have h1 : ‖f p - p‖ ≤ r / 2 := by
      have h2 := norm_toHalfPlane_sub_le (p - F p) p
      rw [hP hp, sub_sub_cancel_left, norm_neg] at h2
      exact h2.trans h0
    have h2 := mem_closedBall_iff_norm.1 hq.2
    calc ‖f q - p‖ ≤ ‖f q - f p‖ + ‖f p - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 / 2 * ‖q - p‖ + r / 2 := add_le_add (hf hq hps) h1
      _ ≤ r := by linarith
  obtain ⟨q, hq, hqf, -⟩ := ContractingWith.exists_fixedPoint' (K := 1 / 2) hs hfs
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simpa using hf a.2 b.2⟩ hps (edist_ne_top _ _)
  have h1 : toHalfPlane (q - F q) = q := hqf
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h1
  have h3 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h1
  simp only [toHalfPlane, PiLp.sub_apply] at h2 h3
  refine ⟨q, hq.1, mem_closedBall_iff_norm.1 hq.2, ?_⟩
  have h4 : max (q 0 - F q 0) 0 = q 0 := by simpa using h2
  have h5 : F q 1 = 0 := by
    have h6 : q 1 - F q 1 = q 1 := by simpa using h3
    linarith
  have h6 : F q 0 = 0 := by
    rcases le_total (q 0 - F q 0) 0 with h | h
    · rw [max_eq_right h] at h4
      have h7 := hb q h4.symm (mem_closedBall_iff_norm.1 hq.2)
      linarith
    · rw [max_eq_left h] at h4
      linarith
  ext k
  fin_cases k
  exacts [h6, h5]

section Family

variable {T : Type*} {l : Filter T} {y₀ : EuclideanSpace ℝ (Fin 2)}
  {Φ : T → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  (hΦ : TendstoDeriv l (range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)) (y₀, y₀) Φ 0
    (ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _))
  (hb : ∀ᶠ q in l ×ˢ 𝓝[range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)] (y₀, y₀), q.2.1 0 = 0 → q.2.2 0 = 0 →
    Φ q.1 q.2 0 = 0)

include hΦ hb

/-- A neighbourhood in which the functions are close to differences. -/
private theorem exists_ball {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ r > 0, r ≤ r₀ ∧ ∀ᶠ t in l,
    ∀ y z y' z' : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 → 0 ≤ z 0 → 0 ≤ y' 0 → 0 ≤ z' 0 →
      ‖y - y₀‖ < r → ‖z - y₀‖ < r → ‖y' - y₀‖ < r → ‖z' - y₀‖ < r →
        ‖Φ t (y, z) - Φ t (y', z') - ((z - z') - (y - y'))‖ ≤
          1 / 4 * max ‖y - y'‖ ‖z - z'‖ ∧ (y 0 = 0 → z 0 = 0 → Φ t (y, z) 0 = 0) := by
  obtain ⟨s, hs, a, ha, h1⟩ := mem_prod_iff.1 (Asymptotics.isLittleO_iff.1
    (hΦ.isLittleO ((𝓡∂ 2).convex_range.prod (𝓡∂ 2).convex_range)) (c := 1 / 4) (by norm_num))
  obtain ⟨b, hb1, hba⟩ := mem_prod_same_iff.1 ha
  obtain ⟨s', hs', b', hb', h2⟩ := mem_prod_iff.1 hb
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hb1 hb')
  refine ⟨min r r₀, lt_min hr hr₀, min_le_right _ _, ?_⟩
  filter_upwards [hs, hs'] with t ht ht' y z y' z' hy hz hy' hz' hyr hzr hyr' hzr'
  have h4 {y z : EuclideanSpace ℝ (Fin 2)} (hy : 0 ≤ y 0) (hz : 0 ≤ z 0)
      (hyr : ‖y - y₀‖ < min r r₀) (hzr : ‖z - y₀‖ < min r r₀) : (y, z) ∈ b ∩ b' := by
    refine h3 ⟨?_, mem_range_halfPlane.2 hy, mem_range_halfPlane.2 hz⟩
    rw [← ball_prod_same]
    exact ⟨mem_ball_iff_norm.2 (hyr.trans_le (min_le_left _ _)),
      mem_ball_iff_norm.2 (hzr.trans_le (min_le_left _ _))⟩
  have h5 := h1 (mk_mem_prod ht (hba (mk_mem_prod (h4 hy hz hyr hzr).1 (h4 hy' hz' hyr' hzr').1)))
  have h6 := h2 (mk_mem_prod ht' (h4 hy hz hyr hzr).2)
  rw [mem_ofPred_eq] at h5 h6
  simp only [sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_sub_mk,
    Prod.norm_mk] at h5
  exact ⟨h5, h6⟩

/-- **Zeros of families.** Near each point there is a zero. -/
theorem eventually_exists_eq_zero {O : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : O ∈ 𝓝[range (𝓡∂ 2)] y₀) :
    ∀ᶠ q in l ×ˢ 𝓝[range (𝓡∂ 2)] y₀, ∃ z ∈ O, z ∈ range (𝓡∂ 2) ∧ Φ q.1 (q.2, z) = 0 := by
  obtain ⟨r₀, hr₀, hrO⟩ := Metric.mem_nhdsWithin_iff.1 hO
  obtain ⟨r, hr, hr1, h1⟩ := exists_ball hΦ hb hr₀
  have h2 : Tendsto (fun q : T × EuclideanSpace ℝ (Fin 2) => Φ q.1 (q.2, q.2))
      (l ×ˢ 𝓝[range (𝓡∂ 2)] y₀) (𝓝 0) := by
    refine hΦ.tendsto.comp (tendsto_fst.prodMk ?_)
    rw [nhdsWithin_prod_eq]
    exact tendsto_snd.prodMk tendsto_snd
  have h3 := h2.eventually (Metric.ball_mem_nhds 0 (show 0 < r / 4 by positivity))
  have h4 : ∀ᶠ y in 𝓝[range (𝓡∂ 2)] y₀, ‖y - y₀‖ < r / 4 ∧ y ∈ range (𝓡∂ 2) :=
    (eventually_nhdsWithin_of_eventually_nhds (by
      filter_upwards [Metric.ball_mem_nhds y₀ (show 0 < r / 4 by positivity)] with y hy
      exact mem_ball_iff_norm.1 hy)).and self_mem_nhdsWithin
  filter_upwards [h1.prod_inl _, h4.prod_inr _, h3] with q h1 ⟨h4, h5⟩ h3
  rw [mem_range_halfPlane] at h5
  have hn {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z - q.2‖ ≤ r / 2) : ‖z - y₀‖ < r := by
    linarith [norm_sub_le_norm_sub_add_norm_sub z q.2 y₀]
  have h6 := mem_ball_zero_iff.1 h3
  obtain ⟨z, hz, hzr, hz0⟩ : ∃ z, 0 ≤ z 0 ∧ ‖z - q.2‖ ≤ r / 2 ∧ Φ q.1 (q.2, z) = 0 := by
    refine exists_eq_zero h5 (fun z hz hzr z' hz' hzr' => ?_) (by linarith) fun z hz hzr => ?_
    · have h7 := (h1 q.2 z q.2 z' h5 hz h5 hz' (by linarith) (hn hzr) (by linarith) (hn hzr')).1
      rw [sub_self, sub_zero, norm_zero, max_eq_right (norm_nonneg _)] at h7
      linarith [norm_nonneg (z - z')]
    · let y : EuclideanSpace ℝ (Fin 2) := q.2 - EuclideanSpace.single 0 (q.2 0)
      have h7 : q.2 - y = EuclideanSpace.single 0 (q.2 0) := sub_sub_cancel _ _
      have h8 : ‖q.2 - y‖ = q.2 0 := by
        rw [h7, PiLp.norm_single, Real.norm_of_nonneg h5]
      have h9 : q.2 0 ≤ r / 2 := by
        have h10 := (PiLp.norm_apply_le (z - q.2) 0).trans hzr
        rwa [PiLp.sub_apply, hz, zero_sub, norm_neg, Real.norm_of_nonneg h5] at h10
      have hy : y 0 = 0 := by simp [y]
      have h10 : ‖y - y₀‖ < r := hn (by rwa [norm_sub_rev, h8])
      have h11 := (h1 q.2 z y z h5 hz.ge hy.ge hz.ge (by linarith) (hn hzr) h10 (hn hzr)).1
      rw [sub_self, zero_sub, norm_zero, max_eq_left (norm_nonneg _), sub_neg_eq_add, h8] at h11
      have h12 := (h1 y z y z hy.ge hz.ge hy.ge hz.ge h10 (hn hzr) h10 (hn hzr)).2 hy hz
      have h13 := (le_abs_self _).trans ((PiLp.norm_apply_le _ 0).trans h11)
      rw [PiLp.add_apply, PiLp.sub_apply, h12, h7] at h13
      simp only [sub_zero, PiLp.single_apply, if_true] at h13
      linarith
  exact ⟨z, hrO ⟨mem_ball_iff_norm.2 ((hn hzr).trans_le hr1), mem_range_halfPlane.2 hz⟩,
    mem_range_halfPlane.2 hz, hz0⟩

/-- Zeros with one coordinate on the edge have the other one there. -/
theorem eventually_apply_eq_zero :
    ∀ᶠ q in l ×ˢ 𝓝[range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)] (y₀, y₀), Φ q.1 q.2 = 0 → q.2.1 0 = 0 →
      q.2.2 0 = 0 := by
  obtain ⟨r, hr, -, h1⟩ := exists_ball hΦ hb one_pos
  have h2 : ∀ᶠ q in 𝓝[range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)] (y₀, y₀), (‖q.1 - y₀‖ < r / 4 ∧
      ‖q.2 - y₀‖ < r / 4) ∧ 0 ≤ q.1 0 ∧ 0 ≤ q.2 0 := by
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).and
      (eventually_mem_nhdsWithin.mono fun q hq =>
        ⟨mem_range_halfPlane.1 hq.1, mem_range_halfPlane.1 hq.2⟩)
    filter_upwards [prod_mem_nhds (ball_mem_nhds y₀ (show 0 < r / 4 by positivity))
      (ball_mem_nhds y₀ (show 0 < r / 4 by positivity))] with q hq
    exact ⟨mem_ball_iff_norm.1 hq.1, mem_ball_iff_norm.1 hq.2⟩
  filter_upwards [h1.prod_inl _, h2.prod_inr _] with q h1 ⟨⟨hy, hz⟩, hy0, hz0⟩ hq h3
  let z : EuclideanSpace ℝ (Fin 2) := q.2.2 - EuclideanSpace.single 0 (q.2.2 0)
  have h4 : q.2.2 - z = EuclideanSpace.single 0 (q.2.2 0) := sub_sub_cancel _ _
  have h5 : ‖q.2.2 - z‖ = q.2.2 0 := by rw [h4, PiLp.norm_single, Real.norm_of_nonneg hz0]
  have h6 : z 0 = 0 := by simp [z]
  have h7 : q.2.2 0 ≤ r / 2 := by
    have h8 := PiLp.norm_apply_le (q.2.2 - q.2.1) 0
    rw [PiLp.sub_apply, h3, sub_zero, Real.norm_of_nonneg hz0] at h8
    have h9 := norm_sub_le_norm_sub_add_norm_sub q.2.2 y₀ q.2.1
    rw [norm_sub_rev y₀] at h9
    linarith
  have h8 : ‖z - y₀‖ < r := by
    have h9 := norm_sub_le_norm_sub_add_norm_sub z q.2.2 y₀
    rw [norm_sub_rev z q.2.2, h5] at h9
    linarith
  have h9 := (h1 q.2.1 q.2.2 q.2.1 z hy0 hz0 hy0 h6.ge (by linarith) (by linarith) (by linarith)
    h8).1
  have h10 := (h1 q.2.1 z q.2.1 z hy0 h6.ge hy0 h6.ge (by linarith) h8 (by linarith) h8).2 h3 h6
  rw [show Φ q.1 (q.2.1, q.2.2) = 0 from hq, sub_self, norm_zero, max_eq_right (norm_nonneg _), h5,
    sub_zero] at h9
  have h11 := (neg_le_abs _).trans ((PiLp.norm_apply_le _ 0).trans h9)
  rw [PiLp.sub_apply, PiLp.sub_apply, h10, h4] at h11
  simp only [PiLp.zero_apply, sub_zero, PiLp.single_apply, if_true] at h11
  linarith

omit hb in
/-- **Zeros are smooth**: functions whose values are zeros converge to the identity. -/
theorem tendstoDeriv_of_eq_zero {θ : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ range (𝓡∂ 2))
    (hθ : Tendsto (fun q : T × EuclideanSpace ℝ (Fin 2) => θ q.1 q.2) (l ×ˢ 𝓝[range (𝓡∂ 2)] y₀)
      (𝓝 y₀)) (hθH : ∀ᶠ q in l ×ˢ 𝓝[range (𝓡∂ 2)] y₀, θ q.1 q.2 ∈ range (𝓡∂ 2))
    (h0 : ∀ᶠ q in l ×ˢ 𝓝[range (𝓡∂ 2)] y₀, Φ q.1 (q.2, θ q.1 q.2) = 0) :
    TendstoDeriv l (range (𝓡∂ 2)) y₀ θ y₀ (ContinuousLinearMap.id ℝ _) := by
  have hU := (𝓡∂ 2).uniqueDiffOn
  let P := EuclideanSpace ℝ (Fin 2)
  let A : (P × P) ≃L[ℝ] P × P := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ P P).prod (.snd ℝ P P - .fst ℝ P P))
    ((ContinuousLinearMap.fst ℝ P P).prod (.snd ℝ P P + .fst ℝ P P)) (fun q => by simp)
    fun q => by simp
  have h1 := (((tendstoDeriv_clm (l := l) (.fst ℝ P P) (hU.prod hU)
    (mk_mem_prod hy₀ hy₀)).prodMk hΦ (hU.prod hU)).of_comp_left (A := A)
      (h := fun t y => (y, θ t y)) ((𝓡∂ 2).convex_range.prod (𝓡∂ 2).convex_range) (hU.prod hU) hU
        (tendstoDeriv_clm (.inl ℝ P P) hU hy₀) ((tendsto_nhdsWithin_iff.1 tendsto_snd).1.prodMk_nhds
          hθ) ?_ ?_).comp_contDiffAt (g := Prod.snd) hU (.of_forall fun _ => contDiffAt_snd)
  · refine (show _ = ContinuousLinearMap.id ℝ P from ?_) ▸ h1
    ext v
    simp [fderiv_snd, A]
  · filter_upwards [hθH, tendsto_snd.eventually self_mem_nhdsWithin] with q h1 h2
    exact ⟨h2, h1⟩
  · filter_upwards [h0] with q h1
    exact Prod.ext rfl h1

end Family

end BareCurves
