/-
The lift of a curve through changed coordinates at a crossing.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.CommonCrossing

/-!
# The curve in straightened coordinates

When a crossing of a crease is straightened, the curve in the new coordinates is once
differentiable, rises throughout with the framing on the side of the middle sheet, is the old one
away from a given neighbourhood and is the axis, framed by the first direction up to the
velocity, near the crossing.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.IsLift`: the curve and framing in new coordinates.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_crossing_lift`
-/

open Set Filter Function Metric RibbonGraphB
open scoped Topology ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- The curve `w` with framing `x` is `(S, Fr)` in the coordinates `Φ` on the parameters of
`(-a, a)` and passes the plane at `0` along the axis. -/
structure IsLift (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (R : ℝ) (S Fr w x : ℝ → ℝ × ℝ × ℝ) (a : ℝ) :
    Prop where
  mem : ∀ t ∈ Ioo (-a) a, w t ∈ ball (0 : ℝ × ℝ × ℝ) R
  apply_eq : ∀ t ∈ Ioo (-a) a, Φ (w t) = S t
  contDiffAt : ∀ t ∈ Ioo (-a) a, ContDiffAt ℝ 1 w t
  ascends : ∀ t ∈ Ioo (-a) a, 0 < (deriv w t).2.2
  side : ∀ up, ∀ t ∈ sideInterval up a, t ∈ Ioo (-a) a → t ≠ 0 → 0 < (sideEquiv up (w t)).2.2
  velocity : ∀ t ∈ Ioo (-a) a, t ≠ 0 → fderiv ℝ Φ (w t) (deriv w t) = deriv S t
  framing : ∀ t ∈ Ioo (-a) a, t ≠ 0 → fderiv ℝ Φ (w t) (x t) = Fr t
  continuousAt : ∀ t ∈ Ioo (-a) a, t ≠ 0 → ContinuousAt x t
  framed : ∀ t ∈ Ioo (-a) a, t ≠ 0 → 0 < det3 (deriv w t) sheetDir (x t)
  axis : ∀ᶠ t in 𝓝 (0 : ℝ), w t = (0, 0, t) ∧ (t ≠ 0 → ∃ q, x t = (1, 0, q))

/-- A once differentiable curve: a lift of one through a map with bijective differentials. -/
theorem contDiffAt_of_lift {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {w S : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hΦ : ContDiffAt ℝ 1 Φ (w t)) (hb : Bijective (fderiv ℝ Φ (w t))) (hw : ContinuousAt w t)
    (hS : ContDiffAt ℝ 1 S t) (h : ∀ᶠ s in 𝓝 t, Φ (w s) = S s) : ContDiffAt ℝ 1 w t := by
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ (w t) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
      hb).toContinuousLinearEquiv
  have hd : HasFDerivAt Φ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (w t) :=
    (hΦ.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hΦ.hasStrictFDerivAt' hd one_ne_zero
  have hi := hΦ.to_localInverse hd one_ne_zero
  rw [h.self_of_nhds] at hi
  refine (hi.comp t hS).congr_of_eventuallyEq ?_
  filter_upwards [hw.eventually hs.eventually_left_inverse, h] with s hs' he
  rw [Function.comp_apply, ← he]
  exact hs'.symm

/-- **A crossing straightened, with the lift of its curve.** -/
theorem exists_crossing_lift {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R : ℝ} {S Fr z : ℝ → ℝ × ℝ × ℝ}
    {a : ℝ} (h : IsFramedCrossing σ R S Fr z a) {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 (σ 0))
    {η : ℝ} (hη : ∀ t ∈ Icc (-a) a, η ≤ |t| → S t ∉ U) :
    ∃ (e : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ) (w x : ℝ → ℝ × ℝ × ℝ),
      (∀ p ∉ U, e p = p) ∧
      (∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, p.2.2 ≠ 0 →
        ContDiffAt ℝ 1 (e ∘ σ) p ∧ Bijective (fderiv ℝ (e ∘ σ) p)) ∧
      (∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ (e ∘ σ) p ∧ Bijective (fderiv ℝ (e ∘ σ) p)) ∧
      IsLift (e ∘ σ) R S Fr w x a ∧ ∀ t ∈ Icc (-a) a, η ≤ |t| → w t = z t := by
  have ha := h.length_pos
  obtain ⟨e, w, hfix, hoff, hsmooth, hw, hw', hw0⟩ :=
    exists_crossing_change h hU h.radius_pos
  set Φ := ⇑e ∘ σ
  have hwd : ∀ t ∈ Ioo (-a) a, DifferentiableAt ℝ w t ∧ 0 < (deriv w t).2.2 := fun t ht => by
    rcases eq_or_ne t 0 with rfl | h0
    · have hd : HasDerivAt (fun t : ℝ => ((0, 0, t) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
        (hasDerivAt_const 0 (0 : ℝ)).prodMk
          ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0))
      have hev : w =ᶠ[𝓝 0] fun t => ((0, 0, t) : ℝ × ℝ × ℝ) := hw0.mono fun t ht => ht.1
      refine ⟨(hd.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
      rw [(hd.congr_of_eventuallyEq hev).deriv]
      norm_num
    · exact ⟨(hw' t ht h0).1, (hw' t ht h0).2.1⟩
  have hI : ∀ up, ∀ t ∈ sideInterval up a, t ∈ Icc (-a) a := fun up t ht =>
    mem_sideInterval_iff.2 ⟨ha.le, up, ht⟩
  have hside : ∀ up, ∀ t ∈ sideInterval up a, t ∈ Ioo (-a) a → t ≠ 0 →
      0 < (sideEquiv up (w t)).2.2 := fun up t ht ht' h0 => by
    obtain ⟨-, -, hiff, -⟩ := hw t (hI up t ht)
    have hz := (h.coord_mem up t ht).2
    have hz0 := h.coord_plane t ht' h0
    cases up
    · have hle : (w t).2.2 ≤ 0 := not_lt.1 fun h' => not_lt.2 hz (hiff.2 h')
      rw [sideEquiv_depth]
      simp only [outward, Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_pos]
      refine lt_of_le_of_ne hle fun h' => ?_
      obtain ⟨hd, hpos⟩ := hwd t ht'
      have hg : HasDerivAt (fun u => (w u).2.2) (deriv w t).2.2 t := hd.hasDerivAt.snd.snd
      have hev : ∀ᶠ u in 𝓝[>] t, 0 < slope (fun u => (w u).2.2) t u :=
        (hg.tendsto_slope.mono_left (nhdsWithin_mono _ fun u hu => ne_of_gt hu)).eventually
          (Ioi_mem_nhds hpos)
      obtain ⟨u, hu, hu'⟩ :=
        (hev.and (Ioo_mem_nhdsGT (show t < 0 from lt_of_le_of_ne ht.2 h0))).exists
      have hu1 : (w u).2.2 ≤ 0 := not_lt.1 fun h'' => not_lt.2
        (h.coord_mem false u ⟨by linarith [ht.1, hu'.1], hu'.2.le⟩).2
        ((hw u ⟨by linarith [ht.1, hu'.1], by linarith [hu'.2]⟩).2.2.1.2 h'')
      rw [slope_def_field, h', sub_zero] at hu
      exact absurd hu (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hu1 (by linarith [hu'.1])))
    · have : 0 < (z t).2.2 := lt_of_le_of_ne hz (Ne.symm hz0)
      simpa [sideEquiv] using hiff.1 this
  have hne : ∀ t ∈ Ioo (-a) a, t ≠ 0 → (w t).2.2 ≠ 0 := fun t ht h0 e' => by
    obtain ⟨-, up, hup⟩ := mem_sideInterval_iff.1 (Ioo_subset_Icc_self ht)
    simpa [sideEquiv_depth, e'] using hside up t hup ht h0
  have hreg : ∀ t ∈ Ioo (-a) a, t ≠ 0 →
      ContDiffAt ℝ 1 Φ (w t) ∧ Bijective (fderiv ℝ Φ (w t)) := fun t ht h0 =>
    hoff _ (hw t (Ioo_subset_Icc_self ht)).1 (hne t ht h0)
  have heq : ∀ t ∈ Ioo (-a) a, ∀ᶠ u in 𝓝 t, Φ (w u) = S u := fun t ht =>
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu => (hw u (Ioo_subset_Icc_self hu)).2.1
  have hC : ∀ t ∈ Ioo (-a) a, ContDiffAt ℝ 1 w t := fun t ht => by
    rcases eq_or_ne t 0 with rfl | h0
    · exact (by fun_prop : ContDiffAt ℝ 1 (fun t : ℝ => ((0, 0, t) : ℝ × ℝ × ℝ)) 0
        ).congr_of_eventuallyEq (hw0.mono fun t ht => ht.1)
    · exact contDiffAt_of_lift (hreg t ht h0).1 (hreg t ht h0).2 (hwd t ht).1.continuousAt
        ((h.contDiff_curve.of_le (by simp)).contDiffAt) (heq t ht)
  have hvel : ∀ t ∈ Ioo (-a) a, t ≠ 0 → fderiv ℝ Φ (w t) (deriv w t) = deriv S t :=
    fun t ht h0 => ((((hreg t ht h0).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (hwd t ht).1.hasDerivAt).deriv).symm.trans (Filter.EventuallyEq.deriv_eq (heq t ht))
  let x : ℝ → ℝ × ℝ × ℝ := fun t => (fderiv ℝ Φ (w t)).inverse (Fr t)
  have hinv : ∀ t ∈ Ioo (-a) a, t ≠ 0 → (fderiv ℝ Φ (w t)).IsInvertible := fun t ht h0 =>
    ⟨(LinearEquiv.ofBijective (fderiv ℝ Φ (w t) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
      (hreg t ht h0).2).toContinuousLinearEquiv, rfl⟩
  have hfr : ∀ t ∈ Ioo (-a) a, t ≠ 0 → fderiv ℝ Φ (w t) (x t) = Fr t := fun t ht h0 => by
    obtain ⟨L, hL⟩ := hinv t ht h0
    show fderiv ℝ Φ (w t) ((fderiv ℝ Φ (w t)).inverse (Fr t)) = _
    rw [← hL, ContinuousLinearMap.inverse_equiv]
    exact L.apply_symm_apply _
  refine ⟨e, w, x, hfix, hoff, hsmooth, ⟨fun t ht => (hw t (Ioo_subset_Icc_self ht)).1,
    fun t ht => (hw t (Ioo_subset_Icc_self ht)).2.1, hC, fun t ht => (hwd t ht).2, hside, hvel,
    hfr, fun t ht h0 => ?_, fun t ht h0 => (hw' t ht h0).2.2 _ (hfr t ht h0), ?_⟩,
    fun t ht hηt => ?_⟩
  · have hc : ContinuousAt (fun u => fderiv ℝ Φ (w u)) t :=
      (((hreg t ht h0).1.fderiv_right (m := 0) (by simp)).continuousAt).comp (f := w)
        (hC t ht).continuousAt
    exact (((hinv t ht h0).contDiffAt_map_inverse (n := 0)).continuousAt.comp
      (f := fun u => fderiv ℝ Φ (w u)) hc).clm_apply h.contDiff_framing.continuous.continuousAt
  · filter_upwards [hw0.eventually_nhds,
      Ioo_mem_nhds (show -a < 0 by linarith) ha] with t hnear ht
    obtain ⟨he, q, hq⟩ := hnear.self_of_nhds
    refine ⟨he, fun h0 => ⟨-q, (hreg t ht h0).2.1 ?_⟩⟩
    have hd : deriv w t = (0, 0, 1) := by
      refine (((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
        (hasDerivAt_id t))).congr_of_eventuallyEq (hnear.mono fun y hy => hy.1)).deriv
    rw [hfr t ht h0, show ((1, 0, -q) : ℝ × ℝ × ℝ) = (1, 0, 0) - q • (0, 0, 1) by simp, map_sub,
      map_smul, ← hd, hvel t ht h0, he, hq]
    module
  · obtain ⟨hwb, hwe, -⟩ := hw t ht
    obtain ⟨-, up, hup⟩ := mem_sideInterval_iff.1 ht
    refine h.injOn hwb (h.coord_mem up t hup).1 (e.injective ?_)
    rw [h.coord_apply t ht, hfix _ (hη t ht hηt)]
    exact hwe

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
