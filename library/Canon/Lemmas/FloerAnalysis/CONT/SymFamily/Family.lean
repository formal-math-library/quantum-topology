/-
Families of complex structures on a surface given by charts with a parameter.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.Coordinates
import Mathlib.Topology.Separation.Hausdorff

/-!
# Families of complex structures by charts

A smooth family of complex structures on a surface is given here by charts with a parameter that
cover the surface, with holomorphic changes of charts for each parameter.  A further chart is
adapted to the family when its changes with the members are holomorphic.  Around every finite set
of points there is an adapted chart, as the members can be shifted to have disjoint images.

## Main results

* `FloerAnalysis.SymFamily.IsComplexFamily.IsAdapted.isHolomorphicTransition`: two adapted charts
  change holomorphically.
* `FloerAnalysis.SymFamily.IsComplexFamily.exists_adapted`: every finite set lies in the domain
  of an adapted chart.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.SymFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {κ : Type*}

/-- Charts with a parameter that cover the surface and change holomorphically for each
parameter. -/
structure IsComplexFamily (T : Set ℝ) (U : κ → Set S) (φ : κ → ℝ → S → ℂ) : Prop where
  chart : ∀ i, IsFamilyChart T (U i) (φ i)
  cover : ∀ p, ∃ i, p ∈ U i
  holomorphic : ∀ i j, (chart i).IsHolomorphicTransition T (U j) (φ j)

namespace IsComplexFamily

variable {T : Set ℝ} {U : κ → Set S} {φ : κ → ℝ → S → ℂ}

/-- A chart with a parameter that changes holomorphically with every member of the family. -/
structure IsAdapted (hA : IsComplexFamily T U φ) (I : Set ℝ) (V : Set S) (ψ : ℝ → S → ℂ) :
    Prop where
  chart : IsFamilyChart I V ψ
  times_subset : I ⊆ T
  to_member : ∀ i, chart.IsHolomorphicTransition T (U i) (φ i)
  of_member : ∀ i, (hA.chart i).IsHolomorphicTransition I V ψ

/-- Near a point of the domain of a change of charts the inverse chart stays in a given open
set. -/
theorem eventually_inv_mem {I : Set ℝ} {V : Set S} {ψ : ℝ → S → ℂ} (h : IsFamilyChart I V ψ)
    {t : ℝ} {z : ℂ} (hz : (t, z) ∈ h.toFibred.target) {W : Set S} (hW : IsOpen W)
    (hzW : h.inv t z ∈ W) :
    ∀ᶠ w in 𝓝 z, (t, w) ∈ h.toFibred.target ∧ h.inv t w ∈ W := by
  have hc : ContinuousAt (fun w : ℂ => (t, w)) z :=
    (continuous_const.prodMk continuous_id).continuousAt
  have h1 : ∀ᶠ w in 𝓝 z, (t, w) ∈ h.toFibred.target :=
    hc.preimage_mem_nhds (h.toFibred.open_target.mem_nhds hz)
  have h2 : ContinuousAt (fun w : ℂ => h.inv t w) z :=
    ContinuousAt.comp (g := fun y : ℝ × ℂ => h.inv y.1 y.2) (f := fun w : ℂ => (t, w))
      (h.contMDiffOn_inv.continuousOn.continuousAt (h.toFibred.open_target.mem_nhds hz)) hc
  exact h1.and (h2.eventually_mem (hW.mem_nhds hzW))

/-- Two adapted charts change holomorphically. -/
theorem IsAdapted.isHolomorphicTransition {hA : IsComplexFamily T U φ} {I I' : Set ℝ}
    {V V' : Set S} {ψ ψ' : ℝ → S → ℂ} (a : hA.IsAdapted I V ψ) (b : hA.IsAdapted I' V' ψ') :
    a.chart.IsHolomorphicTransition I' V' ψ' := by
  intro t z hz
  obtain ⟨hzt, hzs⟩ : (t, z) ∈ a.chart.transitionDomain I' V' := hz
  rw [mem_preimage, a.chart.symm_toFibred hzt] at hzs
  obtain ⟨i, hi⟩ := hA.cover (a.chart.inv t z)
  have hI : t ∈ I := a.chart.mem_times hzt
  have hT : t ∈ T := a.times_subset hI
  have h1 : (t, z) ∈ a.chart.transitionDomain T (U i) := by
    refine ⟨hzt, ?_⟩
    rw [mem_preimage, a.chart.symm_toFibred hzt]
    exact ⟨hT, hi⟩
  have hd1 : DifferentiableAt ℂ (fun w => φ i t (a.chart.inv t w)) z :=
    (a.to_member i t).differentiableAt (IsOpen.mem_nhds
      ((a.chart.isOpen_transitionDomain (hA.chart i)).preimage (Continuous.prodMk_right t)) h1)
  have h2 : (t, φ i t (a.chart.inv t z)) ∈ (hA.chart i).transitionDomain I' V' := by
    refine ⟨(hA.chart i).mem_toFibred_target hT hi, ?_⟩
    rw [mem_preimage, (hA.chart i).symm_toFibred ((hA.chart i).mem_toFibred_target hT hi)]
    exact ⟨hzs.1, by rw [(hA.chart i).inv_apply hT hi]; exact hzs.2⟩
  have hd2 : DifferentiableAt ℂ (fun w => ψ' t ((hA.chart i).inv t w))
      (φ i t (a.chart.inv t z)) :=
    (b.of_member i t).differentiableAt (IsOpen.mem_nhds
      (((hA.chart i).isOpen_transitionDomain b.chart).preimage (Continuous.prodMk_right t)) h2)
  refine ((hd2.comp z hd1).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [eventually_inv_mem a.chart hzt (hA.chart i).isOpen_domain hi] with w hw
  rw [comp_apply, (hA.chart i).inv_apply hT hw.2]

/-- Every finite set of points lies in the domain of an adapted chart. -/
theorem exists_adapted (hA : IsComplexFamily T U φ) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (F : Finset S) :
    ∃ (I : Set ℝ) (V : Set S) (ψ : ℝ → S → ℂ),
      t₀ ∈ I ∧ (↑F ⊆ V) ∧ hA.IsAdapted I V ψ := by
  classical
  choose i hi using fun p : S => hA.cover p
  obtain ⟨O, hO, hOd⟩ := F.finite_toSet.t2_separation
  have hbox : ∀ p : S, ∃ J W, IsOpen J ∧ t₀ ∈ J ∧ J ⊆ T ∧ IsOpen W ∧ p ∈ W ∧ W ⊆ U (i p) ∧
      W ⊆ O p ∧ ∀ t ∈ J, ∀ x ∈ W, dist (φ (i p) t x) (φ (i p) t₀ p) < 1 := by
    intro p
    have hc : ContinuousAt (uncurry (φ (i p))) (t₀, p) :=
      (hA.chart (i p)).contMDiffOn.continuousOn.continuousAt
        (((hA.chart (i p)).isOpen_times.prod (hA.chart (i p)).isOpen_domain).mem_nhds
          ⟨ht₀, hi p⟩)
    obtain ⟨J, W, hJ, htJ, hW, hpW, hJW⟩ :=
      mem_nhds_prod_iff'.1 (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos))
    refine ⟨J ∩ T, W ∩ U (i p) ∩ O p, hJ.inter (hA.chart (i p)).isOpen_times, ⟨htJ, ht₀⟩,
      inter_subset_right, (hW.inter (hA.chart (i p)).isOpen_domain).inter (hO p).2,
      ⟨⟨hpW, hi p⟩, (hO p).1⟩, fun x hx => hx.1.2, fun x hx => hx.2, fun t ht x hx => ?_⟩
    exact hJW (mk_mem_prod ht.1 hx.1.1)
  choose J W hJ htJ hJT hW hpW hWU hWO hdist using hbox
  -- the parameters, the domain and the shifted chart
  set I : Set ℝ := T ∩ ⋂ p ∈ F, J p with hIdef
  have hIopen : IsOpen I :=
    (hA.chart (i (Classical.arbitrary S))).isOpen_times.inter
      (isOpen_biInter_finset fun p _ => hJ p)
  set V : Set S := ⋃ p ∈ F, W p with hVdef
  let c : S → ℂ := fun p =>
    (if h : p ∈ F then (3 * ((F.equivFin ⟨p, h⟩ : ℕ) : ℂ)) else 0) - φ (i p) t₀ p
  let sel : S → S := fun x =>
    if h : ∃ p ∈ F, x ∈ W p then Classical.choose h else x
  let ψ : ℝ → S → ℂ := fun t x => φ (i (sel x)) t x + c (sel x)
  have hsel : ∀ p ∈ F, ∀ x ∈ W p, sel x = p := by
    intro p hp x hx
    have hex : ∃ q ∈ F, x ∈ W q := ⟨p, hp, hx⟩
    simp only [sel, dif_pos hex]
    obtain ⟨hq, hxq⟩ := Classical.choose_spec hex
    by_contra hne
    exact (Set.disjoint_left.1 (hOd hq hp hne) (hWO _ hxq)) (hWO _ hx)
  have hψ : ∀ p ∈ F, ∀ t, ∀ x ∈ W p, ψ t x = φ (i p) t x + c p := fun p hp t x hx => by
    simp only [ψ, hsel p hp x hx]
  have hψball : ∀ p (hp : p ∈ F), ∀ t ∈ I, ∀ x ∈ W p,
      dist (ψ t x) (3 * ((F.equivFin ⟨p, hp⟩ : ℕ) : ℂ)) < 1 := by
    intro p hp t ht x hx
    have h1 := hdist p t (mem_iInter₂.1 ht.2 p hp) x hx
    rw [hψ p hp t x hx, dist_eq_norm] at *
    simp only [c, dif_pos hp]
    rw [show φ (i p) t x + (3 * ((F.equivFin ⟨p, hp⟩ : ℕ) : ℂ) - φ (i p) t₀ p) -
      3 * ((F.equivFin ⟨p, hp⟩ : ℕ) : ℂ) = φ (i p) t x - φ (i p) t₀ p by ring]
    exact h1
  have hchart : IsFamilyChart I V ψ := by
    refine ⟨hIopen, isOpen_biUnion fun p _ => hW p, ?_, ?_, ?_⟩
    · intro t ht x hx y hy hxy
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
      obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
      have h1 := hψball p hp t ht x hxp
      have h2 := hψball q hq t ht y hyq
      rw [hxy] at h1
      have h3 : dist (3 * ((F.equivFin ⟨p, hp⟩ : ℕ) : ℂ)) (3 * ((F.equivFin ⟨q, hq⟩ : ℕ) : ℂ))
          < 2 := (dist_triangle_left _ _ (ψ t y)).trans_lt (by linarith)
      rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_ofNat] at h3
      have hpq : (F.equivFin ⟨p, hp⟩ : ℕ) = (F.equivFin ⟨q, hq⟩ : ℕ) := by
        by_contra hne
        have h4 : (1 : ℝ) ≤
            ‖((F.equivFin ⟨p, hp⟩ : ℕ) : ℂ) - ((F.equivFin ⟨q, hq⟩ : ℕ) : ℂ)‖ := by
          rw [show ((F.equivFin ⟨p, hp⟩ : ℕ) : ℂ) - ((F.equivFin ⟨q, hq⟩ : ℕ) : ℂ) =
            ((((F.equivFin ⟨p, hp⟩ : ℕ) : ℤ) - (F.equivFin ⟨q, hq⟩ : ℕ) : ℤ) : ℂ) by push_cast; rfl,
            Complex.norm_intCast, ← Int.cast_abs]
          have hz : (1 : ℤ) ≤
              |((F.equivFin ⟨p, hp⟩ : ℕ) : ℤ) - ((F.equivFin ⟨q, hq⟩ : ℕ) : ℤ)| :=
            Int.one_le_abs (sub_ne_zero.2 fun h => hne (Int.ofNat_inj.1 h))
          exact (Int.cast_one.symm.le).trans ((Int.cast_le (R := ℝ)).2 hz)
        linarith
      have hpq' : p = q := congrArg Subtype.val (F.equivFin.injective (Fin.ext hpq))
      subst hpq'
      rw [hψ p hp t x hxp, hψ p hp t y hyq] at hxy
      exact (hA.chart (i p)).injOn t (ht.1) (hWU p hxp) (hWU p hyq) (add_right_cancel hxy)
    · rintro ⟨t, x⟩ ⟨ht, hx⟩
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
      have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × S => uncurry (φ (i p)) q + c p) (I ×ˢ V) (t, x) :=
        (((hA.chart (i p)).contMDiffOn.contMDiffAt
          (((hA.chart (i p)).isOpen_times.prod (hA.chart (i p)).isOpen_domain).mem_nhds
            ⟨ht.1, hWU p hxp⟩)).add contMDiffAt_const).contMDiffWithinAt
      refine h1.congr_of_eventuallyEq ?_ (hψ p hp t x hxp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((continuous_snd.tendsto (t, x)) ((hW p).mem_nhds hxp))] with q hq
      exact hψ p hp q.1 q.2 hq
    · intro t ht x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
      have h1 : ψ t =ᶠ[𝓝 x] fun y => φ (i p) t y + c p := by
        filter_upwards [(hW p).mem_nhds hxp] with y hy using hψ p hp t y hy
      have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ (i p) t) x :=
        (((hA.chart (i p)).contMDiffOn.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
          fun y hy => ⟨ht.1, hy⟩).contMDiffAt
            ((hA.chart (i p)).isOpen_domain.mem_nhds (hWU p hxp))).mdifferentiableAt (by simp)
      have hinj := (hA.chart (i p)).injective_mfderiv t ht.1 x (hWU p hxp)
      set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ (i p) t) x with hDdef
      have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => φ (i p) t y + c p) x
          (D + (0 : ℂ →L[ℝ] ℂ)) := h2.hasMFDerivAt.add (hasMFDerivAt_const (c p) x)
      rw [add_zero] at h3
      rw [h1.mfderiv_eq, h3.mfderiv]
      exact hinj
  refine ⟨I, V, ψ, ⟨ht₀, mem_iInter₂.2 fun p _ => htJ p⟩,
    fun p hp => mem_biUnion hp (hpW p), hchart, inter_subset_left, ?_, ?_⟩
  · intro j t z hz
    obtain ⟨hzt, hzs⟩ : (t, z) ∈ hchart.transitionDomain T (U j) := hz
    rw [mem_preimage, hchart.symm_toFibred hzt] at hzs
    have ht := hchart.mem_times hzt
    have hx : hchart.inv t z ∈ V := hchart.inv_mem hzt
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    have hval : φ (i p) t (hchart.inv t z) = z - c p := by
      rw [eq_sub_iff_add_eq, ← hψ p hp t _ hxp]
      exact hchart.apply_inv (y := (t, z)) hzt
    have hzT := (hA.chart (i p)).mem_toFibred_target (ht.1) (hWU p hxp)
    have hmem : (t, z - c p) ∈ (hA.chart (i p)).transitionDomain T (U j) := by
      rw [← hval]
      refine ⟨hzT, ?_⟩
      rw [mem_preimage, (hA.chart (i p)).symm_toFibred hzT]
      exact ⟨hzs.1, by rw [(hA.chart (i p)).inv_apply ht.1 (hWU p hxp)]; exact hzs.2⟩
    have hd : DifferentiableAt ℂ (fun w => φ j t ((hA.chart (i p)).inv t w)) (z - c p) :=
      (hA.holomorphic (i p) j t).differentiableAt (IsOpen.mem_nhds
        (((hA.chart (i p)).isOpen_transitionDomain (hA.chart j)).preimage
          (Continuous.prodMk_right t)) hmem)
    refine ((hd.comp z (differentiableAt_id.sub_const (c p))).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [eventually_inv_mem hchart hzt (hW p) hxp] with w hw
    have hval' : φ (i p) t (hchart.inv t w) = w - c p := by
      rw [eq_sub_iff_add_eq, ← hψ p hp t _ hw.2]
      exact hchart.apply_inv (y := (t, w)) hw.1
    simp only [comp_apply, id]
    rw [← hval', (hA.chart (i p)).inv_apply ht.1 (hWU p hw.2)]
  · intro j t z hz
    obtain ⟨hzt, hzs⟩ : (t, z) ∈ (hA.chart j).transitionDomain I V := hz
    rw [mem_preimage, (hA.chart j).symm_toFibred hzt] at hzs
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hzs.2
    have hmem : (t, z) ∈ (hA.chart j).transitionDomain T (U (i p)) := by
      refine ⟨hzt, ?_⟩
      rw [mem_preimage, (hA.chart j).symm_toFibred hzt]
      exact ⟨hzs.1.1, hWU p hxp⟩
    have hd : DifferentiableAt ℂ (fun w => φ (i p) t ((hA.chart j).inv t w)) z :=
      (hA.holomorphic j (i p) t).differentiableAt (IsOpen.mem_nhds
        (((hA.chart j).isOpen_transitionDomain (hA.chart (i p))).preimage
          (Continuous.prodMk_right t)) hmem)
    refine ((hd.add_const (c p)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_inv_mem (hA.chart j) hzt (hW p) hxp] with w hw
    exact hψ p hp t _ hw.2

end IsComplexFamily

end FloerAnalysis.SymFamily
