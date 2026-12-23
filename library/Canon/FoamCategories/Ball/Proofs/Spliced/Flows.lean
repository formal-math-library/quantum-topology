/-
Two flows along the surface of a window without critical points that agree near its rim.
-/
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.TangentFields
import Canon.FoamCategories.Ball.Proofs.Spliced.RimFlow

/-!
# The flows of a regular window

Over the disc of a window without critical points there are two flows at unit speed in time: one
along the surface near the rim over a flow of the plane, and one tangent to the surface over the
whole disc, equal to the first near the rim.

## Main definitions

* `Canon.LinkCobordism.SpliceFlows`: the two flows.

## Main results

* `Canon.LinkCobordism.IsWindow.exists_spliceFlows`: they exist.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link}

/-- A flow along the surface near the rim and a flow along it over all the disc from `a` to `b`,
equal where the first ends near the rim at the time `b`. -/
structure SpliceFlows (G : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r a b : ℝ)
    extends G.RimFlow c r a b where
  /-- Where the second flow is tangent to the surface. -/
  domain : Set SpaceTime
  /-- The flow along the surface. -/
  surface : G.SurfaceFlow domain
  /-- How far from the rim the flows agree. -/
  width : ℝ
  width_pos : 0 < width
  width_lt : width < r ^ 2
  flow_eq : ∀ t p, |toRimFlow.gap p| ≤ width → surface.flow t p = space t p
  flow_mem : ∀ t p, shadowPoint p ∈ roundDisc c r →
    shadowPoint (surface.flow t p) ∈ roundDisc c r
  flow_mem_open : ∀ t p, shadowPoint p ∈ openRoundDisc c r →
    shadowPoint (surface.flow t p) ∈ openRoundDisc c r
  cylinder : ∀ q ∈ G.carrier, q.2 ∈ Icc a b → shadowPoint q ∈ roundDisc c r → q ∈ domain

private theorem exists_reciprocal :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ t, 1 / 2 < t → ψ t = t⁻¹ := by
  refine ⟨fun t => Real.smoothTransition (4 * t - 1) * t⁻¹, contDiff_iff_contDiffAt.2 fun t => ?_,
    fun t ht => by
      beta_reduce
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]⟩
  rcases lt_or_ge t (1 / 4) with ht | ht
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs => by
        beta_reduce
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  · exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.mul
      (contDiffAt_inv ℝ (by linarith))

/-- **A window without critical points has flows that agree near its rim.** -/
theorem IsWindow.exists_spliceFlows {G : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    (hwin : G.IsWindow c r a b) (hreg : ∀ p ∈ G.columnPiece c r a b, ¬ G.IsCriticalPoint p) :
    Nonempty (G.SpliceFlows c r a b) := by
  have hr := hwin.radius_pos
  obtain ⟨F₀⟩ := hwin.exists_rimFlow
  set gap : SpaceTime → ℝ := F₀.gap with hgap
  have hgaps : ContDiff ℝ ∞ gap := F₀.contDiff_gap
  set W := F₀.near
  set u := F₀.velocity
  set Ψ := F₀.space
  have hu : ContDiff ℝ ∞ u := F₀.contDiff_velocity
  have hW : IsOpen W := F₀.isOpen_near
  obtain ⟨Ku, hKu⟩ := F₀.lipschitz_velocity
  obtain ⟨Bu, hBu⟩ := F₀.bounded_velocity
  set Q : Set SpaceTime :=
    {p ∈ G.carrier | shadowPoint p ∈ roundDisc c r ∧ p.2 ∈ Icc a b ∧ p ∉ W} with hQ
  have hDcl : IsClosed {p : SpaceTime | shadowPoint p ∈ roundDisc c r} :=
    (isClosed_le (f := fun x : ℝ × ℝ => (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2) (by fun_prop)
      continuous_const).preimage (show Continuous fun p : SpaceTime => shadowPoint p from
        continuous_fst.comp shadowTime.continuous)
  have hQc : IsCompact Q := G.isCompact.of_isClosed_subset
    (G.isCompact.isClosed.inter (hDcl.inter
      ((isClosed_Icc.preimage continuous_snd).inter hW.isClosed_compl))) fun p hp => hp.1
  obtain ⟨ε, hε, hεr, hεQ⟩ : ∃ ε, 0 < ε ∧ ε < r ^ 2 ∧ ∀ p ∈ Q, 3 * ε < |gap p| := by
    rcases eq_empty_or_nonempty Q with he | hne
    · exact ⟨r ^ 2 / 2, by positivity, by linarith [pow_pos hr 2], fun p hp => by simp [he] at hp⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hQc.exists_isMinOn hne hgaps.continuous.abs.continuousOn
    have hpos : 0 < |gap p₀| :=
      abs_pos.2 fun h => hp₀.2.2.2 (F₀.rim_mem_near _ (F₀.sq_eq_of_gap_eq_zero h) hp₀.2.2.1)
    refine ⟨min (|gap p₀| / 4) (r ^ 2 / 2), by positivity,
      (min_le_right _ _).trans_lt (by linarith [pow_pos hr 2]), fun p hp => ?_⟩
    linarith [min_le_left (|gap p₀| / 4) (r ^ 2 / 2), show |gap p₀| ≤ |gap p| from hmin hp]
  -- a field tangent to the surface over the disc
  set Z : Set SpaceTime := {p | shadowPoint p ∈ roundDisc c r ∧ p.2 ∈ Icc a b} with hZ
  have hZc : IsClosed Z := hDcl.inter (isClosed_Icc.preimage continuous_snd)
  obtain ⟨V, hVs, hV⟩ := G.exists_tangentField (Z := ![Z, ∅])
    (fun i => by fin_cases i; exacts [hZc, isClosed_empty])
    (g := fun _ p => p.2) (fun _ => contDiff_snd) (fun p hp κ => by
      by_cases hpZ : p ∈ Z
      · obtain ⟨v, hv, hv2⟩ : ∃ v ∈ tangentSpan G.carrier p, v.2 ≠ 0 := by
          by_contra h
          push Not at h
          exact hreg p ⟨hp, hpZ.1, hpZ.2⟩ ⟨hp, h⟩
        refine ⟨(κ 0 / v.2) • v, Submodule.smul_mem _ _ hv, fun i hi => ?_⟩
        fin_cases i
        · simp [fderiv_snd, hv2]
        · exact absurd hi (notMem_empty p)
      · refine ⟨0, zero_mem _, fun i hi => ?_⟩
        fin_cases i
        exacts [absurd hi hpZ, absurd hi (notMem_empty p)])
    ![1, 0]
  have hV1 : ∀ p ∈ G.carrier, p ∈ Z → (V p).2 = 1 := fun p hp hpZ => by
    simpa [fderiv_snd] using (hV p hp).2 0 hpZ
  obtain ⟨ψ, hψ, hψinv⟩ := exists_reciprocal
  obtain ⟨θ, hθ, hθ1, hθc, -⟩ :=
    exists_contDiff_bump G.isCompact isOpen_univ (subset_univ G.carrier)
  set χ : SpaceTime → ℝ := fun p => Real.smoothTransition (2 - (gap p / ε) ^ 2) with hχ
  set d : SpaceTime → EuclideanSpace ℝ (Fin 3) :=
    fun p => (θ p * (1 - χ p)) • (ψ (V p).2 • (V p).1 - u p) with hd
  have hds : ContDiff ℝ ∞ d := (hθ.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((hgaps.div_const ε).pow 2))))).smul
    (((hψ.comp hVs.snd).smul hVs.fst).sub hu)
  have hdc : HasCompactSupport d := hθc.mul_right.smul_right
  obtain ⟨Kd, hKd⟩ := (hds.of_le (by simp) : ContDiff ℝ 1 d).lipschitzWith_of_hasCompactSupport
    hdc one_ne_zero
  obtain ⟨Bd, hBd⟩ := hdc.exists_bound_of_continuous hds.continuous
  set v : SpaceTime → EuclideanSpace ℝ (Fin 3) := fun p => u p + d p with hv
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ, hΦt⟩ := exists_unitSpeedFlow (hu.add hds) (hKu.add hKd)
    fun p => (norm_add_le _ _).trans (add_le_add (hBu p) (hBd p))
  set O : Set SpaceTime :=
    {p | 1 / 2 < (V p).2} ∩ (W ∪ {p | 2 < (gap p / ε) ^ 2}) with hO
  let F : G.SurfaceFlow O :=
    { flow := Φ
      velocity := v
      contDiff_velocity := hu.add hds
      contDiff_flow := hΦs
      flow_zero := hΦ0
      flow_add := hΦa
      hasDerivAt_flow := hΦ
      flow_time := hΦt
      isOpen := (isOpen_lt continuous_const hVs.continuous.snd).inter
        (hW.union (isOpen_lt continuous_const ((hgaps.continuous.div_const ε).pow 2)))
      tangent := fun p hp ⟨hVp, hcase⟩ => by
        have hθp : θ p = 1 := hθ1.self_of_nhdsSet p hp
        have hψp : ψ (V p).2 * (V p).2 = 1 := by
          rw [hψinv _ hVp, inv_mul_cancel₀ (by linarith [show (1 : ℝ) / 2 < (V p).2 from hVp])]
        have he : ((v p, 1) : SpaceTime) =
            χ p • ((u p, 1) : SpaceTime) + ((1 - χ p) * ψ (V p).2) • V p := by
          refine Prod.ext ?_ ?_
          · simp only [hv, hd, hθp, one_mul, Prod.fst_add, Prod.smul_fst, smul_sub, smul_smul,
              sub_smul, one_smul]
            module
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_assoc, hψp]
            ring
        rw [he]
        refine add_mem ?_ (Submodule.smul_mem _ _ (hV p hp).1)
        rcases hcase with hpW | hfar
        · exact Submodule.smul_mem _ _ (F₀.tangent_near p hp hpW)
        · rw [show χ p = 0 from Real.smoothTransition.zero_of_nonpos (by
            linarith [show (2 : ℝ) < (gap p / ε) ^ 2 from hfar]), zero_smul]
          exact zero_mem _ }
  have hband : ∀ p, |gap p| ≤ ε → v p = u p := fun p hp => by
    have h1 : (gap p / ε) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity), ← sq_abs (gap p)]
      exact pow_le_pow_left₀ (abs_nonneg _) hp 2
    simp [hv, hd, hχ, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 2 - (gap p / ε) ^ 2 by linarith)]
  have hinv : ∀ t p, gap (Ψ t p) = gap p := F₀.gap_space
  have hKF : LipschitzWith (Ku + Kd) fun p => ((v p, 1) : SpaceTime) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (hKu.add hKd).dist_le_mul p q
  have heq : ∀ t p, |gap p| ≤ ε → Φ t p = Ψ t p := fun t p hp => congrFun
    (integralCurve_unique hKF (hΦ p) (δ := fun t => Ψ t p)
      (fun s => by rw [hband _ ((hinv s p).symm ▸ hp)]; exact F₀.hasDerivAt_space p s)
      (t₀ := 0) (by simp [hΦ0, Ψ, F₀.space_zero])) t
  have hstay : ∀ t p, |gap (Φ t p)| ≤ ε → |gap p| ≤ ε := fun t p h => by
    have he := heq (-t) _ h
    rw [← hΦa, neg_add_cancel, hΦ0] at he
    rwa [he, hinv]
  -- the sign of the gap is kept
  have hsign : ∀ t p, gap p < -ε → gap (Φ t p) < -ε := fun t p hp => by
    by_contra h
    obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℝ)) (mem_univ t)
      (f := fun s => gap (Φ s p)) (hgaps.continuous.comp
        (hΦs.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
      (show -ε ∈ Icc _ _ from ⟨by simpa [hΦ0] using hp.le, not_lt.1 h⟩)
    have := abs_le.1 (hstay s p (by rw [show gap (Φ s p) = -ε from hs, abs_neg, abs_of_pos hε]))
    linarith [this.1]
  have hkey : ∀ t p, gap p ≤ 0 → gap (Φ t p) ≤ 0 ∧ (gap p < 0 → gap (Φ t p) < 0) := fun t p hp => by
    rcases lt_or_ge (gap p) (-ε) with h | h
    · have := hsign t p h
      exact ⟨by linarith, fun _ => by linarith⟩
    · rw [heq t p (abs_le.2 ⟨h, by linarith⟩), hinv]
      exact ⟨hp, id⟩
  have hdisc : ∀ p, (shadowPoint p ∈ roundDisc c r ↔ gap p ≤ 0) ∧
      (shadowPoint p ∈ openRoundDisc c r ↔ gap p < 0) := F₀.mem_iff_gap
  exact ⟨{
    toRimFlow := F₀
    domain := O
    surface := F
    width := ε
    width_pos := hε
    width_lt := hεr
    flow_eq := heq
    flow_mem := fun t p hp => (hdisc _).1.2 (hkey t p ((hdisc p).1.1 hp)).1
    flow_mem_open := fun t p hp =>
      (hdisc _).2.2 ((hkey t p ((hdisc p).2.1 hp).le).2 ((hdisc p).2.1 hp))
    cylinder := fun q hq hqt hqD => by
      refine ⟨show 1 / 2 < (V q).2 by rw [hV1 q hq ⟨hqD, hqt⟩]; norm_num, ?_⟩
      by_cases hqW : q ∈ W
      · exact .inl hqW
      · refine .inr ?_
        show 2 < (gap q / ε) ^ 2
        rw [← sq_abs, abs_div, abs_of_pos hε]
        have h3 : 3 < |gap q| / ε := (lt_div_iff₀ hε).2 (hεQ q ⟨hq, hqD, hqt, hqW⟩)
        nlinarith }⟩

end Canon.LinkCobordism

end
