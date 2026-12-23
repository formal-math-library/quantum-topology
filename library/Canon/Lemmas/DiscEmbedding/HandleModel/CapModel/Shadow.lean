/-
The shadow of the front at a corner in the chart.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.ChartMeet
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterThin

/-!
# The shadow of the front of a corner

The sweep before the rise to the socket stays, in the chart, near the quadrant between the axes
and the front of the corner at a given place across the circle.  The shadow at place `0` without
thickness lies in the disc and the filled corner and off the rim, so a thin shadow lies close to
them, and it meets the tube of the corner circle behind the given place only.

## Main definitions

* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsShadowed`: the places thin about that region.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_shadow_behind`: the shadow is behind in the tube.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.quadrant_mem_of_isShadowed_zero`: the shadow at `0`.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_shadow_subset_diff_tubeBox`: thin shadows are
  near the disc and the filled corners and off the thin tube of the rim.
-/

open Set Metric Complex Filter
open scoped Manifold Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

open CapModel

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan)

/-- The places of the chart within `6 e` of the quadrant and behind the front at `X₀`, up to `6 e`
in the imaginary coordinates. -/
def IsShadowed (e X₀ : ℝ) (y : (ℝ × ℝ) × ℂ) : Prop :=
  |y.2.re| ≤ 6 * e ∧ |y.2.im| ≤ 6 * e ∧ -(6 * e) ≤ y.1.1 ∧ -(6 * e) ≤ y.1.2 ∧
    ∃ s ∈ Icc (-13 / 64 : ℝ) (51 / 64),
      y.1.1 ≤ (P.cornerPlaces s X₀).1 ∧ y.1.2 ≤ (P.cornerPlaces s X₀).2

variable {P} {pq pq' : (ι × ℂ) × (ι × ℂ)} {i : ι} {R e X₀ : ℝ} {y : (ℝ × ℝ) × ℂ}

/-- The shadow lies where the chart is used. -/
theorem IsShadowed.mem_quadrantDom (hy : P.IsShadowed e X₀ y) (hR : 8 * R ≤ P.scale)
    (he : 6 * e ≤ R) (hX₀ : |X₀| ≤ R) : y ∈ P.quadrantDom (2 * R) := by
  obtain ⟨a1, a2, a3, a4, s, hs, a5, a6⟩ := hy
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hX₀
  have h0 : |(0 : ℝ)| ≤ R := by rwa [abs_zero]
  obtain ⟨-, b2, -, b4, b5, -, -⟩ := P.cornerPlaces_mem (b := true) hR hs hX₀ h0 h0
  have ht := P.scale_pos.1
  exact ⟨by linarith, a5.trans b2, by linarith, a6.trans b4,
    fun hq => a5.trans_lt (b5 (hq.trans a6)), by linarith, by linarith⟩

variable (P)

/-- **In the tube of a corner circle the shadow is behind.** -/
theorem exists_shadow_behind : ∃ c > (0 : ℝ), ∀ R e X₀ : ℝ, 8 * R ≤ P.scale → P.RowsIn (2 * R) →
    6 * e ≤ R → X₀ ∈ Ioc 0 c → X₀ ≤ R →
      ∀ pq ∈ C.pairs, ∀ pq' ∈ C.pairs, ∀ y, P.IsShadowed e X₀ y → ∀ s h X Y : ℝ,
        |h| ≤ R → |X| ≤ R → |Y| ≤ R →
        P.quadrant pq' y = P.loop pq ((s : ℂ) + (h : ℂ) * I,
          cornerPhase * ((X : ℂ) + (Y : ℂ) * I)) →
        pq' = pq ∧ X ≤ X₀ ∧ |h| ≤ 12 * e ∧ |Y| ≤ 12 * e := by
  obtain ⟨κ, hκ, hrise⟩ := P.exists_isRising_cornerPlaces
  refine ⟨κ, hκ, fun R e X₀ hR hrow he hX₀ hX₀R pq hpq pq' hpq' y hy s h X Y hh hX hY heq => ?_⟩
  obtain ⟨s₁, hs₁, he₁⟩ := P.exists_quadrant_eq_loop hpq hR s hX hh hY
  obtain ⟨rfl, s', hs', rfl⟩ := P.eq_corner_of_quadrant_eq hR hrow hpq hpq'
    (hy.mem_quadrantDom hR he (by rwa [abs_of_pos hX₀.1])) hs₁ hX hh hY (heq.trans he₁.symm)
  obtain ⟨a1, a2, -, -, a, ha, a3, a4⟩ := hy
  obtain ⟨c1, c2⟩ := abs_le_of_cornerTwist (C.sign pq') s' h Y
  refine ⟨rfl, le_of_not_gt fun hlt => ?_, by linarith, by linarith⟩
  exact (hrise.isFront X₀ ⟨by linarith [hX₀.1], hX₀.2⟩).ne_of_le_of_lt ha hs' a3 a4
    (P.cornerPlaces_mono s' hlt.le).1 (P.cornerPlaces_mono s' hlt.le).2
    (fun hS => P.cornerPlaces_fst_lt hlt hS) (fun hS => P.cornerPlaces_snd_lt hlt (not_le.1 hS))
    rfl

/-- Places under the chord of a corner are places of its fin. -/
theorem exists_smul_cornerPlace_eq {p q τ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp' : p ≤ P.scale * cornerFoot τ) (hq' : q ≤ P.scale * cornerFoot (1 - τ)) :
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ τ' ∈ Icc (0 : ℝ) 1,
      r • P.cornerPlace τ' = ((p : ℂ), ((-q : ℝ) : ℂ)) := by
  have ht := P.scale_pos.1
  have hf := contDiff_cornerFoot.continuous
  have h1 : 0 < cornerFoot 1 := cornerFoot_pos one_pos
  obtain ⟨τ', hτ', he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (f := fun x => q * cornerFoot x - p * cornerFoot (1 - x)) (by fun_prop)
    (show (0 : ℝ) ∈ Icc _ _ by
      simp only [cornerFoot_of_nonpos le_rfl, sub_zero, sub_self, mul_zero, zero_sub,
        Left.neg_nonpos_iff, mem_Icc]
      exact ⟨(mul_pos hp h1).le, (mul_pos hq h1).le⟩)
  have hpos : 0 < cornerFoot τ' := by
    rcases hτ'.1.lt_or_eq with h | h
    · exact cornerFoot_pos h
    · subst h
      simp [cornerFoot_of_nonpos] at he
      rcases he with h | h <;> linarith
  refine ⟨p / (P.scale * cornerFoot τ'), ⟨by positivity, ?_⟩, τ', hτ', ?_⟩
  · rw [div_le_one (by positivity)]
    by_contra! hlt
    have h2 : τ' < τ := cornerFoot_monotone.reflect_lt
      (lt_of_mul_lt_mul_left (hlt.trans_le hp') ht.le)
    have h3 := cornerFoot_monotone (show 1 - τ ≤ 1 - τ' by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h3 ht.le]
  · rw [cornerPlace, Prod.smul_mk, Complex.real_smul, Complex.real_smul, ← ofReal_mul, ← ofReal_mul]
    dsimp only at he
    have e1 : p / (P.scale * cornerFoot τ') * (P.scale * cornerFoot τ') = p :=
      div_mul_cancel₀ p (by positivity)
    rw [e1]
    congr 2
    rw [mul_neg, neg_inj, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination -P.scale * he

variable {P}

/-- **The shadow at the circle itself** is on the disc or the filled corner, off the rim. -/
theorem quadrant_mem_of_isShadowed_zero (hpq : pq ∈ C.pairs) (hy : P.IsShadowed 0 0 y) :
    P.quadrant pq y ∈ (C.disc pq.1.1 ∪ P.fin pq) \ C.rim pq.1.1 := by
  obtain ⟨ht, htr, hL⟩ := P.scale_pos
  obtain ⟨-, hdp, -, hdq, hd, -, -⟩ :=
    hy.mem_quadrantDom (R := 0) (by linarith) (by simp) (by simp)
  obtain ⟨⟨p, q⟩, A⟩ := y
  obtain ⟨a1, a2, a3, a4, s, hs, a5, a6⟩ := hy
  simp only [mul_zero, neg_zero] at a1 a2 a3 a4
  obtain rfl : A = 0 := Complex.ext (abs_nonpos_iff.1 a1) (abs_nonpos_iff.1 a2)
  simp only [middle] at hdp hdq
  dsimp only at hd a5
  have hdisc : ∀ x : ℂ, ‖x‖ < 1 →
      C.toFun pq.1.1 (x, 0) ∈ (C.disc pq.1.1 ∪ P.fin pq) \ C.rim pq.1.1 := fun x hx =>
    ⟨Or.inl ⟨x, mem_closedBall_zero_iff.2 hx.le, rfl⟩, fun ⟨z, hz, hz'⟩ => by
      obtain ⟨-, rfl⟩ := C.eq_of_toFun_eq_rim (mem_sphere_zero_iff_norm.1 hz) hx.le hz'.symm
      linarith [mem_sphere_zero_iff_norm.1 hz]⟩
  obtain ⟨hn1, hn2⟩ := C.norm_pairs pq hpq
  have hq2 : 1 / 4 < s → q ≤ 2 * P.scale := fun h4 => by
    refine a6.trans ?_
    simp only [cornerPlaces, if_pos h4.le, zero_mul, add_zero]
    have := cornerFoot_monotone (show 1 - (4 * s - 2) ≤ 2 by linarith)
    rw [cornerFoot_of_le (show (1 / 4 : ℝ) ≤ 2 by norm_num)] at this
    nlinarith
  simp only [cornerPlaces, zero_mul, add_zero] at a5
  rcases le_or_gt q (4 * P.scale) with h4 | h4
  · rw [quadrant, if_pos h4]
    simp only [Complex.zero_re, Complex.zero_im, ofReal_zero, zero_mul, add_zero]
    have hpn : ‖(p : ℂ)‖ < C.radius := by
      rw [norm_real, Real.norm_of_nonneg a3]; linarith
    rcases a4.eq_or_lt with rfl | hq0
    · simp only [ofReal_zero, neg_zero, mul_zero]
      rw [Prod.mk_add_mk, add_zero]
      exact hdisc _ ((norm_add_le _ _).trans_lt (by linarith))
    rcases a3.eq_or_lt with rfl | hp0
    · rw [zero_div, turnPhase_of_le (by norm_num), one_mul, ofReal_zero]
      have hqn : ‖-(q : ℂ)‖ < C.radius := by
        rw [norm_neg, norm_real, Real.norm_of_nonneg hq0.le]; linarith
      rw [toFun_box_eq_snd hpq (by simpa using C.radius_pos) hqn, ← P.self pq hpq,
        sheetFlip_zero]
      exact hdisc _ ((norm_add_le _ _).trans_lt (by rw [norm_sheetFlip]; linarith))
    set τ := 4 * s - 2 with hτ
    have hτ0 : 0 < τ := by
      by_contra! h
      rw [cornerFoot_of_nonpos h] at a5
      linarith
    simp only [cornerPlaces, if_pos (show 1 / 4 ≤ s by linarith), zero_mul, add_zero] at a6
    have hτ1 : τ < 1 := by
      by_contra! h
      rw [← hτ, cornerFoot_of_nonpos (show 1 - τ ≤ 0 by linarith)] at a6
      linarith
    have hpt : p ≤ P.scale := a5.trans
      (mul_le_of_le_one_right ht.le ((cornerFoot_le_self hτ0.le).trans hτ1.le))
    obtain ⟨r, hr, τ', hτ', he⟩ := P.exists_smul_cornerPlace_eq hp0 hq0 a5 a6
    rw [turnPhase_of_le ((div_le_iff₀ ht).2 (by linarith)), one_mul, ← ofReal_neg]
    refine ⟨Or.inr ⟨(r, τ'), ⟨hr, hτ'⟩, by simp only [he]⟩, fun ⟨z, hz, hz'⟩ => ?_⟩
    refine box_notMem_support hpq hpn (b := ((-q : ℝ) : ℂ)) ?_ (by exact_mod_cast hp0.ne')
      (by exact_mod_cast (neg_ne_zero.2 hq0.ne')) ?_
    · rw [norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hq0]; linarith
    · rw [Prod.mk_add_mk, zero_add] at hz'
      exact mem_iUnion.2 ⟨pq.1.1, z, sphere_subset_closedBall hz, hz'⟩
  · obtain rfl : p = 0 := by
      refine le_antisymm ?_ a3
      have hs4 : s ≤ 1 / 4 := by
        by_contra! h
        linarith [hq2 h]
      rwa [cornerFoot_of_nonpos (show 4 * s - 2 ≤ 0 by linarith), mul_zero] at a5
    rw [quadrant, if_neg (not_le.2 h4)]
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, ofReal_zero, neg_zero, zero_mul,
      add_zero]
    exact hdisc _ (P.norm_lt pq hpq _ ⟨by linarith, by linarith⟩)

/-- The thin shadows form a compact set. -/
theorem isCompact_shadow (hR : 8 * R ≤ P.scale) :
    IsCompact {q : (ℝ × ℝ) × (ℝ × ℝ) × ℂ |
      q.1 ∈ Icc 0 (R / 6) ×ˢ Icc 0 (R / 6) ∧ P.IsShadowed q.1.1 q.1.2 q.2} := by
  rcases lt_or_ge R 0 with hR0 | hR0
  · convert isCompact_empty
    refine eq_empty_of_forall_notMem fun q hq => ?_
    linarith [hq.1.1.1, hq.1.1.2]
  set K : Set (((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℂ) :=
    ((Icc 0 (R / 6) ×ˢ Icc 0 (R / 6)) ×ˢ Icc (-13 / 64) (51 / 64)) ×ˢ
      ((Icc (-R) P.middle ×ˢ Icc (-R) (P.len - P.middle)) ×ˢ closedBall 0 (2 * R))
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
  have hc : Continuous fun w : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℂ => P.cornerPlaces w.1.2 w.1.1.2 :=
    P.continuous_cornerPlaces.comp (f := fun w : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℂ =>
      (w.1.2, w.1.1.2)) (by fun_prop)
  set N : Set (((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℂ) := {w | |w.2.2.re| ≤ 6 * w.1.1.1} ∩
    {w | |w.2.2.im| ≤ 6 * w.1.1.1} ∩ {w | -(6 * w.1.1.1) ≤ w.2.1.1} ∩
    {w | -(6 * w.1.1.1) ≤ w.2.1.2} ∩ {w | w.2.1.1 ≤ (P.cornerPlaces w.1.2 w.1.1.2).1} ∩
    {w | w.2.1.2 ≤ (P.cornerPlaces w.1.2 w.1.1.2).2}
  have hN : IsClosed N := by
    refine ((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_ <;>
      first
      | exact isClosed_le (by fun_prop) (by fun_prop)
      | exact isClosed_le (by fun_prop) hc.fst
      | exact isClosed_le (by fun_prop) hc.snd
  convert (hK.inter_right hN).image
    (f := fun w : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℂ => (w.1.1, w.2)) (by fun_prop) using 1
  refine Subset.antisymm ?_ ?_
  · rintro ⟨eX, y⟩ ⟨⟨⟨he0, he⟩, ⟨hX0, hX⟩⟩, hy⟩
    obtain ⟨-, d2, -, d4, -, d6, d7⟩ :=
      hy.mem_quadrantDom hR (by linarith) (by rw [abs_of_nonneg hX0]; linarith)
    obtain ⟨a1, a2, a3, a4, s, hs, a5, a6⟩ := hy
    exact ⟨((eX, s), y), ⟨⟨⟨⟨⟨he0, he⟩, ⟨hX0, hX⟩⟩, hs⟩, ⟨⟨by linarith, d2⟩, by linarith, d4⟩,
      mem_closedBall_zero_iff.2 ((norm_le_abs_re_add_abs_im _).trans (by linarith))⟩,
        ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, rfl⟩
  · rintro _ ⟨⟨⟨eX, s⟩, y⟩, ⟨⟨⟨h1, hs⟩, -⟩, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, rfl⟩
    exact ⟨h1, a1, a2, a3, a4, s, hs, a5, a6⟩

theorem continuousOn_quadrant_shadow (hR : 8 * R ≤ P.scale) (hrow : P.RowsIn (2 * R))
    (hpq : pq ∈ C.pairs) :
    ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) × ℂ => P.quadrant pq q.2)
      {q | q.1 ∈ Icc 0 (R / 6) ×ˢ Icc 0 (R / 6) ∧ P.IsShadowed q.1.1 q.1.2 q.2} :=
  (P.continuousOn_quadrant (by linarith [P.scale_pos.1]) hrow hpq).comp continuousOn_snd
    fun _ ⟨⟨h1, h2⟩, hq⟩ => hq.mem_quadrantDom hR (by linarith [h1.2])
      (by rw [abs_of_nonneg h2.1]; linarith [h2.2, h2.1])

/-- **Thin shadows are near the shadows at the circles.** -/
theorem exists_shadow_subset (hR0 : 0 < R) (hR : 8 * R ≤ P.scale) (hrow : P.RowsIn (2 * R))
    {U : Set M} (hU : IsOpen U)
    (h : ∀ pq ∈ C.pairs, pq.1.1 = i → ∀ y, P.IsShadowed 0 0 y → P.quadrant pq y ∈ U) :
    ∃ ε > (0 : ℝ), ∀ pq ∈ C.pairs, pq.1.1 = i → ∀ e ≤ ε, ∀ X₀ ∈ Icc 0 ε, ∀ y,
      P.IsShadowed e X₀ y → P.quadrant pq y ∈ U := by
  suffices hone : ∀ pq ∈ C.pairs, ∀ᶠ ε : ℝ in 𝓝[>] 0, pq.1.1 = i → ∀ e ≤ ε, ∀ X₀ ∈ Icc 0 ε,
      ∀ y, P.IsShadowed e X₀ y → P.quadrant pq y ∈ U by
    obtain ⟨ε, hε, hε0⟩ :=
      (((eventually_all_finset _).2 hone).and eventually_mem_nhdsWithin).exists
    exact ⟨ε, hε0, hε⟩
  intro pq hpq
  set S := {q : (ℝ × ℝ) × (ℝ × ℝ) × ℂ |
    q.1 ∈ Icc 0 (R / 6) ×ˢ Icc 0 (R / 6) ∧ P.IsShadowed q.1.1 q.1.2 q.2}
  by_cases hi : pq.1.1 = i
  swap
  · exact Eventually.of_forall fun _ h' => absurd h' hi
  have hS : IsCompact S := isCompact_shadow hR
  have hB : IsCompact (S ∩ (fun q => P.quadrant pq q.2) ⁻¹' Uᶜ) :=
    hS.of_isClosed_subset ((continuousOn_quadrant_shadow hR hrow hpq).preimage_isClosed_of_isClosed
      hS.isClosed hU.isClosed_compl) inter_subset_left
  obtain ⟨m, hm, hmle⟩ := hB.exists_forall_le' (f := fun q => q.1.1 + q.1.2) (a := (0 : ℝ))
    (by fun_prop) fun q ⟨⟨⟨h1, h2⟩, hy⟩, hout⟩ => by
      rcases (add_nonneg h1.1 h2.1).lt_or_eq with h0 | h0
      · exact h0
      · rw [show q.1.1 = 0 by linarith [h1.1, h2.1], show q.1.2 = 0 by linarith [h1.1, h2.1]] at hy
        exact absurd (h pq hpq hi q.2 hy) hout
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (R / 6) (m / 2) by positivity)] with ε hε _ e he X₀
    hX₀ y hy
  by_contra hout
  have h1 : ε < R / 6 := hε.2.trans_le (min_le_left _ _)
  have h2 : ε < m / 2 := hε.2.trans_le (min_le_right _ _)
  have he0 : 0 ≤ e := by linarith [(abs_nonneg y.2.re).trans hy.1]
  have := hmle ((e, X₀), y) ⟨⟨⟨⟨he0, by linarith⟩, hX₀.1, by linarith [hX₀.2]⟩, hy⟩, hout⟩
  linarith [hX₀.2]

/-- **Thin shadows are near the disc and the filled corners, off the tube of the rim.** -/
theorem exists_shadow_subset_diff_tubeBox [T2Space M] {Γ : ℂ × ℂ → M}
    (hΓ : IsTube J circlePeriods Γ) (hcol : C.HasCollar i Γ) (hR0 : 0 < R) (hR : 8 * R ≤ P.scale)
    (hrow : P.RowsIn (2 * R)) :
    ∃ κ₀ > (0 : ℝ), ∀ U : Set M, IsOpen U → C.disc i ⊆ U →
      (∀ pq ∈ C.pairs, pq.1.1 = i → P.fin pq ⊆ U) →
      ∃ ε > (0 : ℝ), ∀ pq ∈ C.pairs, pq.1.1 = i → ∀ e ≤ ε, ∀ X₀ ∈ Icc 0 ε, ∀ y,
        P.IsShadowed e X₀ y → P.quadrant pq y ∈ U \ tubeBox Γ κ₀ := by
  classical
  set S := {q : (ℝ × ℝ) × (ℝ × ℝ) × ℂ |
    q.1 ∈ Icc 0 (R / 6) ×ˢ Icc 0 (R / 6) ∧ P.IsShadowed q.1.1 q.1.2 q.2}
  set K := ⋃ pq ∈ C.pairs.filter (fun pq => pq.1.1 = i),
    (fun q : (ℝ × ℝ) × (ℝ × ℝ) × ℂ => P.quadrant pq q.2) '' (S ∩ Prod.fst ⁻¹' {0})
  have hK : IsClosed K := isClosed_biUnion_finset fun pq hpq =>
    (((isCompact_shadow hR).inter_right (isClosed_singleton.preimage continuous_fst)
      ).image_of_continuousOn ((continuousOn_quadrant_shadow hR hrow
        (Finset.mem_filter.1 hpq).1).mono inter_subset_left)).isClosed
  obtain ⟨κ₀, hκ₀, hdisj⟩ := exists_disjoint_tubeBox_of_isClosed hΓ hK fun t ht => by
    obtain ⟨pq, hpq, q, ⟨⟨-, hy⟩, h0⟩, he⟩ := mem_iUnion₂.1 ht
    obtain ⟨h', rfl⟩ := Finset.mem_filter.1 hpq
    rw [show q.1.1 = 0 from congrArg Prod.fst h0, show q.1.2 = 0 from congrArg Prod.snd h0] at hy
    exact (quadrant_mem_of_isShadowed_zero h' hy).2
      (hcol.rim_eq.superset ⟨t, (he : P.quadrant pq q.2 = _).symm⟩)
  refine ⟨κ₀, hκ₀, fun U hU hdU hfU => exists_shadow_subset hR0 hR hrow
    (hU.sdiff (hΓ.isCompact_image_box κ₀).isClosed) fun pq hpq hi y hy => ⟨?_, fun hmem => ?_⟩⟩
  · rcases (quadrant_mem_of_isShadowed_zero hpq hy).1 with h | h
    · exact hdU (hi ▸ h)
    · exact hfU pq hpq hi h
  · refine disjoint_left.1 hdisj hmem (mem_iUnion₂.2 ⟨pq, Finset.mem_filter.2 ⟨hpq, hi⟩,
      ((0, 0), y), ⟨⟨?_, hy⟩, rfl⟩, rfl⟩)
    exact ⟨⟨le_rfl, by positivity⟩, le_rfl, by positivity⟩

end DiscEmbedding.PlumbedDiscs.CornerPlan
