/-
Where the orbits of a sheet flow enter the sheet and which of them run into saddles.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.BranchParam

/-!
# Entry of orbits into a sheet

An orbit that starts on the rim where `s < 0` runs into the open sheet.  It runs into a saddle
exactly when its start is a foot of that saddle, and there is one foot for each of the two sides
of the saddle along its stable line; all other orbits from the rim are regular in the open sheet.

## Main definitions

* `Canon.Sutured.SheetFlow.IsFoot`, `Canon.Sutured.SheetFlow.IsFootAt`

## Main results

* `Canon.Sutured.SheetFlow.flow_enter_eq_one`
* `Canon.Sutured.SheetFlow.flow_mem_regular`
* `Canon.Sutured.SheetFlow.exists_isFootAt`, `Canon.Sutured.SheetFlow.IsFootAt.eq`
* `Canon.Sutured.SheetFlow.finite_isFoot`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ}
  {φ : N → ℂ} {θ : ℝ → N → N} (G : SheetFlow o P.height s φ)

/-- A point of the rim where `s < 0` whose orbit stays in the open side and tends to a saddle. -/
def IsFoot (θ : ℝ → N → N) (z : Fin G.size) (q : N) : Prop :=
  q ∈ P.rim φ ∧ s q < 0 ∧ (∀ t > 0, 0 < P.height (θ t q)) ∧
    Tendsto (fun t => θ t q) atTop (𝓝 (G.saddle z))

/-- A foot whose orbit arrives on the side `σ` of the stable line, `true` for positive
coordinates. -/
def IsFootAt (θ : ℝ → N → N) (z : Fin G.size) (σ : Bool) (q : N) : Prop :=
  G.IsFoot θ z q ∧ ∀ᶠ t in atTop, θ t q ∈ (G.chart z).source ∧ G.chart z (θ t q) 0 = 0 ∧
    G.chart z (θ t q) 1 ≠ 0 ∧ decide (0 < G.chart z (θ t q) 1) = σ

/-- An orbit from the rim where `s < 0` and from the sheet nearby runs in the open side for some
uniform time. -/
theorem eventually_enter (hθ : IsFlowOf θ G.field) {q : N} (hq : q ∈ P.rim φ) (hsq : s q < 0) :
    ∃ δ > 0, ∀ᶠ x in 𝓝 q, 0 ≤ P.height x → ∀ u ∈ Ioc 0 δ, 0 < P.height (θ u x) := by
  have hh := P.isCompactSide.contMDiff
  set R := rateAlong G.field P.height
  obtain ⟨c, -, hr⟩ := G.rate_rim
  have hRq : 0 < R q := by
    show 0 < rateAlong G.field P.height q
    rw [(hr q hq.1 hq.2).2]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (hr q hq.1 hq.2).1 hsq)
  have hc : Continuous fun p : ℝ × N => R (θ p.1 p.2) :=
    (G.contMDiff_rate hh).continuous.comp hθ.continuous
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), q), 0 < R (θ p.1 p.2) :=
    hc.continuousAt.eventually (eventually_gt_nhds (by simpa [hθ.map_zero] using hRq))
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
  obtain ⟨ε, hε, hin⟩ := Metric.eventually_nhds_iff.1 hpa
  refine ⟨ε / 2, half_pos hε, hpb.mono fun x hx h0 u hu => ?_⟩
  have hd : ∀ t, HasDerivAt (fun r => P.height (θ r x)) (R (θ t x)) t := fun t =>
    hθ.hasDerivAt_comp (hh.mdifferentiable (by simp)) x t
  have hm : StrictMonoOn (fun r => P.height (θ r x)) (Icc 0 u) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun r _ => (hd r).continuousAt.continuousWithinAt)
      fun r hr' => by
      rw [interior_Icc] at hr'
      rw [(hd r).deriv]
      exact hab (hin (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr'.1]
        linarith [hr'.2, hu.2])) hx
  have h1 := hm (left_mem_Icc.2 hu.1.le) (right_mem_Icc.2 hu.1.le) hu.1
  simp only [hθ.map_zero] at h1
  linarith

omit [IsManifold (𝓡 3) ∞ N] in
/-- The rim is in the closure of the open sheet. -/
theorem mem_closure_openSheet [IsManifold (𝓡 3) ∞ N] (hφ : P.IsSheet φ) {q : N}
    (hq : q ∈ P.rim φ) : q ∈ closure {x | 0 < P.height x ∧ φ x = 1} := by
  have hO : IsOpen {y | 0 < (φ y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  obtain ⟨e, he, hqe, hsub, -, hev⟩ := exists_chart_two_functions hO
    (show q ∈ {y | 0 < (φ y).re} by simp [hq.2]) P.isCompactSide.contMDiff.contMDiffOn
    hφ.contMDiff_im.contMDiffOn (hφ.transverse q hq.1 hq.2)
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => e q + r • EuclideanSpace.single 0 (1 : ℝ)
  have hc : Tendsto c (𝓝[>] 0) (𝓝 (e q)) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 (e q)
      (by simp)).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun r => e.symm (c r)) (𝓝[>] 0) (𝓝 q) := by
    have := (e.continuousAt_symm (e.map_source hqe)).tendsto.comp hc
    rwa [e.left_inv hqe] at this
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [hc.eventually (e.open_target.mem_nhds (e.map_source hqe)),
    self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  obtain ⟨h2, h3⟩ := hev _ (e.map_target hr)
  rw [e.right_inv hr] at h2 h3
  have hh : P.height (e.symm (c r)) = r := by
    rw [← h2]; simp [c, (hev q hqe).1, hq.1]
  refine ⟨by rw [hh]; exact hr0, hφ.eq_one_of_im_eq_zero (by rw [hh]; exact hr0.le) ?_
    (le_of_lt (hsub (e.map_target hr)))⟩
  rw [← h3]
  simp [c, (hev q hqe).2, hq.2]

variable [T2Space N]

/-- An orbit from the rim in the open side is on the sheet. -/
theorem flow_enter_eq_one (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field) {q : N}
    (hq : q ∈ P.rim φ) (hsq : s q < 0) {t : ℝ} (ht : 0 < t)
    (hin : ∀ u ∈ Ioc 0 t, 0 < P.height (θ u q)) : φ (θ t q) = 1 := by
  obtain ⟨δ, hδ, hev⟩ := G.eventually_enter hθ hq hsq
  set u₀ := min δ t
  have hu₀ : 0 < u₀ := lt_min hδ ht
  have hc : Continuous fun x => φ (θ u₀ x) :=
    hφ.contMDiff.continuous.comp (hθ.continuous.comp (continuous_const.prodMk continuous_id))
  have h0 : φ (θ u₀ q) = 1 := by
    obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 hev
    have hsub : {x | 0 < P.height x ∧ φ x = 1} ∩ U ⊆ {x | φ (θ u₀ x) = 1} := fun x hx =>
      G.flow_mem_sheet hφ hθ hx.1.2 fun u hu => by
        rw [uIcc_of_le hu₀.le] at hu
        rcases hu.1.lt_or_eq with hu' | hu'
        · exact hU x hx.2 hx.1.1.le u ⟨hu', hu.2.trans (min_le_left _ _)⟩
        · rw [← hu', hθ.map_zero]; exact hx.1.1
    exact (isClosed_eq hc continuous_const).closure_subset_iff.2 hsub
      (inter_comm _ U ▸ hUo.inter_closure ⟨hqU, mem_closure_openSheet hφ hq⟩)
  have h1 := G.flow_mem_sheet hφ hθ h0 (t := t - u₀) fun u hu => by
    rw [uIcc_of_le (by linarith [min_le_right δ t])] at hu
    rw [← hθ.map_add]
    exact hin _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rwa [← hθ.map_add, sub_add_cancel] at h1

/-- An orbit from the rim is on no arc out of a saddle. -/
theorem flow_notMem_unstableIn (hθ : IsFlowOf θ G.field) {q : N} (hq : q ∈ P.rim φ) {t : ℝ}
    (ht : 0 ≤ t) (z : Fin G.size) : θ t q ∉ unstableIn P.height G.field (G.saddle z) := fun h => by
  have h1 := ((mem_unstableIn_iff G.contMDiff_field hθ).1 h).1 (-t) (neg_nonpos.2 ht)
  rw [← hθ.map_add, neg_add_cancel, hθ.map_zero, hq.1] at h1
  exact lt_irrefl _ h1

/-- An orbit from the rim runs into a saddle exactly from its feet. -/
theorem flow_mem_stableIn_iff (hθ : IsFlowOf θ G.field) {q : N} (hq : q ∈ P.rim φ)
    (hsq : s q < 0) {t : ℝ} (ht : 0 < t) (hin : ∀ u ∈ Ioc 0 t, 0 < P.height (θ u q))
    (z : Fin G.size) :
    θ t q ∈ stableIn P.height G.field (G.saddle z) ↔ G.IsFoot θ z q := by
  rw [mem_stableIn_iff G.contMDiff_field hθ]
  constructor
  · rintro ⟨hp, hl⟩
    refine ⟨hq, hsq, fun u hu => ?_, ?_⟩
    · by_cases hut : u ≤ t
      · exact hin u ⟨hu, hut⟩
      · have := hp (u - t) (by linarith)
        rwa [← hθ.map_add, sub_add_cancel] at this
    · refine (hl.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun u => ?_
      show θ (u + -t) (θ t q) = θ u q
      rw [← hθ.map_add, neg_add_cancel_right]
  · rintro ⟨-, -, hp, hl⟩
    refine ⟨fun u hu => by rw [← hθ.map_add]; exact hp _ (by linarith), ?_⟩
    refine (hl.comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun u => ?_
    show θ (u + t) q = θ u (θ t q)
    rw [hθ.map_add]

/-- An orbit from a point of the rim that is no foot is regular in the open sheet. -/
theorem flow_mem_regular (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field) {q : N}
    (hq : q ∈ P.rim φ) (hsq : s q < 0) (hfoot : ∀ z, ¬ G.IsFoot θ z q) {t : ℝ} (ht : 0 < t)
    (hin : ∀ u ∈ Ioc 0 t, 0 < P.height (θ u q)) : θ t q ∈ G.regular := by
  refine ⟨⟨hin t ⟨ht, le_rfl⟩, G.flow_enter_eq_one hφ hθ hq hsq ht hin⟩, ?_⟩
  simp only [mem_iUnion, not_exists, mem_union, not_or]
  exact fun z => ⟨G.flow_notMem_unstableIn hθ hq ht.le z,
    fun h => hfoot z ((G.flow_mem_stableIn_iff hθ hq hsq ht hin z).1 h)⟩

omit [T2Space N] in
/-- The saddle is the origin of its chart, inside which some cube lies. -/
theorem exists_saddleBox (z : Fin G.size) :
    ∃ R > 0, coordBox R ⊆ (G.chart z).target := by
  obtain ⟨R, hR, hsub⟩ := exists_coordBox_subset (U := (G.chart z).target) (by
    have h := (G.chart z).map_source (G.chart_mem z).2.1
    rw [(G.chart_mem z).2.2] at h
    exact (G.chart z).open_target.mem_nhds h)
  exact ⟨R, hR, hsub⟩

/-- **Every foot arrives on one side of the stable line.** -/
theorem IsFoot.exists_side (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field) {z : Fin G.size}
    {q : N} (hfoot : G.IsFoot θ z q) : ∃ σ, G.IsFootAt θ z σ q := by
  obtain ⟨hq, hsq, hp, hl⟩ := hfoot
  obtain ⟨R, hR, hbox⟩ := G.exists_saddleBox z
  set e := G.chart z
  obtain ⟨he, hze, he0⟩ := G.chart_mem z
  have hcl : Tendsto (fun t => e (θ t q)) atTop (𝓝 0) := by
    rw [← he0]; exact (e.continuousAt hze).tendsto.comp hl
  have hcoord : ∀ l : Fin 3, ∀ᶠ t in atTop, |e (θ t q) l| < R / 2 := fun l => by
    have h1 := ((PiLp.continuous_apply 2 _ l).abs.tendsto' (0 : EuclideanSpace ℝ (Fin 3)) 0
      (by simp)).comp hcl
    exact h1.eventually (eventually_lt_nhds (half_pos hR))
  obtain ⟨T₁, hev⟩ := eventually_atTop.1 (((hl.eventually (e.open_source.mem_nhds hze)).and
    ((hcoord 0).and (hcoord 1))).and (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨⟨hsrc, h0, h1⟩, hT⟩ := hev T₁ le_rfl
  set a := e (θ T₁ q) 0
  set b := e (θ T₁ q) 1
  have hon : φ (θ T₁ q) = 1 := G.flow_enter_eq_one hφ hθ hq hsq hT fun u hu => hp u hu.1
  have hpt : θ T₁ q = e.symm (point a b 0) := by
    have h2 : e (θ T₁ q) = point a b 0 := by
      ext l; fin_cases l
      · rfl
      · rfl
      · exact ((G.chart_sheet z _ hsrc).2.1).1 hon
    rw [← h2, e.left_inv hsrc]
  have hflow : ∀ t ≥ 0, |a * Real.exp t| ≤ R →
      θ (t + T₁) q = e.symm (point (a * Real.exp t) (b * Real.exp (-t)) 0) := fun t ht hat => by
    rw [hθ.map_add, hpt]
    refine G.flow_chart_symm hθ z hbox (by linarith [h0]) (by linarith [h1]) hat ?_
    rw [abs_mul, Real.abs_exp]
    calc |b| * Real.exp (-t) ≤ |b| * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) (abs_nonneg b)
      _ ≤ R := by linarith
  have hread : ∀ t ≥ 0, |a * Real.exp t| ≤ R →
      e (θ (t + T₁) q) = point (a * Real.exp t) (b * Real.exp (-t)) 0 := fun t ht hat => by
    rw [hflow t ht hat]
    refine e.right_inv (hbox fun l => ?_)
    fin_cases l
    · simpa using hat
    · show |b * Real.exp (-t)| ≤ R
      rw [abs_mul, Real.abs_exp]
      calc |b| * Real.exp (-t) ≤ |b| * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) (abs_nonneg b)
        _ ≤ R := by linarith
    · simp [hR.le]
  have ha : a = 0 := by
    by_contra ha
    have hpos : 0 < |a| := abs_pos.2 ha
    set t := Real.log (R / |a|)
    have ht : 0 ≤ t := Real.log_nonneg ((one_le_div hpos).2 (by linarith))
    have hexp : |a * Real.exp t| = R := by
      rw [abs_mul, Real.abs_exp, Real.exp_log (div_pos hR hpos), mul_div_cancel₀ _ hpos.ne']
    have h2 := (hev (t + T₁) (by linarith)).1.2.1
    rw [hread t ht hexp.le, point_zero, hexp] at h2
    linarith
  have hb : b ≠ 0 := by
    intro hb
    have hz : θ T₁ q = G.saddle z := by
      have h3 : point a b 0 = e (G.saddle z) := by
        rw [he0, ha, hb]; ext l; fin_cases l <;> rfl
      rw [hpt, h3, e.left_inv hze]
    have h4 := hθ.eq_self_of_field_eq_zero G.contMDiff_field (G.saddle_mem z).2.2 (-T₁)
    rw [← hz, ← hθ.map_add, neg_add_cancel, hθ.map_zero] at h4
    have h5 := (G.saddle_mem z).1
    rw [← hz, ← h4, hq.1] at h5
    exact lt_irrefl _ h5
  refine ⟨decide (0 < b), ⟨hq, hsq, hp, hl⟩, ?_⟩
  filter_upwards [eventually_ge_atTop T₁] with u hu
  refine ⟨(hev u hu).1.1, ?_⟩
  have h2 := hread (u - T₁) (sub_nonneg.2 hu) (by simp [ha, hR.le])
  rw [sub_add_cancel] at h2
  rw [h2, point_zero, point_one, ha, zero_mul]
  refine ⟨rfl, mul_ne_zero hb (Real.exp_pos _).ne', decide_eq_decide.2 ?_⟩
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

/-- **A saddle has at most one foot on each side.** -/
theorem IsFootAt.eq (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field) {z : Fin G.size} {σ : Bool}
    {q q' : N} (h : G.IsFootAt θ z σ q) (h' : G.IsFootAt θ z σ q') : q = q' := by
  obtain ⟨R, hR, hbox⟩ := G.exists_saddleBox z
  set e := G.chart z
  obtain ⟨he, hze, he0⟩ := G.chart_mem z
  have small : ∀ {r : N}, G.IsFootAt θ z σ r → ∀ᶠ t in atTop,
      |e (θ t r) 1| ≤ R ∧ θ t r ∈ e.source ∧ e (θ t r) 0 = 0 ∧ e (θ t r) 1 ≠ 0 ∧
        decide (0 < e (θ t r) 1) = σ ∧ 0 < t ∧ φ (θ t r) = 1 := fun {r} hr => by
    have hc : Tendsto (fun t => |e (θ t r) 1|) atTop (𝓝 0) :=
      ((PiLp.continuous_apply 2 _ 1).abs.tendsto' (e (G.saddle z)) 0 (by simp [e, he0])).comp
        ((e.continuousAt hze).tendsto.comp hr.1.2.2.2)
    filter_upwards [hc.eventually (eventually_le_nhds hR), hr.2, eventually_gt_atTop (0 : ℝ)]
      with t h1 h2 ht
    exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, ht,
      G.flow_enter_eq_one hφ hθ hr.1.1 hr.1.2.1 ht fun u hu => hr.1.2.2.1 u hu.1⟩
  obtain ⟨t, ht⟩ := (small h).exists
  obtain ⟨t', ht'⟩ := (small h').exists
  obtain ⟨hbR, hs, ha, hb, hσ, ht0, hon⟩ := ht
  obtain ⟨hbR', hs', ha', hb', hσ', ht0', hon'⟩ := ht'
  have hread : ∀ {x : N}, x ∈ e.source → e x 0 = 0 → φ x = 1 → x = e.symm (point 0 (e x 1) 0) :=
    fun {x} hx h0 h1 => by
      have h2 : e x = point 0 (e x 1) 0 := by
        ext l; fin_cases l
        · exact h0
        · rfl
        · exact ((G.chart_sheet z _ hx).2.1).1 h1
      rw [← h2, e.left_inv hx]
  set b := e (θ t q) 1
  set b' := e (θ t' q') 1
  have hbb : 0 < b' / b := by
    rcases lt_or_gt_of_ne hb with hn | hp
    · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 fun h0 => by
        simp [h0, hn.not_gt] at hσ hσ'; simp [hσ'] at hσ) hb') hn
    · exact div_pos (not_le.1 fun h0 => by
        simp [hp, h0.not_gt] at hσ hσ'; simp [hσ'] at hσ) hp
  set τ := -Real.log (b' / b)
  have hfl : θ τ (θ t q) = θ t' q' := by
    rw [hread hs ha hon, hread hs' ha' hon']
    have h1 : b * Real.exp (-τ) = b' := by
      rw [neg_neg, Real.exp_log hbb, mul_div_cancel₀ _ hb]
    rw [G.flow_chart_symm hθ z hbox (by simp [hR.le]) hbR (by simp [hR.le])
      (by rw [h1]; exact hbR'), zero_mul, h1]
  have hqq : θ (τ + t - t') q = q' := by
    have h2 := congrArg (θ (-t')) hfl
    rwa [← hθ.map_add, ← hθ.map_add, ← hθ.map_add, neg_add_cancel, hθ.map_zero,
      neg_add_eq_sub, sub_add_eq_add_sub] at h2
  rcases lt_trichotomy (τ + t - t') 0 with hlt | heq | hgt
  · have h3 := h'.1.2.2.1 (-(τ + t - t')) (neg_pos.2 hlt)
    rw [← hqq, ← hθ.map_add, neg_add_cancel, hθ.map_zero, h.1.1.1] at h3
    exact absurd h3 (lt_irrefl _)
  · rw [← hqq, heq, hθ.map_zero]
  · have h3 := h.1.2.2.1 _ hgt
    rw [hqq, h'.1.1.1] at h3
    exact absurd h3 (lt_irrefl _)

/-- There are finitely many feet. -/
theorem finite_isFoot (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field) :
    {q | ∃ z, G.IsFoot θ z q}.Finite := by
  have h : {q | ∃ z, G.IsFoot θ z q} = ⋃ p : Fin G.size × Bool, {q | G.IsFootAt θ p.1 p.2 q} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, Prod.exists]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.exists_side G hφ hθ⟩, fun ⟨z, σ, hz⟩ => ⟨z, hz.1⟩⟩
  rw [h]
  refine finite_iUnion fun p => Set.Subsingleton.finite fun a ha b hb => ?_
  exact IsFootAt.eq G hφ hθ ha hb

variable [CompactSpace N]

/-- **A saddle has a foot on each side.** -/
theorem exists_isFootAt (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hθ : IsFlowOf θ G.field) (z : Fin G.size) (σ : Bool) : ∃ q, G.IsFootAt θ z σ q := by
  obtain ⟨R, hR, hbox⟩ := G.exists_saddleBox z
  set e := G.chart z
  obtain ⟨he, hze, he0⟩ := G.chart_mem z
  set w : ℝ := if σ then R / 2 else -(R / 2)
  have hw0 : w ≠ 0 := by cases σ <;> simp [w, hR.ne']
  have hwσ : decide (0 < w) = σ := by
    cases σ <;> simp [w, (half_pos hR).le, half_pos hR]
  have hwR : |w| ≤ R := by cases σ <;> simp [w, abs_of_pos (half_pos hR)] <;> linarith
  have hmem : ∀ t ≥ (0 : ℝ), point 0 (w * Real.exp (-t)) 0 ∈ coordBox R := fun t ht l => by
    fin_cases l
    · simp [hR.le]
    · show |w * Real.exp (-t)| ≤ R
      rw [abs_mul, Real.abs_exp]
      exact (mul_le_of_le_one_right (abs_nonneg w) (Real.exp_le_one_iff.2 (by linarith))).trans hwR
    · simp [hR.le]
  set x := e.symm (point 0 w 0) with hxdef
  have hflow : ∀ t ≥ (0 : ℝ), θ t x = e.symm (point 0 (w * Real.exp (-t)) 0) := fun t ht => by
    have hle := hmem t ht 1
    simp only [point_one] at hle
    simpa [x] using G.flow_chart_symm hθ z hbox (a := 0) (b := w) (t := t) (by simp [hR.le]) hwR
      (by simp [hR.le]) hle
  have hread : ∀ t ≥ (0 : ℝ), θ t x ∈ e.source ∧ e (θ t x) = point 0 (w * Real.exp (-t)) 0 :=
    fun t ht => by
      rw [hflow t ht]
      exact ⟨e.map_target (hbox (hmem t ht)), e.right_inv (hbox (hmem t ht))⟩
  have hxs : x ∈ e.source ∧ e x = point 0 w 0 := by simpa [hθ.map_zero] using hread 0 le_rfl
  have hx1 : φ x = 1 := ((G.chart_sheet z x hxs.1).2.1).2 (by rw [hxs.2]; rfl)
  have hxh : 0 < P.height x := (G.chart_sheet z x hxs.1).1
  have hlim : Tendsto (fun t => θ t x) atTop (𝓝 (G.saddle z)) := by
    have hc : Continuous fun c : ℝ => point 0 c 0 :=
      (contDiff_point (n := ∞) contDiff_const contDiff_id contDiff_const).continuous
    have hp : point 0 0 0 = e (G.saddle z) := by rw [he0]; ext l; fin_cases l <;> rfl
    have h1 : Tendsto (fun t => point 0 (w * Real.exp (-t)) 0) atTop (𝓝 (e (G.saddle z))) :=
      (hc.tendsto' 0 _ hp).comp (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul w)
    have h2 := (e.continuousAt_symm (e.map_source hze)).tendsto.comp h1
    rw [e.left_inv hze] at h2
    exact h2.congr' ((eventually_ge_atTop 0).mono fun t ht => (hflow t ht).symm)
  have hfwd : ∀ t ≥ (0 : ℝ), 0 < P.height (θ t x) := fun t ht =>
    (G.chart_sheet z _ (hread t ht).1).1
  have hno : ∀ z', x ∉ unstableIn P.height G.field (G.saddle z') := fun z' hz' => by
    have hq := G.no_connection z' z x ⟨hz', mem_stableIn_of_flow hθ hfwd hlim⟩ hx1
    have hfix := fun t => hθ.eq_self_of_field_eq_zero G.contMDiff_field (G.saddle_mem z').2.2 t
    rw [← hq] at hfix
    simp only [hfix] at hlim
    have hxz : x = G.saddle z := tendsto_nhds_unique tendsto_const_nhds hlim
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hxs.2
    simp only [hxz, e, he0, point_one] at h2
    exact hw0 h2.symm
  obtain ⟨T, hT, hT0, hT1, hTs, hafter⟩ := G.exists_rim_backward hφ hs hθ hxh hx1 hno
  have hback : ∀ t, θ t (θ T x) = θ (t + T) x := fun t => (hθ.map_add t T x).symm
  refine ⟨θ T x, ⟨⟨hT0, hT1⟩, hTs, fun t ht => ?_, ?_⟩, ?_⟩
  · rw [hback]
    rcases le_total 0 (t + T) with h | h
    · exact hfwd _ h
    · exact hafter _ ⟨by linarith, h⟩
  · simp only [hback]
    exact hlim.comp (tendsto_atTop_add_const_right _ T tendsto_id)
  · filter_upwards [eventually_ge_atTop (-T)] with t ht
    obtain ⟨h1, h2⟩ := hread (t + T) (by linarith)
    rw [hback, h2, point_zero, point_one]
    refine ⟨h1, rfl, mul_ne_zero hw0 (Real.exp_pos _).ne', ?_⟩
    rw [← hwσ]
    exact decide_eq_decide.2 (mul_pos_iff_of_pos_right (Real.exp_pos _))

end Canon.Sutured.SheetFlow

end
