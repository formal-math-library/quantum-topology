/-
Lines from a boundary point of a convex set to a region with a transversal boundary.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Spike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lines from the boundary of a convex set to a region

A segment leads from a boundary point of a closed convex set `R` to a region, the set where a
function is at most `r`, which it enters transversally.  Then every line parallel and near to it
enters `R` once and the region once, at points that depend continuously on the line.

## Main result

* `EulerVect.exists_lines`
-/

open Set Filter Topology

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near a line which leads from a boundary point of a closed convex set `R` into its interior, and
there enters transversally the region where a function is at most `r`, the lines parallel to it
enter `R` and the region once. -/
theorem exists_lines {R : Set E} (hRc : Convex ℝ R) (hR : IsClosed R) {p w : E} {ℓ : E →L[ℝ] ℝ}
    (hp : ∀ s < (0 : ℝ), p + s • w ∉ R) {T : ℝ} (hT : 0 < T)
    (hpT : p + T • w ∈ interior R) {G : E → ℝ} {r : ℝ} {Z : Set E}
    (hG : ∀ᶠ x in 𝓝 (p + T • w), x ∈ Z ↔ G x ≤ r) (hGd : ContDiffAt ℝ 1 G (p + T • w))
    (hGT : G (p + T • w) = r) (hGw : fderiv ℝ G (p + T • w) w < 0)
    (hZ : ∀ s ∈ Ico 0 T, ∀ᶠ x in 𝓝[R] (p + s • w), x ∉ Z) {N : Set E}
    (hN : ∀ s ∈ Icc 0 T, N ∈ 𝓝[R] (p + s • w)) {π : E → E}
    (hπ : ∀ x, π x = x - p - ℓ (x - p) • w) :
    ∃ ρ > 0, ∃ b > 0, ∃ β τ : E → ℝ, ContinuousOn β {v | ‖v‖ ≤ ρ} ∧
      ContinuousOn τ {v | ‖v‖ ≤ ρ} ∧ (∀ v, ‖v‖ ≤ ρ → -1 ≤ β v ∧ β v ≤ τ v ∧ τ v < b) ∧
      (∀ x, ‖π x‖ ≤ ρ → ℓ (x - p) ≤ b → (x ∈ R ↔ β (π x) ≤ ℓ (x - p))) ∧
      ∀ x ∈ R, ‖π x‖ ≤ ρ → ℓ (x - p) ≤ b → x ∈ N ∧ (x ∈ Z ↔ τ (π x) ≤ ℓ (x - p)) := by
  -- a ball about the point of entrance
  have hder : ∀ᶠ x in 𝓝 (p + T • w), DifferentiableAt ℝ G x ∧ fderiv ℝ G x w < 0 := by
    have h1 : ContinuousAt (fun x => fderiv ℝ G x w) (p + T • w) :=
      (hGd.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
    filter_upwards [hGd.eventually (by simp), h1.eventually (gt_mem_nhds hGw)] with x h2 h3
    exact ⟨h2.differentiableAt (by simp), h3⟩
  have hNT : N ∈ 𝓝 (p + T • w) := by
    have := hN T ⟨hT.le, le_rfl⟩
    rwa [mem_interior_iff_mem_nhds.1 hpT |> nhdsWithin_eq_nhds.2] at this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((isOpen_interior.eventually_mem hpT).and (hG.and (hder.and hNT)))
  obtain ⟨η, hη, hηT, hηw⟩ : ∃ η > 0, η < T ∧ η * ‖w‖ < ε / 2 := by
    refine ⟨min (T / 2) (ε / (2 * (‖w‖ + 1)) / 2), by positivity,
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have h1 : min (T / 2) (ε / (2 * (‖w‖ + 1)) / 2) * ‖w‖ ≤ ε / (2 * (‖w‖ + 1)) / 2 * ‖w‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w)
    refine h1.trans_lt ?_
    rw [div_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg w]
  have hmem : ∀ v, ‖v‖ < ε / 2 → ∀ t ∈ Icc (T - η) (T + η),
      p + v + t • w ∈ Metric.ball (p + T • w) ε := fun v hv t ht => by
    rw [mem_ball_iff_norm]
    have h1 : p + v + t • w - (p + T • w) = v + (t - T) • w := by module
    have h2 : |t - T| ≤ η := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [h1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right h2 (norm_nonneg w)
    linarith
  have hanti : ∀ v, ‖v‖ < ε / 2 → StrictAntiOn (fun t : ℝ => G (p + v + t • w))
      (Icc (T - η) (T + η)) := fun v hv => by
    have h1 : ∀ t ∈ Icc (T - η) (T + η), HasDerivAt (fun t : ℝ => G (p + v + t • w))
        (fderiv ℝ G (p + v + t • w) w) t := fun t ht => by
      have h2 : HasDerivAt (fun t : ℝ => p + v + t • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add (p + v)
      exact (hball _ (hmem v hv t ht)).2.2.1.1.hasFDerivAt.comp_hasDerivAt t h2
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(h1 t (interior_subset ht)).deriv]
    exact (hball _ (hmem v hv t (interior_subset ht))).2.2.1.2
  have hw0 : ∀ t : ℝ, p + (0 : E) + t • w = p + t • w := fun t => by rw [add_zero]
  have hcont : ∀ z : E × ℝ, ContinuousAt (fun z : E × ℝ => p + z.1 + z.2 • w) z := fun z => by
    fun_prop
  have hε2 : ‖(0 : E)‖ < ε / 2 := by simpa using hε
  -- what holds near the segment
  have hseg : ∀ᶠ v in 𝓝 (0 : E), ∀ t ∈ Icc (-1 : ℝ) (T + η),
      (p + v + t • w ∈ R → p + v + t • w ∈ N) ∧
        (t < T - η → p + v + t • w ∈ R → p + v + t • w ∉ Z) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc := hcont (0, s)
    rw [ContinuousAt, hw0] at hc
    rcases lt_or_ge s 0 with h0 | h0
    · filter_upwards [hc.eventually (hR.isOpen_compl.mem_nhds (hp s h0))] with z hz
      exact ⟨fun h => absurd h hz, fun _ h => absurd h hz⟩
    rcases lt_or_ge s T with h1 | h1
    · filter_upwards [hc.eventually (eventually_nhdsWithin_iff.1 (hN s ⟨h0, h1.le⟩)),
        hc.eventually (eventually_nhdsWithin_iff.1 (hZ s ⟨h0, h1⟩))] with z hz hz'
      exact ⟨hz, fun _ => hz'⟩
    · have h2 : p + s • w ∈ Metric.ball (p + T • w) ε := by
        rw [← hw0 s]
        exact hmem 0 hε2 s ⟨by linarith, hs.2⟩
      have h3 : ∀ᶠ z : E × ℝ in 𝓝 (0, s), T - η < z.2 :=
        continuousAt_snd.eventually (lt_mem_nhds (show T - η < s by linarith))
      filter_upwards [hc.eventually (Metric.isOpen_ball.mem_nhds h2), h3] with z hz hz'
      exact ⟨fun _ => (hball _ hz).2.2.2, fun h => absurd h (not_lt.2 hz'.le)⟩
  have hout : ∀ᶠ v in 𝓝 (0 : E), p + v + (-1 : ℝ) • w ∉ R := by
    have hc : Tendsto (fun v : E => p + v + (-1 : ℝ) • w) (𝓝 0) (𝓝 (p + (-1 : ℝ) • w)) := by
      rw [← hw0 (-1)]
      exact Continuous.tendsto (by fun_prop) 0
    exact hc.eventually (hR.isOpen_compl.mem_nhds (hp (-1) (by norm_num)))
  have hGcont : ∀ z : E × ℝ, ‖z.1‖ < ε / 2 → z.2 ∈ Icc (T - η) (T + η) →
      ContinuousAt (fun z : E × ℝ => G (p + z.1 + z.2 • w)) z := fun z hz hz' =>
    ContinuousAt.comp (f := fun z : E × ℝ => p + z.1 + z.2 • w)
      (hball _ (hmem _ hz _ hz')).2.2.1.1.continuousAt (hcont z)
  have hGlast : ∀ᶠ v in 𝓝 (0 : E), G (p + v + (T + η) • w) < r := by
    have h1 : G (p + (0 : E) + (T + η) • w) < r := by
      have := hanti 0 hε2 ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
        (show T < T + η by linarith)
      simp only [hw0, hGT] at this
      rwa [hw0]
    exact ((Continuous.prodMk_left (T + η)).continuousAt.eventually
      ((hGcont (0, T + η) hε2 ⟨by linarith, le_rfl⟩).eventually (gt_mem_nhds h1)) :)
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.1 (hseg.and (hout.and hGlast))
  set ρ' := min ρ (ε / 2) with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hlast : ∀ v, ‖v‖ < ρ' → p + v + (T + η) • w ∈ interior R := fun v hv =>
    (hball _ (hmem v (hv.trans_le (min_le_right _ _)) _ ⟨by linarith, le_rfl⟩)).1
  obtain ⟨β, hβc, hβ⟩ := exists_crossing (U := {v : E | ‖v‖ < ρ'}) (a := -1) (b := T + η)
    (by linarith) (Z := {z : E × ℝ | p + z.1 + z.2 • w ∈ R})
    (fun v hv => show p + v + (T + η) • w ∈ R from interior_subset (hlast v hv))
    (fun v hv t ht h => (hcont (v, t)).eventually (hR.isOpen_compl.mem_nhds h))
    fun v hv t ht h t' ht' => by
      refine (hcont (v, t')).eventually (mem_interior_iff_mem_nhds.1 ?_)
      rcases ht'.2.eq_or_lt with h' | h'
      · rw [h']
        exact hlast v hv
      · have hd : T + η - t ≠ 0 := by linarith [ht'.1]
        refine hRc.openSegment_self_interior_subset_interior h (hlast v hv)
          ⟨(T + η - t') / (T + η - t), (t' - t) / (T + η - t),
            div_pos (by linarith) (by linarith [ht'.1]),
            div_pos (by linarith [ht'.1]) (by linarith [ht'.1]), by field_simp; ring, ?_⟩
        have h1 : (T + η - t') / (T + η - t) + (t' - t) / (T + η - t) = 1 := by field_simp; ring
        have h2 : (T + η - t') / (T + η - t) * t + (t' - t) / (T + η - t) * (T + η) = t' := by
          field_simp; ring
        linear_combination (norm := module) h1 • (p + v) + h2 • w
  have hZiff : ∀ z : E × ℝ, ‖z.1‖ < ε / 2 → z.2 ∈ Icc (T - η) (T + η) →
      ∀ᶠ z' in 𝓝 z, (p + z'.1 + z'.2 • w ∈ Z ↔ G (p + z'.1 + z'.2 • w) ≤ r) := fun z hz hz' => by
    filter_upwards [(hcont z).eventually (Metric.isOpen_ball.mem_nhds (hmem _ hz _ hz'))]
      with z' h using (hball _ h).2.1
  have hτmono : ∀ v ∈ {v : E | ‖v‖ < ρ'}, ∀ t ∈ Icc (T - η) (T + η), p + v + t • w ∈ Z →
      ∀ t' ∈ Ioc t (T + η), ∀ᶠ z in 𝓝 (v, t'), p + z.1 + z.2 • w ∈ Z := fun v hv t ht h t' ht' => by
    have hv' : ‖v‖ < ε / 2 := lt_of_lt_of_le hv (min_le_right _ _)
    have ht'' : t' ∈ Icc (T - η) (T + η) := ⟨ht.1.trans ht'.1.le, ht'.2⟩
    have h1 : G (p + v + t' • w) < r := (hanti v hv' ht ht'' ht'.1).trans_le
      ((hZiff (v, t) hv' ht).self_of_nhds.1 h)
    filter_upwards [(hGcont (v, t') hv' ht'').eventually (gt_mem_nhds h1),
      hZiff (v, t') hv' ht''] with z hz hz'
    exact hz'.2 (le_of_lt hz)
  have hτclosed : ∀ v ∈ {v : E | ‖v‖ < ρ'}, ∀ t ∈ Icc (T - η) (T + η), p + v + t • w ∉ Z →
      ∀ᶠ z in 𝓝 (v, t), p + z.1 + z.2 • w ∉ Z := fun v hv t ht h => by
    have hv' : ‖v‖ < ε / 2 := lt_of_lt_of_le hv (min_le_right _ _)
    have h1 : r < G (p + v + t • w) := not_le.1 fun h' =>
      h ((hZiff (v, t) hv' ht).self_of_nhds.2 h')
    filter_upwards [(hGcont (v, t) hv' ht).eventually (lt_mem_nhds h1),
      hZiff (v, t) hv' ht] with z hz hz' h'
    exact absurd (hz'.1 h') (not_le.2 hz)
  have hGlast' : ∀ v ∈ {v : E | ‖v‖ < ρ'}, p + v + (T + η) • w ∈ Z := fun v hv =>
    (hZiff (v, T + η) (lt_of_lt_of_le hv (min_le_right _ _)) ⟨by linarith, le_rfl⟩).self_of_nhds.2
      (hρball v (mem_ball_zero_iff.2 (lt_of_lt_of_le hv (min_le_left _ _)))).2.2.le
  obtain ⟨τ, hτc, hτ⟩ := exists_crossing (U := {v : E | ‖v‖ < ρ'}) (a := T - η) (b := T + η)
    (by linarith) (Z := {z : E × ℝ | p + z.1 + z.2 • w ∈ Z}) hGlast' hτclosed hτmono
  have hlt : ∀ {v : E}, ‖v‖ ≤ ρ' / 2 → ‖v‖ < ρ' := fun h => by linarith
  have hx : ∀ x, p + π x + ℓ (x - p) • w = x := fun x => by
    rw [hπ]
    abel
  have hR' : ∀ x, ‖π x‖ ≤ ρ' / 2 → ℓ (x - p) ≤ T + η → (x ∈ R ↔ β (π x) ≤ ℓ (x - p)) := by
    intro x h1 h2
    rcases le_or_gt (-1) (ℓ (x - p)) with h3 | h3
    · have := (hβ (π x) (hlt h1)).2 (ℓ (x - p)) ⟨h3, h2⟩
      rwa [mem_ofPred_eq, hx] at this
    · refine ⟨fun h => absurd ?_ (hρball (π x)
        (mem_ball_zero_iff.2 ((hlt h1).trans_le (min_le_left _ _)))).2.1, fun h => absurd
          ((hβ (π x) (hlt h1)).1.1.trans h) (not_le.2 h3)⟩
      have hd : T + η - ℓ (x - p) ≠ 0 := by linarith
      refine hRc.segment_subset h (interior_subset (hlast (π x) (hlt h1)))
        ⟨(T + η + 1) / (T + η - ℓ (x - p)), (-1 - ℓ (x - p)) / (T + η - ℓ (x - p)),
          div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
          by field_simp; ring, ?_⟩
      have h4 : (T + η + 1) / (T + η - ℓ (x - p)) + (-1 - ℓ (x - p)) / (T + η - ℓ (x - p)) = 1 := by
        field_simp; ring
      have h5 : (T + η + 1) / (T + η - ℓ (x - p)) * ℓ (x - p) +
          (-1 - ℓ (x - p)) / (T + η - ℓ (x - p)) * (T + η) = -1 := by
        field_simp; ring
      nth_rw 2 [← hx x]
      linear_combination (norm := module) h4 • (p + π x) + h5 • w
  refine ⟨ρ' / 2, half_pos hρ'0, T + η, by linarith, β, τ, hβc.mono fun v hv => hlt hv,
    hτc.mono fun v hv => hlt hv, fun v hv => ⟨(hβ v (hlt hv)).1.1, ?_, ?_⟩, hR',
    fun x hxR h1 h2 => ?_⟩
  · have h1 := (hτ v (hlt hv)).1
    have h2 : p + v + τ v • w ∈ R := interior_subset
      (hball _ (hmem v ((hlt hv).trans_le (min_le_right _ _)) _ h1)).1
    exact ((hβ v (hlt hv)).2 (τ v) ⟨by linarith [h1.1], h1.2⟩).1 h2
  · have hv' : ‖v‖ < ε / 2 := (hlt hv).trans_le (min_le_right _ _)
    have h1 : ∀ᶠ t in 𝓝 (T + η), G (p + v + t • w) < r :=
      (Continuous.prodMk_right v).continuousAt.eventually
        ((hGcont (v, T + η) hv' ⟨by linarith, le_rfl⟩).eventually (gt_mem_nhds
          (hρball v (mem_ball_zero_iff.2 ((hlt hv).trans_le (min_le_left _ _)))).2.2))
    obtain ⟨t, ht, ht'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (show T - η < T + η by linarith))).exists
    have ht'' : t ∈ Icc (T - η) (T + η) := ⟨ht'.1.le, ht'.2.le⟩
    exact (((hτ v (hlt hv)).2 t ht'').1 ((hZiff (v, t) hv' ht'').self_of_nhds.2 ht.le)).trans_lt
      ht'.2
  · have h3 := ((hβ _ (hlt h1)).1.1).trans ((hR' x h1 h2).1 hxR)
    have h4 := (hρball (π x) (mem_ball_zero_iff.2 ((hlt h1).trans_le (min_le_left _ _)))).1
      (ℓ (x - p)) ⟨h3, h2⟩
    rw [hx] at h4
    refine ⟨h4.1 hxR, ?_⟩
    rcases lt_or_ge (ℓ (x - p)) (T - η) with h5 | h5
    · exact ⟨fun h => absurd h (h4.2 h5 hxR), fun h =>
        absurd ((hτ _ (hlt h1)).1.1.trans h) (not_le.2 h5)⟩
    · have := (hτ _ (hlt h1)).2 (ℓ (x - p)) ⟨h5, h2⟩
      rwa [mem_ofPred_eq, hx] at this

end EulerVect
