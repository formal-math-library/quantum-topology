/-
Discs near a given disc as sections of its chart family.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Canon.Lemmas.FloerAnalysis.GLUB.SectionEnds
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep

/-!
# Discs near a disc as sections

In a chart family along a disc `u` every disc close to `u` in the compact-open topology that is
smooth up to the boundary and converges exponentially at the ends is a section; the values of
these sections converge uniformly to those of the section of `u`, and conversely uniform
convergence of sections is convergence of discs.  The chart family does not depend on the time at
the ends, which turns the statement near the ends into one about a compact set.

## Main results

* `FloerAnalysis.TR.eventually_exists_section`: nearby discs are sections.
* `FloerAnalysis.TR.eventually_norm_repBounded_sub_le`: their values converge uniformly.
* `FloerAnalysis.TR.tendsto_of_tendsto_repBounded`: the converse.
* `FloerAnalysis.TR.IsSectionOf.disc_unique`: a section determines the disc.
-/

open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction unitInterval
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip realVectors IsWhitneyDisk)

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
variable {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ}

namespace IsDiscChart

/-- Beyond `R` the inverse chart does not depend on the time. -/
theorem inverse_static_pos (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {s t t' : ℝ} {z : X}
    (hz : ((s, t), z) ∈ W) (ht : R < t) (ht' : R < t') :
    ((s, t'), z) ∈ W ∧ Ψ ((s, t'), z) = Ψ ((s, t), z) := by
  obtain ⟨hV, hΦ⟩ := h.right_inv _ hz
  obtain ⟨hV', hΦ'⟩ := h.static_pos ((s, t), Ψ ((s, t), z)) t' hV ht ht'
  have key := h.left_inv _ hV'
  rwa [← hΦ', hΦ] at key

/-- Below `-R` the inverse chart does not depend on the time. -/
theorem inverse_static_neg (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {s t t' : ℝ} {z : X}
    (hz : ((s, t), z) ∈ W) (ht : t < -R) (ht' : t' < -R) :
    ((s, t'), z) ∈ W ∧ Ψ ((s, t'), z) = Ψ ((s, t), z) := by
  obtain ⟨hV, hΦ⟩ := h.right_inv _ hz
  obtain ⟨hV', hΦ'⟩ := h.static_neg ((s, t), Ψ ((s, t), z)) t' hV ht ht'
  have key := h.left_inv _ hV'
  rwa [← hΦ', hΦ] at key

/-- The zero section lies in the domain. -/
theorem zero_mem (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (t : ℝ) : ((s, t), (0 : Fin d → ℂ)) ∈ V :=
  h.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self h.radius_pos⟩

/-- The inverse chart at the upper limit. -/
theorem inverse_top (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : R < t) : ((s, t), y) ∈ W ∧ Ψ ((s, t), y) = 0 := by
  have key := h.left_inv _ (h.zero_mem hs t)
  rwa [h.zero_pos _ (h.zero_mem hs t) ht] at key

/-- The inverse chart at the lower limit. -/
theorem inverse_bottom (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t < -R) : ((s, t), x) ∈ W ∧ Ψ ((s, t), x) = 0 := by
  have key := h.left_inv _ (h.zero_mem hs t)
  rwa [h.zero_neg _ (h.zero_mem hs t) ht] at key

/-- Near a point `c` that is the zero section on a segment of constant time the inverse chart is
defined and small, uniformly along the segment. -/
theorem eventually_inverse_small (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {t₀ : ℝ} {c : X}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ((s, t₀), c) ∈ W ∧ Ψ ((s, t₀), c) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 c, ∀ s ∈ Icc (0 : ℝ) 1, ((s, t₀), z) ∈ W ∧ ‖Ψ ((s, t₀), z)‖ < ε := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have hm : Continuous fun w : X × ℝ => ((w.2, t₀), w.1) := by fun_prop
  have hopen : IsOpen (W ∩ Ψ ⁻¹' ball 0 ε) :=
    h.contMDiffOn_inverse.continuousOn.isOpen_inter_preimage h.isOpen_target isOpen_ball
  have hmem : ((s, t₀), c) ∈ W ∩ Ψ ⁻¹' ball 0 ε :=
    ⟨(hc s hs).1, by rw [mem_preimage, (hc s hs).2]; exact mem_ball_self hε⟩
  filter_upwards [(hm.tendsto (c, s)).eventually (hopen.mem_nhds hmem)] with w hw
  exact ⟨hw.1, mem_ball_zero_iff.1 hw.2⟩

end IsDiscChart

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : C(closedBall (0 : ℂ) 1, X)}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The values of a section of the chart lie in the ball over the strip. -/
theorem IsSectionOf.mem_ball {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ v) (q : ℝ × ℝ) :
    CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ :=
  let ⟨_, hr, hle⟩ := hξ.1
  mem_ball_zero_iff.2 ((hle q).trans_lt hr)

/-- A section is read off from its disc by the inverse chart. -/
theorem IsSectionOf.eq_inverse (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ v) {q : ℝ × ℝ} (hq : q ∈ strip) :
    (q, stripForm v q) ∈ W ∧ Ψ (q, stripForm v q) = CR.rep ξ q := by
  rw [hξ.2 q hq]
  exact h.left_inv (q, CR.rep ξ q) (h.subset_source (mk_mem_prod hq (hξ.mem_ball q)))

/-- **The tube.**  Near `u` the coordinates of all discs are defined along the whole strip and
uniformly close to those of `u`. -/
theorem eventually_forall_inverse_close (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hu : IsWhitneyDisk Tα Tβ x y u) {ξ₀ : StripSections d p}
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 u, ∀ q ∈ strip,
      (q, stripForm v q) ∈ W ∧ ‖Ψ (q, stripForm v q) - CR.rep ξ₀ q‖ ≤ ε := by
  obtain ⟨T₀, hT₀⟩ := exists_norm_rep_le_of_large hp hp' ξ₀ (half_pos hε)
  have hy : u StripPath.topPoint = y := hu.2.1 _ rfl
  have hx : u StripPath.bottomPoint = x := hu.1 _ rfl
  obtain ⟨N, hN, hNopen, hyN⟩ := eventually_nhds_iff.1 (h.eventually_inverse_small (t₀ := R + 1)
    (fun s hs => h.inverse_top hs (by linarith)) (half_pos hε))
  obtain ⟨M, hM, hMopen, hxM⟩ := eventually_nhds_iff.1 (h.eventually_inverse_small
    (t₀ := -(R + 1)) (fun s hs => h.inverse_bottom hs (by linarith)) (half_pos hε))
  obtain ⟨K₁, hK₁, hK₁c, hK₁N⟩ := exists_mem_nhds_isCompact_mapsTo (f := u) u.continuous
    (hNopen.mem_nhds (hy ▸ hyN) : N ∈ 𝓝 (u StripPath.topPoint))
  obtain ⟨K₂, hK₂, hK₂c, hK₂M⟩ := exists_mem_nhds_isCompact_mapsTo (f := u) u.continuous
    (hMopen.mem_nhds (hx ▸ hxM) : M ∈ 𝓝 (u StripPath.bottomPoint))
  obtain ⟨T₁, hT₁⟩ := StripPath.exists_forall_mem_top hK₁
  obtain ⟨T₂, hT₂⟩ := StripPath.exists_forall_mem_bottom hK₂
  set T := max (max T₁ (-T₂)) (max |T₀| (R + 1)) with hT
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTT₂ : -T₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTT₀ : T₀ ≤ T := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hTR : R + 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  -- the middle
  have hmid : ∀ᶠ v : C(closedBall (0 : ℂ) 1, X) in 𝓝 u, ∀ a ∈ Icc (-T) T ×ˢ (univ : Set I),
      (((a.2 : ℝ), a.1), v (StripPath.stripPoint a)) ∈ W ∧
        ‖Ψ (((a.2 : ℝ), a.1), v (StripPath.stripPoint a)) - CR.rep ξ₀ ((a.2 : ℝ), a.1)‖ ≤ ε := by
    refine (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
      fun a _ => ?_
    have hq : ∀ b : ℝ × I, ((b.2 : ℝ), b.1) ∈ strip := fun b => ⟨b.2.2, mem_univ _⟩
    have hua : stripForm u ((a.2 : ℝ), a.1) = u (StripPath.stripPoint a) :=
      ((StripPath.stripArc_eq_stripForm u a.1 a.2).symm).trans (StripPath.stripArc_apply u _ _)
    obtain ⟨haW, haΨ⟩ := hξ₀.eq_inverse h (hq a)
    rw [hua] at haW haΨ
    have hm : Continuous fun w : C(closedBall (0 : ℂ) 1, X) × ℝ × I =>
        (((w.2.2 : ℝ), w.2.1), w.1 (StripPath.stripPoint w.2)) :=
      (by fun_prop : Continuous fun w : C(closedBall (0 : ℂ) 1, X) × ℝ × I =>
        ((w.2.2 : ℝ), w.2.1)).prodMk
        (continuous_eval.comp (continuous_fst.prodMk
          (StripPath.stripPoint.continuous.comp continuous_snd)))
    have hξc : Continuous fun b : ℝ × I => CR.rep ξ₀ ((b.2 : ℝ), b.1) :=
      (CR.continuousOn_rep ξ₀).comp_continuous (by fun_prop) hq
    have hΨc : ContinuousAt (fun w : C(closedBall (0 : ℂ) 1, X) × ℝ × I =>
        ‖Ψ (((w.2.2 : ℝ), w.2.1), w.1 (StripPath.stripPoint w.2)) -
          CR.rep ξ₀ ((w.2.2 : ℝ), w.2.1)‖) (u, a) :=
      ((((h.contMDiffOn_inverse.continuousOn.continuousAt
        (h.isOpen_target.mem_nhds haW))).comp_of_eq hm.continuousAt rfl).sub
        (hξc.comp continuous_snd).continuousAt).norm
    have hlt : ‖Ψ (((a.2 : ℝ), a.1), u (StripPath.stripPoint a)) -
        CR.rep ξ₀ ((a.2 : ℝ), a.1)‖ < ε := by rwa [haΨ, sub_self, norm_zero]
    filter_upwards [(hm.tendsto (u, a)).eventually (h.isOpen_target.mem_nhds haW),
      hΨc.eventually_lt continuousAt_const hlt] with w hw hw' using ⟨hw, hw'.le⟩
  filter_upwards [hmid, ContinuousMap.eventually_mapsTo hK₁c hNopen hK₁N,
    ContinuousMap.eventually_mapsTo hK₂c hMopen hK₂M] with v hv hv₁ hv₂
  rintro ⟨s, t⟩ hq
  set a : ℝ × I := (t, ⟨s, hq.1⟩)
  have hva : stripForm v (s, t) = v (StripPath.stripPoint a) :=
    ((StripPath.stripArc_eq_stripForm v t ⟨s, hq.1⟩).symm).trans (StripPath.stripArc_apply v _ _)
  rw [hva]
  rcases lt_or_ge T t with hTt | htT
  · obtain ⟨hW₁, hlt⟩ := hN _ (hv₁ (hT₁ a (by linarith : T₁ ≤ t))) s hq.1
    obtain ⟨hW, heq⟩ := h.inverse_static_pos (t' := t) hW₁ (by linarith) (by linarith)
    refine ⟨hW, heq ▸ (norm_sub_le _ _).trans ?_⟩
    have hsmall := hT₀ (s, t) hq (by linarith [le_abs_self t] : T₀ ≤ |t|)
    linarith
  rcases lt_or_ge t (-T) with htT' | hTt'
  · obtain ⟨hW₁, hlt⟩ := hM _ (hv₂ (hT₂ a (by linarith : t ≤ T₂))) s hq.1
    obtain ⟨hW, heq⟩ := h.inverse_static_neg (t' := t) hW₁ (by linarith) (by linarith)
    refine ⟨hW, heq ▸ (norm_sub_le _ _).trans ?_⟩
    have hsmall := hT₀ (s, t) hq (by linarith [neg_le_abs t] : T₀ ≤ |t|)
    linarith
  exact hv a ⟨⟨hTt', htT⟩, mem_univ _⟩

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A disc is determined by its section. -/
theorem IsSectionOf.disc_unique {ξ : StripSections d p} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hv : IsWhitneyDisk Tα Tβ x y v) (hξu : IsSectionOf Φ ρ ξ u) (hξv : IsSectionOf Φ ρ ξ v) :
    u = v :=
  GLUB.eq_of_stripForm_eq hu hv fun q hq => (hξu.2 q hq).trans (hξv.2 q hq).symm

/-- **Uniform convergence.**  The values of the sections of discs near `u` are uniformly close to
those of the section of `u`. -/
theorem eventually_norm_repBounded_sub_le (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hu : IsWhitneyDisk Tα Tβ x y u) {ξ₀ : StripSections d p}
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 u, ∀ ξ : StripSections d p, IsSectionOf Φ ρ ξ v →
      ‖repBounded hp hp' ξ - repBounded hp hp' ξ₀‖ ≤ ε := by
  filter_upwards [eventually_forall_inverse_close h hp hp' hu hξ₀ hε] with v hv ξ hξ
  refine (BoundedContinuousFunction.norm_le hε.le).2 fun q => ?_
  simpa [(hξ.eq_inverse h q.2).2] using (hv q q.2).2

/-- Far out at an end `e`, where the chart does not depend on the time, either the strip misses
the compact set `K` or small vectors are mapped into `U`. -/
theorem IsDiscChart.exists_end_mem (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {K : Set (closedBall (0 : ℂ) 1)} (hK : IsCompact K) {U : Set X} (hU : IsOpen U)
    (hKU : MapsTo u K U) {L : Filter ℝ} {e : closedBall (0 : ℂ) 1} {t₀ : ℝ}
    (hnear : ∀ W' ∈ 𝓝 e, ∀ᶠ t in L, ∀ s : I, StripPath.stripPoint (t, s) ∈ W')
    (hval : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → Φ ((s, t₀), 0) = u e)
    (hstat : ∀ᶠ t in L, ∀ (s : ℝ) (z : Fin d → ℂ),
      ((s, t₀), z) ∈ V → ((s, t), z) ∈ V ∧ Φ ((s, t), z) = Φ ((s, t₀), z)) :
    ∃ δ > 0, ∀ᶠ t in L, ∀ s : I, StripPath.stripPoint (t, s) ∈ K →
      ∀ z : Fin d → ℂ, ‖z‖ < δ → Φ (((s : ℝ), t), z) ∈ U := by
  have hopen : IsOpen (V ∩ Φ ⁻¹' U) :=
    h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source hU
  by_cases he : e ∈ K
  · have hev : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), ∀ s ∈ Icc (0 : ℝ) 1,
        ((s, t₀), z) ∈ V ∩ Φ ⁻¹' U := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have hm : Continuous fun a : (Fin d → ℂ) × ℝ => ((a.2, t₀), a.1) := by fun_prop
      exact (hm.tendsto (0, s)).eventually (hopen.mem_nhds
        ⟨h.zero_mem hs t₀, by rw [mem_preimage, hval s hs]; exact hKU he⟩)
    obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, hstat.mono fun t ht s _ z hz => ?_⟩
    obtain ⟨hzV, hzU⟩ := hδU (y := z) (by rwa [dist_zero_right]) (s : ℝ) s.2
    rw [(ht _ z hzV).2]
    exact hzU
  · exact ⟨1, one_pos, (hnear _ (hK.isClosed.isOpen_compl.mem_nhds he)).mono
      fun t ht s hs => absurd hs (ht s)⟩

/-- **The converse.**  Discs whose sections converge uniformly converge. -/
theorem tendsto_of_tendsto_repBounded (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hu : IsWhitneyDisk Tα Tβ x y u) {ξ₀ : StripSections d p}
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u) {ι : Type*} {l : Filter ι}
    {w : ι → C(closedBall (0 : ℂ) 1, X)} {ξ : ι → StripSections d p}
    (hw : ∀ᶠ i in l, IsWhitneyDisk Tα Tβ x y (w i) ∧ IsSectionOf Φ ρ (ξ i) (w i))
    (hlim : Tendsto (fun i => repBounded hp hp' (ξ i)) l (𝓝 (repBounded hp hp' ξ₀))) :
    Tendsto w l (𝓝 u) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U hU hKU => ?_
  have hopen : IsOpen (V ∩ Φ ⁻¹' U) :=
    h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source hU
  obtain ⟨δ₁, hδ₁, hup⟩ := h.exists_end_mem hK hU hKU (L := atTop)
    (e := StripPath.topPoint) (t₀ := R + 1)
    (fun W' hW' => by
      obtain ⟨T, hT⟩ := StripPath.exists_forall_mem_top hW'
      exact (eventually_ge_atTop T).mono fun t ht s => hT (t, s) ht)
    (fun s hs => by rw [h.zero_pos _ (h.zero_mem hs _) (by linarith), hu.2.1 _ rfl])
    (by
      refine (eventually_gt_atTop R).mono fun t ht s z hz => ?_
      obtain ⟨h₁, h₂⟩ := h.static_pos ((s, R + 1), z) t hz (by linarith) ht
      exact ⟨h₁, h₂.symm⟩)
  obtain ⟨δ₂, hδ₂, hdown⟩ := h.exists_end_mem hK hU hKU (L := atBot)
    (e := StripPath.bottomPoint) (t₀ := -(R + 1))
    (fun W' hW' => by
      obtain ⟨T, hT⟩ := StripPath.exists_forall_mem_bottom hW'
      exact (eventually_le_atBot T).mono fun t ht s => hT (t, s) ht)
    (fun s hs => by rw [h.zero_neg _ (h.zero_mem hs _) (by linarith), hu.1 _ rfl])
    (by
      refine (eventually_lt_atBot (-R)).mono fun t ht s z hz => ?_
      obtain ⟨h₁, h₂⟩ := h.static_neg ((s, -(R + 1)), z) t hz (by linarith) ht
      exact ⟨h₁, h₂.symm⟩)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hup
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 hdown
  obtain ⟨T₀, hT₀⟩ := exists_norm_rep_le_of_large hp hp' ξ₀
    (half_pos (lt_min hδ₁ hδ₂))
  set T := max (max T₁ (-T₂)) |T₀|
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTT₂ : -T₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTT₀ : T₀ ≤ T := (le_abs_self _).trans (le_max_right _ _)
  -- the middle
  have hq : ∀ b : ℝ × I, ((b.2 : ℝ), b.1) ∈ strip := fun b => ⟨b.2.2, mem_univ _⟩
  have hmid : ∀ᶠ g : strip →ᵇ (Fin d → ℂ) in 𝓝 (repBounded hp hp' ξ₀),
      ∀ a ∈ (Icc (-T) T ×ˢ (univ : Set I)) ∩ StripPath.stripPoint ⁻¹' K,
        Φ (((a.2 : ℝ), a.1), g ⟨_, hq a⟩) ∈ U := by
    refine ((isCompact_Icc.prod isCompact_univ).inter_right
      (hK.isClosed.preimage StripPath.stripPoint.continuous)).eventually_forall_of_forall_eventually
      fun a ha => ?_
    have hm : Continuous fun g : (strip →ᵇ (Fin d → ℂ)) × ℝ × I =>
        (((g.2.2 : ℝ), g.2.1), g.1 ⟨_, hq g.2⟩) :=
      (by fun_prop : Continuous fun g : (strip →ᵇ (Fin d → ℂ)) × ℝ × I =>
        ((g.2.2 : ℝ), g.2.1)).prodMk
        (continuous_eval.comp (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)))
    have hua : u (StripPath.stripPoint a) = Φ (((a.2 : ℝ), a.1), CR.rep ξ₀ ((a.2 : ℝ), a.1)) :=
      ((StripPath.stripArc_apply u a.1 a.2).symm.trans
        (StripPath.stripArc_eq_stripForm u _ _)).trans (hξ₀.2 _ (hq a))
    have hmem : (((a.2 : ℝ), a.1), repBounded hp hp' ξ₀ ⟨_, hq a⟩) ∈ V ∩ Φ ⁻¹' U := by
      rw [repBounded_apply]
      refine ⟨h.subset_source (mk_mem_prod (hq a) (hξ₀.mem_ball _)), ?_⟩
      rw [mem_preimage, ← hua]
      exact hKU ha.2
    filter_upwards [(hm.tendsto (repBounded hp hp' ξ₀, a)).eventually (hopen.mem_nhds hmem)]
      with g hg using hg.2
  filter_upwards [hw, hlim.eventually hmid,
    hlim.eventually (Metric.ball_mem_nhds _ (half_pos (lt_min hδ₁ hδ₂)))]
    with i hi hi₁ hi₂ z hz
  rcases StripPath.eq_or_mem_range z with rfl | rfl | ⟨⟨t, s⟩, rfl⟩
  · rw [hi.1.1 _ rfl, ← hu.1 StripPath.bottomPoint rfl]
    exact hKU hz
  · rw [hi.1.2.1 _ rfl, ← hu.2.1 StripPath.topPoint rfl]
    exact hKU hz
  rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm, hi.2.2 _ (hq (t, s))]
  have hsmall : T₀ ≤ |t| → ‖CR.rep (ξ i) ((s : ℝ), t)‖ < min δ₁ δ₂ := fun ht => by
    have h₁ := hT₀ _ (hq (t, s)) ht
    have h₂ := (BoundedContinuousFunction.dist_coe_le_dist
      (⟨_, hq (t, s)⟩ : strip)).trans_lt hi₂
    rw [repBounded_apply, repBounded_apply, dist_eq_norm] at h₂
    have h₃ := norm_le_norm_add_norm_sub' (CR.rep (ξ i) ((s : ℝ), t)) (CR.rep ξ₀ ((s : ℝ), t))
    linarith
  rcases lt_or_ge T t with hTt | htT
  · exact hT₁ t (by linarith) s hz _
      ((hsmall (by linarith [le_abs_self t])).trans_le (min_le_left _ _))
  rcases lt_or_ge t (-T) with htT' | hTt'
  · exact hT₂ t (by linarith) s hz _
      ((hsmall (by linarith [neg_le_abs t])).trans_le (min_le_right _ _))
  exact hi₁ (t, s) ⟨⟨⟨hTt', htT⟩, mem_univ _⟩, hz⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Smoothness up to the boundary gives smoothness of the strip form on the closed strip. -/
theorem contMDiffOn_stripForm_of_smooth (hv : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm v) strip := by
  rw [show stripForm v = HeegaardFloer.diskExtension v ∘
      HeegaardFloer.stripMap ∘ Complex.equivRealProdCLM.symm
    from funext (StripDisc.stripForm_eq v)]
  have hre : ∀ q ∈ strip, (Complex.equivRealProdCLM.symm q).re ∈ Icc (0 : ℝ) 1 := fun q hq => by
    rw [StripDisc.re_equivRealProdCLM_symm]; exact hq.1
  refine hv.comp (fun q hq => ?_) fun q hq => ?_
  · refine (ContDiffAt.contDiffWithinAt ?_).contMDiffWithinAt
    exact (StripDisc.contDiffAt_stripMap (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
      (hre q hq).1 (hre q hq).2)).comp q Complex.equivRealProdCLM.symm.contDiff.contDiffAt
  · refine ⟨StripDisc.stripMap_mem_closedBall (hre q hq), ?_⟩
    simp only [Function.comp_apply, mem_insert_iff, mem_singleton_iff, not_or]
    let a : ℝ × I := ((Complex.equivRealProdCLM.symm q).im, ⟨_, hre q hq⟩)
    have ha : HeegaardFloer.stripMap (Complex.equivRealProdCLM.symm q) =
        StripPath.stripPoint a := by
      rw [StripPath.coe_stripPoint]
      exact congrArg HeegaardFloer.stripMap (Complex.ext (StripPath.re_stripPair a).symm
        (StripPath.im_stripPair a).symm)
    rw [ha]
    exact ⟨fun h => StripPath.stripPoint_ne_topPoint a (Subtype.ext h),
      fun h => StripPath.stripPoint_ne_bottomPoint a (Subtype.ext h)⟩

/-- The coordinates of an exponentially converging end, read at a fixed time, decay with their
derivative on a half strip as far out as desired. -/
theorem exists_coordinates_decay (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {f : ℝ × ℝ → X} {c : X}
    (hf : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) f c)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f strip) {t₀ : ℝ}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ((s, t₀), c) ∈ W ∧ Ψ ((s, t₀), c) = 0) (R₀ : ℝ) :
    ∃ R' C δ : ℝ, R₀ ≤ R' ∧ 0 < δ ∧ ∀ q ∈ halfStrip R', ((q.1, t₀), f q) ∈ W ∧
      ‖Ψ ((q.1, t₀), f q)‖ ≤ C * Real.exp (-δ * q.2) ∧
      ‖fderivWithin ℝ (fun q => Ψ ((q.1, t₀), f q)) (halfStrip R') q‖ ≤
        C * Real.exp (-δ * q.2) := by
  have hW' : IsOpen ((fun a : ℝ × X => ((a.1, t₀), a.2)) ⁻¹' W) :=
    h.isOpen_target.preimage (by fun_prop)
  have hΨ' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : ℝ × X => Ψ ((a.1, t₀), a.2)) ((fun a : ℝ × X => ((a.1, t₀), a.2)) ⁻¹' W) :=
    h.contMDiffOn_inverse.comp
      ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd).contMDiffOn fun a ha => ha
  obtain ⟨R₁, C, δ, hδ, hdec⟩ := GLUB.exists_end_decay hf hW' hΨ' (fun s hs => (hc s hs).1)
    fun s hs => (hc s hs).2
  have hsub : halfStrip (max R₀ R₁) ⊆ halfStrip R₁ := fun q hq =>
    ⟨hq.1, (le_max_right R₀ R₁).trans hq.2⟩
  refine ⟨max R₀ R₁, C, δ, le_max_left _ _, hδ, fun q hq => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hdec q (hsub hq)
  refine ⟨h₁, h₂, ?_⟩
  have hd : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => Ψ ((q.1, t₀), f q)) (halfStrip R₁) :=
    h.contMDiffOn_inverse.comp
      ((contDiff_fst.prodMk contDiff_const).contMDiff.contMDiffOn.prodMk
        (hsm.mono fun a ha => ⟨ha.1, mem_univ _⟩)) fun a ha => (hdec a ha).1
  rw [fderivWithin_subset hsub (uniqueDiffOn_halfStrip _ q hq)
    ((contMDiffOn_iff_contDiffOn.1 hd).differentiableOn (by simp) q (hsub hq))]
  exact h₃

/-- **Nearby discs are sections.** -/
theorem eventually_exists_section (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hu : IsWhitneyDisk Tα Tβ x y u) {ξ₀ : StripSections d p}
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u) :
    ∀ᶠ v in 𝓝 u, IsWhitneyDisk Tα Tβ x y v → IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v →
      HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v x y →
      ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ v ∧
        ∀ q ∈ strip, CR.rep ξ q = Ψ (q, stripForm v q) := by
  obtain ⟨r, hr, hle⟩ := hξ₀.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hle 0)
  filter_upwards [eventually_forall_inverse_close h hp hp' hu hξ₀
    (ε := (ρ - r) / 2) (by linarith)] with v hv hW hsm hends
  set f : ℝ × ℝ → Fin d → ℂ := fun q => Ψ (q, stripForm v q) with hf
  have hfle : ∀ q ∈ strip, ‖f q‖ ≤ (ρ + r) / 2 := fun q hq => by
    have h₁ := (hv q hq).2
    have h₂ := hle q
    have h₃ := norm_le_norm_add_norm_sub' (f q) (CR.rep ξ₀ q)
    linarith
  have hball : ∀ q ∈ strip, f q ∈ ball (0 : Fin d → ℂ) ρ := fun q hq =>
    mem_ball_zero_iff.2 ((hfle q hq).trans_lt (by linarith))
  have hΦf : ∀ q ∈ strip, stripForm v q = Φ (q, f q) := fun q hq =>
    ((h.right_inv _ (hv q hq).1).2).symm
  have hsv := contMDiffOn_stripForm_of_smooth hsm
  have hfd : ContDiffOn ℝ ∞ f strip := contMDiffOn_iff_contDiffOn.1
    (h.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hsv) fun q hq => (hv q hq).1)
  have hneg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => stripForm v (q.1, -q.2)) strip :=
    hsv.comp (contDiff_fst.prodMk contDiff_snd.neg).contMDiff.contMDiffOn
      fun q hq => ⟨hq.1, mem_univ _⟩
  obtain ⟨R₁, C₁, δ₁, hR₁, hδ₁, h₁⟩ := exists_coordinates_decay h hends.2 hsv (t₀ := R + 1)
    (fun s hs => h.inverse_top hs (by linarith)) (R + 1)
  obtain ⟨R₂, C₂, δ₂, hR₂, hδ₂, h₂⟩ := exists_coordinates_decay h hends.1 hneg
    (t₀ := -(R + 1)) (fun s hs => h.inverse_bottom hs (by linarith)) (R + 1)
  have hdec : GLUB.HasDecayingJet f :=
    GLUB.hasDecayingJet_of_ends (hfd.of_le (by exact_mod_cast le_top)) hδ₁ hδ₂
      (ζ₁ := fun q => Ψ ((q.1, R + 1), stripForm v q))
      (ζ₂ := fun q => Ψ ((q.1, -(R + 1)), stripForm v (q.1, -q.2)))
      (fun q hq => (h.inverse_static_pos (t' := q.2) (h₁ q hq).1 (by linarith)
        (by linarith [show R₁ ≤ q.2 from hq.2])).2)
      (fun q hq => (h.inverse_static_neg (t' := -q.2) (h₂ q hq).1 (by linarith)
        (by linarith [show R₂ ≤ q.2 from hq.2])).2)
      (fun q hq => (h₁ q hq).2) fun q hq => (h₂ q hq).2
  have hedge : ∀ t : ℝ, f (0, t) ∈ CR.realSubspace d ∧ f (1, t) ∈ CR.realSubspace d := fun t => by
    have h0 : ((0 : ℝ), t) ∈ strip := ⟨by simp, mem_univ _⟩
    have h1 : ((1 : ℝ), t) ∈ strip := ⟨by simp, mem_univ _⟩
    exact ⟨(h.edge_zero t _ (hball _ h0)).1 (hΦf _ h0 ▸ StripDisc.stripForm_mem_of_zero hW t),
      (h.edge_one t _ (hball _ h1)).1 (hΦf _ h1 ▸ StripDisc.stripForm_mem_of_one hW t)⟩
  obtain ⟨η, hη⟩ := GLUB.exists_section_of_hasDecayingJet (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hdec hedge
  have hrep : EqOn (CR.rep η) f strip :=
    CR.rep_eqOn η hfd.continuousOn (hη.mono fun q hq => congrArg Prod.fst hq)
  refine ⟨η, ⟨⟨(ρ + r) / 2, by linarith, fun q => ?_⟩, fun q hq => ?_⟩, hrep⟩
  · by_cases hq : q ∈ strip
    · rw [hrep hq]
      exact hfle q hq
    · rw [CR.rep_of_notMem η hq, norm_zero]
      linarith
  · rw [hrep hq]
    exact hΦf q hq

end FloerAnalysis.TR
