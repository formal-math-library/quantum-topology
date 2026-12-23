/-
Lemmas only: surfaces near a curve with sheets, in normal form.
-/
import Canon.Lemmas.BareCurves.Node.CutInverse
import Canon.Lemmas.BareCurves.Node.NearSheets

/-!
# Surfaces near a curve with sheets, in normal form

Diffeomorphisms of the sheets that are the identity near their edges extend to the whole surface.
So a surface near a curve with sheets can be parametrised such that its sheets are graphs, like
those of the curve.

## Main results

* `BareCurves.HasSheets.exists_diffeomorph`: diffeomorphisms of the sheets are extended.
* `BareCurves.HasSheets.exists_normalised`: the normal form.
-/

open Filter Function Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {u : S → X} {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A map of the sheets to themselves that is the identity near their edges is extended by the
identity. -/
theorem HasSheets.exists_extension [T2Space S] (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {f : Fin n → ℂ → ℂ} (hf : ∀ k, ContDiffOn ℝ ∞ (f k) Ω)
    (hm : ∀ k, MapsTo (f k) Ω Ω) {s : ℝ} (hs : s < 2) (h0 : ∀ k, ∀ a ∈ Ω, s < ‖a‖ → f k a = a) :
    ∃ F : S → S, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ F ∧ (∀ k, ∀ a ∈ Ω, F (κ k a) = κ k (f k a)) ∧
      ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → p ≠ κ k a) → F p = p := by
  classical
  let F (p : S) : S := if hp : ∃ q : Fin n × ℂ, q.2 ∈ Ω ∧ κ q.1 q.2 = p then
    κ hp.choose.1 (f hp.choose.1 hp.choose.2) else p
  have hF1 (k) {a : ℂ} (ha : a ∈ Ω) : F (κ k a) = κ k (f k a) := by
    have hp : ∃ q : Fin n × ℂ, q.2 ∈ Ω ∧ κ q.1 q.2 = κ k a := ⟨(k, a), ha, rfl⟩
    obtain ⟨h1, h2⟩ := h.eq_and_eq hp.choose_spec.1 ha hp.choose_spec.2
    simp only [F, dif_pos hp, h1, h2]
  have hF2 : ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → p ≠ κ k a) → F p = p := by
    intro p hp
    by_cases hp' : ∃ q : Fin n × ℂ, q.2 ∈ Ω ∧ κ q.1 q.2 = p
    · obtain ⟨⟨k, a⟩, ha, rfl⟩ := hp'
      rw [hF1 k ha, h0 k a ha (not_le.1 fun has => hp k a ha has rfl)]
    · exact dif_neg hp'
  refine ⟨F, fun p => ?_, fun k a ha => hF1 k ha, hF2⟩
  by_cases hp : ∃ q : Fin n × ℂ, q.2 ∈ Ω ∧ κ q.1 q.2 = p
  · obtain ⟨⟨k, a⟩, ha, rfl⟩ := hp
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun p => φ t₀ (u p) 0) (κ k a) := by
      have h2 := (h.isFlatChart.contMDiffOn _ (h.mem k a ha).1).contMDiffAt
        (h.isFlatChart.isOpen.mem_nhds (h.mem k a ha).1)
      exact contMDiffAt_pi_space.1 (h2.comp (κ k a) (contMDiffAt_const.prodMk hu.contMDiffAt)) 0
    have h2 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun a => κ k (f k a)) Ω :=
      (h.contMDiffOn k).comp (hf k).contMDiffOn (hm k)
    have h3 : MapsTo (fun p => φ t₀ (u p) 0) (κ k '' Ω) Ω := by
      rintro _ ⟨b, hb, rfl⟩
      change φ t₀ (u (κ k b)) 0 ∈ Ω
      rwa [h.apply_zero k b hb]
    have h4 := h2 a ha
    rw [← h.apply_zero k a ha] at h4
    refine ((ContMDiffWithinAt.comp (κ k a) h4 h1.contMDiffWithinAt h3).contMDiffAt
      ((h.isOpen_sheet k).mem_nhds ⟨a, ha, rfl⟩)).congr_of_eventuallyEq ?_
    filter_upwards [(h.isOpen_sheet k).mem_nhds ⟨a, ha, rfl⟩]
    rintro _ ⟨b, hb, rfl⟩
    simp only [comp_apply]
    rw [h.apply_zero k b hb, hF1 k hb]
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(h.isClosed_sheets hs).isOpen_compl.mem_nhds (fun hp' => by
      obtain ⟨k, a, ha, -, he⟩ := hp'
      exact hp ⟨(k, a), ha, he⟩)] with p' hp'
    exact hF2 p' fun k a ha has he => hp' ⟨k, a, ha, has, he.symm⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A diffeomorphism of the sheets that is the identity near their edges is extended by the
identity. -/
theorem HasSheets.exists_diffeomorph [T2Space S] (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {f g : Fin n → ℂ → ℂ} (hf : ∀ k, ContDiffOn ℝ ∞ (f k) Ω)
    (hg : ∀ k, ContDiffOn ℝ ∞ (g k) Ω) (hfm : ∀ k, MapsTo (f k) Ω Ω) (hgm : ∀ k, MapsTo (g k) Ω Ω)
    (hfg : ∀ k, InvOn (g k) (f k) Ω Ω) {s : ℝ} (hs : s < 2)
    (h0 : ∀ k, ∀ a ∈ Ω, s < ‖a‖ → f k a = a) :
    ∃ θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, (∀ k, ∀ a ∈ Ω, θ (κ k a) = κ k (f k a)) ∧
      ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → p ≠ κ k a) → θ p = p := by
  have h0' : ∀ k, ∀ a ∈ Ω, s < ‖a‖ → g k a = a := fun k a ha has => by
    have h1 := (hfg k).1 ha
    rwa [h0 k a ha has] at h1
  obtain ⟨F, hF, hF1, hF2⟩ := h.exists_extension hu hf hfm hs h0
  obtain ⟨G, hG, hG1, hG2⟩ := h.exists_extension hu hg hgm hs h0'
  have key (p : S) : (∃ k, ∃ a ∈ Ω, κ k a = p) ∨ ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → p ≠ κ k a := by
    by_cases hp : ∃ k, ∃ a ∈ Ω, κ k a = p
    · exact .inl hp
    · exact .inr fun k a ha _ he => hp ⟨k, a, ha, he.symm⟩
  refine ⟨⟨⟨F, G, fun p => ?_, fun p => ?_⟩, hF, hG⟩, hF1, hF2⟩
  · obtain ⟨k, a, ha, rfl⟩ | hp := key p
    · rw [hF1 k a ha, hG1 k _ (hfm k ha), (hfg k).1 ha]
    · rw [hF2 p hp, hG2 p hp]
  · obtain ⟨k, a, ha, rfl⟩ | hp := key p
    · rw [hG1 k a ha, hF1 k _ (hgm k ha), (hfg k).2 ha]
    · rw [hG2 p hp, hF2 p hp]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The sheets are smooth in the coordinates. -/
theorem HasSheets.contDiffOn (h : HasSheets J' i t₀ u φ U Ω κ) {t : ℝ} {w : S → X}
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w) (k : Fin n) {Ω' : Set ℂ} (hΩ : Ω' ⊆ Ω)
    (hU : ∀ a ∈ Ω', (t, w (κ k a)) ∈ U) :
    ContDiffOn ℝ ∞ (fun a => φ t (w (κ k a))) Ω' :=
  (h.isFlatChart.contMDiffOn.comp (contMDiffOn_const.prodMk
    (hw.comp_contMDiffOn ((h.contMDiffOn k).mono hΩ))) hU).contDiffOn

/-- **Normal form**: a surface near a curve with sheets can be moved, a little, such that the first
coordinate of its sheets is that of the curve. -/
theorem HasSheets.exists_normalised [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    (h : HasSheets J' i t₀ u φ U Ω κ) (hE : Module.finrank ℝ E = 6)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {𝒰 : Set (S → X)} (h𝒰 : 𝒰 ∈ nearTangent E u) :
    ∀ᶠ q in 𝓝 t₀ ×ˢ nearTangent E u, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.2 →
      MapsTo q.2 ((𝓡∂ 2).boundary S) (range i) → ∃ θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, q.2 ∘ θ ∈ 𝒰 ∧
        ∀ k, ∀ a ∈ Ω, ‖a‖ < 15 / 8 →
          (q.1, q.2 (θ (κ k a))) ∈ U ∧ φ q.1 (q.2 (θ (κ k a))) 0 = a := by
  obtain ⟨H, hH, hΩ⟩ : ∃ H : Set ℂ, (H = univ ∨ H = {z | 0 ≤ z.im}) ∧ Ω = H ∩ ball 0 2 := by
    obtain rfl | rfl := h.domain
    · exact ⟨_, .inr rfl, Series.halfDisc_eq 2⟩
    · exact ⟨_, .inl rfl, (univ_inter _).symm⟩
  obtain ⟨ε, hε, h1⟩ := h.exists_forall_mem hE hu (s := 63 / 32) (by norm_num) h𝒰
  have hK := h.isCompact (s := 127 / 64) (by norm_num)
  set K := {a ∈ Ω | ‖a‖ ≤ 127 / 64} with hKdef
  have h2 (k) : ContDiffOn ℝ ∞ (fun a => φ t₀ (u (κ k a))) Ω :=
    h.contDiffOn hu k subset_rfl fun a ha => (h.mem k a ha).1
  have h3 (k) : ContinuousOn (fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω) K :=
    ((h2 k).continuousOn_fderivWithin h.uniqueDiffOn (by simp)).mono (sep_subset _ _)
  obtain ⟨m, hm⟩ : ∃ m, ∀ k, ∀ a ∈ K, ‖fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a‖ ≤ m :=
    (eventually_all.2 fun k => by
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h3 k)
      exact (eventually_ge_atTop C).mono fun m hm a ha => (hC a ha).trans hm).exists
  obtain ⟨δ, hδ, h4⟩ : ∃ δ > 0, ∀ k, ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ δ →
      ‖φ t₀ (u (κ k a)) - φ t₀ (u (κ k b))‖ ≤ ε / 8 ∧
        ‖fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a -
          fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω b‖ ≤ ε / 8 := by
    have h4 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ δ →
        ‖φ t₀ (u (κ k a)) - φ t₀ (u (κ k b))‖ ≤ ε / 8 ∧
          ‖fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a -
            fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω b‖ ≤ ε / 8 := by
      refine eventually_all.2 fun k => ?_
      obtain ⟨δ₁, hδ₁, h4⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous
        ((h2 k).continuousOn.mono (sep_subset _ _))) (ε / 8) (by positivity)
      obtain ⟨δ₂, hδ₂, h5⟩ := Metric.uniformContinuousOn_iff.1
        (hK.uniformContinuousOn_of_continuous (h3 k)) (ε / 8) (by positivity)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hδ₁ hδ₂))]
        with δ hδ a ha b hb hab
      have h6 := hab.trans_lt hδ
      rw [← dist_eq_norm] at h6 ⊢
      rw [← dist_eq_norm]
      exact ⟨(h4 a ha b hb (h6.trans_le (min_le_left _ _))).le,
        (h5 a ha b hb (h6.trans_le (min_le_right _ _))).le⟩
    obtain ⟨δ, h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
    exact ⟨δ, h6, h5⟩
  have hm0 : 0 ≤ |m| := abs_nonneg m
  obtain ⟨η, hη, h5⟩ := exists_cut_inverse hH (δ := min (min δ (1 / 64)) (ε / (8 * (|m| + 1))))
    (by positivity)
  set δ' := min (min δ (1 / 64)) (ε / (8 * (|m| + 1))) with hδ'
  filter_upwards [h1, h.eventually_norm_sub_le hu (s := 127 / 64) (by norm_num)
    (lt_min hη (by positivity : 0 < ε / 8))] with ⟨t, w⟩ h1 h6 hw hwb
  replace h6 := h6 hw
  have hHΩ {a : ℂ} (ha : a ∈ H) (ha2 : ‖a‖ < 127 / 64) : a ∈ Ω :=
    hΩ ▸ ⟨ha, mem_ball_zero_iff.2 (ha2.trans (by norm_num))⟩
  have h7 (k) : ContDiffOn ℝ ∞ (fun a => φ t (w (κ k a))) (H ∩ ball 0 (127 / 64)) :=
    h.contDiffOn hw k (fun a ha => hHΩ ha.1 (mem_ball_zero_iff.1 ha.2)) fun a ha =>
      (h6 k a (hHΩ ha.1 (mem_ball_zero_iff.1 ha.2)) (mem_ball_zero_iff.1 ha.2).le).1
  have h8 (k) : ∀ a ∈ H, ‖a‖ ≤ 63 / 32 → ‖φ t (w (κ k a)) 0 - a‖ ≤ η ∧
      ‖fderivWithin ℝ (fun a => φ t (w (κ k a)) 0) (H ∩ ball 0 2) a -
        ContinuousLinearMap.id ℝ ℂ‖ ≤ η := by
    intro a ha ha1
    have haΩ := hHΩ ha (ha1.trans_lt (by norm_num))
    obtain ⟨h8, h9, h10⟩ := h6 k a haΩ (ha1.trans (by norm_num))
    constructor
    · have h11 := (norm_le_pi_norm _ 0).trans (h9.trans (min_le_left _ _))
      rwa [Pi.sub_apply, h.apply_zero k a haΩ] at h11
    · have h11 := (hasFDerivWithinAt_pi'.1 (h.fderivWithin_apply k haΩ
        (hw.mdifferentiableAt (by simp)) h8).1.hasFDerivWithinAt 0).fderivWithin
          (h.uniqueDiffOn a haΩ)
      have h12 := (h.uniqueDiffOn a haΩ).eq ((hasFDerivWithinAt_pi'.1 (h.fderivWithin_apply k haΩ
        (hu.mdifferentiableAt (by simp)) (h.mem k a haΩ).1).1.hasFDerivWithinAt 0).congr
          (fun b hb => (h.apply_zero k b hb).symm) (h.apply_zero k a haΩ).symm)
            (hasFDerivWithinAt_id a Ω)
      rw [← hΩ, h11, ← h12, ← ContinuousLinearMap.comp_sub]
      refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left
        (norm_nonneg _) ?_)).trans (h10.trans (min_le_left _ _))
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]
        exact norm_le_pi_norm v 0
  have h9 : ∀ k, ∀ a ∈ frontier H, ‖a‖ < 127 / 64 → φ t (w (κ k a)) 0 ∈ frontier H := by
    intro k a ha ha1
    rcases hH with rfl | rfl
    · simp at ha
    · rw [show frontier {z : ℂ | 0 ≤ z.im} = {z | z.im = 0} from
        Complex.frontier_setOfPred_le_im 0] at ha ⊢
      have haΩ := hHΩ (show 0 ≤ a.im from (show a.im = 0 from ha).ge) ha1
      refine (h.isFlatChart.mem_range_iff _ (h6 k a haΩ ha1.le).1).1
        (hwb ((h.mem_boundary_iff k a haΩ).2 fun h10 => ?_)) 0
      rw [hΩ, ← Series.halfDisc_eq, Series.interior_halfDisc] at h10
      exact h10.1.ne' ha
  choose F g hF hg hFH hgF hF0 hfg hgb using fun k => h5 (fun a => φ t (w (κ k a)) 0)
    (contDiffOn_pi.1 (h7 k) 0) (h9 k) (h8 k)
  have hδ1 : δ' ≤ 1 / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hΩH : Ω ⊆ H := hΩ ▸ inter_subset_left
  have hgH (k) : MapsTo (g k) H H := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := (hFH k).surjOn hb
    rwa [(hgF k).1 ha]
  have hgm (k) : MapsTo (g k) Ω Ω := fun b hb => by
    rw [hΩ] at hb ⊢
    refine ⟨hgH k hb.1, ?_⟩
    rcases le_or_gt (63 / 32) ‖g k b‖ with h10 | h10
    · rw [← hF0 k _ (hgH k hb.1) h10, (hgF k).2 hb.1]
      exact hb.2
    · exact mem_ball_zero_iff.2 (h10.trans (by norm_num))
  have hFm (k) : MapsTo (F k) Ω Ω := fun a ha => by
    rw [hΩ] at ha ⊢
    refine ⟨(hFH k).mapsTo ha.1, ?_⟩
    rcases le_or_gt (63 / 32) ‖a‖ with h10 | h10
    · rw [hF0 k _ ha.1 h10]
      exact ha.2
    · have h11 := (hgb k _ ((hFH k).mapsTo ha.1)).1
      rw [(hgF k).1 ha.1] at h11
      have h12 := norm_le_norm_add_norm_sub a (F k a)
      exact mem_ball_zero_iff.2 (by linarith)
  obtain ⟨θ, hθ, hθ0⟩ := h.exists_diffeomorph hu (fun k => (hg k).mono hΩH)
    (fun k => (hF k).mono hΩH) hgm hFm (fun k => ⟨(hgF k).2.mono hΩH, (hgF k).1.mono hΩH⟩)
      (s := 63 / 32) (by norm_num) fun k a ha ha1 => by
        have h10 := (hgF k).1 (hΩH ha)
        rwa [hF0 k a (hΩH ha) ha1.le] at h10
  have h10 (k) {a : ℂ} (ha : a ∈ Ω) (ha1 : ‖a‖ ≤ 63 / 32) : g k a ∈ Ω ∧ ‖g k a‖ ≤ 127 / 64 := by
    have h11 := (hgb k a (hΩH ha)).1
    have h12 := norm_le_norm_add_norm_sub' (g k a) a
    exact ⟨hgm k ha, by linarith⟩
  refine ⟨θ, h1 _ (fun p hp => ?_) fun k a ha ha1 => ?_, fun k a ha ha1 => ?_⟩
  · filter_upwards [(h.isClosed_sheets (s := 63 / 32) (by norm_num)).isOpen_compl.mem_nhds
      fun ⟨k, a, ha, ha1, he⟩ => hp k a ha ha1 he.symm] with p' hp'
    exact congrArg w (hθ0 p' fun k a ha ha1 he => hp' ⟨k, a, ha, ha1, he.symm⟩)
  · obtain ⟨h11, h12⟩ := h10 k ha ha1
    obtain ⟨h13, h14, h15⟩ := h6 k _ h11 h12
    obtain ⟨h16, h17⟩ := hgb k a (hΩH ha)
    obtain ⟨h18, h19⟩ := h4 k _ ⟨h11, h12⟩ a ⟨ha, ha1.trans (by norm_num)⟩
      (h16.trans ((min_le_left _ _).trans (min_le_left _ _)))
    refine ⟨(hw.comp θ.contMDiff).mdifferentiableAt (by simp), ?_, ?_, ?_⟩
    · rw [comp_apply, hθ k a ha]
      exact h13
    · rw [comp_apply, hθ k a ha]
      have h20 := norm_add_le (φ t (w (κ k (g k a))) - φ t₀ (u (κ k (g k a))))
        (φ t₀ (u (κ k (g k a))) - φ t₀ (u (κ k a)))
      rw [sub_add_sub_cancel] at h20
      linarith [h14.trans (min_le_right _ _)]
    · have h20 := (h.fderivWithin_apply k h11 (hw.mdifferentiableAt (by simp)) h13).1
        |>.hasFDerivWithinAt.comp a (((hg k).mono hΩH a ha).differentiableWithinAt
          (by simp)).hasFDerivWithinAt (hgm k)
      have h21 := (h20.congr (fun b hb => by simp only [comp_apply, hθ k b hb])
        (by simp only [comp_apply, hθ k a ha])).fderivWithin (f := fun a => φ t ((w ∘ θ) (κ k a)))
          (h.uniqueDiffOn a ha)
      have h22 : fderivWithin ℝ (g k) Ω a = fderivWithin ℝ (g k) H a := by
        rw [hΩ, fderivWithin_inter (isOpen_ball.mem_nhds (hΩ ▸ ha : a ∈ H ∩ ball 0 2).2)]
      rw [h21, h22]
      set A := fderivWithin ℝ (fun a => φ t (w (κ k a))) Ω (g k a)
      set B := fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω (g k a)
      have h23 := hm k a ⟨ha, ha1.trans (by norm_num)⟩
      set C := fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a
      set G := fderivWithin ℝ (g k) H a
      have h24 : A.comp G - C = (A - B).comp G + (B - C).comp G +
          C.comp (G - ContinuousLinearMap.id ℝ ℂ) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp,
          ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
        abel
      have h25 : ‖G‖ ≤ 2 := by
        have h26 := norm_le_norm_add_norm_sub' G (ContinuousLinearMap.id ℝ ℂ)
        have h27 := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
        linarith
      have h26 : ‖C‖ * ‖G - ContinuousLinearMap.id ℝ ℂ‖ ≤ ε / 8 := by
        have h27 : δ' ≤ ε / (8 * (|m| + 1)) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at h27
        have h28 : 0 ≤ ‖G - ContinuousLinearMap.id ℝ ℂ‖ := norm_nonneg _
        nlinarith [h23.trans (le_abs_self m)]
      have h27 := h15.trans (min_le_right _ _)
      rw [h24]
      refine (norm_add₃_le.trans (add_le_add (add_le_add
        ((A - B).opNorm_comp_le G) ((B - C).opNorm_comp_le G)) (C.opNorm_comp_le _))).trans ?_
      nlinarith [norm_nonneg G, norm_nonneg (A - B), norm_nonneg (B - C)]
  · obtain ⟨h11, h12⟩ := h10 k ha (ha1.le.trans (by norm_num))
    rw [hθ k a ha]
    exact ⟨(h6 k _ h11 h12).1, hfg k a (hΩH ha) ha1⟩

end BareCurves
