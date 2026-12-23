/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerSkein.Shift.ArcFinish
import Canon.Bridge.Proofs.MullerSkein.Shift.ArcRimDisc
import Canon.Lemmas.Skein.MullerShift.ArcEnds
import Canon.Lemmas.Skein.MullerShift.ArcModel
import Canon.Lemmas.Skein.MullerShift.ArcSegment
import Canon.Lemmas.Skein.MullerShift.ArcTube

/-!
# An arc spanning a disc with a vertical segment moves next to the segment

If the core of a band whose two ends are over one boundary point `x₀` bounds, with the vertical
segment between its ends, a disc which misses a closed set `X`, an interior diffeotopy fixing `X`
moves the core into any given neighbourhood of the segment.

Route: next to the segment the two ends of the core are closed up to a knot in coordinates; a path
round the disc just inside its boundary is homotopic, off the knot and the ends, to a parallel of
the knot, which gives a disc with rim in the tube of the knot; the arc is swept across this disc.

## Main statement

* `Skein.exists_isInteriorDiffeotopy_core_mem`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {x₀ : S} {h₀ h₁ R : ℝ} {O : Set (S × ℝ)} {κ : S × ℝ → ℂ × ℝ}
  {χ : ℂ × ℝ → S × ℝ} {b D : ℝ × ℝ → S × ℝ} {t₁ : ℝ} {ℓ : ℝ → ℂ} {P₀ P₁ : ℂ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A path in the disc, just inside its sides and near the segment along its lower side. -/
private theorem exists_levels (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (hDc : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1))
    (hD₀ : ∀ u ∈ Icc (0 : ℝ) 1, D (0, u) = (x₀, h₀))
    (hD₁ : ∀ u ∈ Icc (0 : ℝ) 1, D (1, u) = (x₀, h₁))
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, D (t, 0) = (x₀, h₁ + (h₀ - h₁) * u) ∧
      (t ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1))
    {σ c₀ : ℝ} (hσ : 0 < σ) (hc₀ : 0 < c₀) :
    ∃ δ d : ℝ, 0 < δ ∧ δ < c₀ ∧ δ ≤ 1 / 16 ∧ 0 < d ∧ d < 1 ∧ ∀ s : ℝ,
      D (rimPath δ d s) ∈ O ∧ ‖(κ (D (rimPath δ d s))).1‖ < σ ∧
        (κ (D (rimPath δ d s))).2 ∈ Ioo (-σ) (1 + σ) ∧
        (s ≤ 1 / 2 → (κ (D (rimPath δ d s))).2 < 1) ∧
        (1 / 2 ≤ s → 0 < (κ (D (rimPath δ d s))).2) ∧
        (s ∈ Icc (1 / 4 : ℝ) (3 / 4) → (κ (D (rimPath δ d s))).2 ∈ Ioo (0 : ℝ) 1) := by
  have hseg : ∀ u : ℝ, (x₀, h₁ + (h₀ - h₁) * u) ∈ O ∧
      κ (x₀, h₁ + (h₀ - h₁) * u) = (0, u) := h.toCoord_segment
  have hopen : ∀ {A : Set (ℂ × ℝ)}, IsOpen A → IsOpen (O ∩ κ ⁻¹' A) := fun hA =>
    h.contMDiffOn_toCoord.continuousOn.isOpen_inter_preimage h.isOpen hA
  have hbox : ∀ lo hi : ℝ, IsOpen {p : ℂ × ℝ | ‖p.1‖ < σ ∧ p.2 ∈ Ioo lo hi} := fun lo hi =>
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_Ioo.preimage continuous_snd)
  -- next to the two sides
  set Ω₀ := O ∩ κ ⁻¹' {p | ‖p.1‖ < σ ∧ p.2 ∈ Ioo (1 / 2) (1 + σ)}
  set Ω₁ := O ∩ κ ⁻¹' {p | ‖p.1‖ < σ ∧ p.2 ∈ Ioo (-σ) (1 / 2)}
  have hside : ∀ (g : ℝ → ℝ) (t₀ : ℝ) (Ω : Set (S × ℝ)), Continuous g → g 0 = t₀ → IsOpen Ω →
      t₀ ∈ Icc (0 : ℝ) 1 → (∀ u ∈ Icc (0 : ℝ) 1, D (t₀, u) ∈ Ω) →
      ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
        (g δ, u) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → D (g δ, u) ∈ Ω := by
    intro g t₀ Ω hg hg0 hΩ ht₀ hmem
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    have ht : Tendsto (fun z : ℝ × ℝ => (g z.1, z.2)) (𝓝 (0, u)) (𝓝 (t₀, u)) := by
      have hc : Continuous fun z : ℝ × ℝ => (g z.1, z.2) := by fun_prop
      simpa [hg0] using hc.tendsto (0, u)
    exact ht.eventually (eventually_nhdsWithin_iff.1
      ((hDc (t₀, u) ⟨ht₀, hu⟩).preimage_mem_nhdsWithin (hΩ.mem_nhds (hmem u hu))))
  have e₀ := hside id 0 Ω₀ continuous_id rfl (hopen (hbox _ _)) ⟨le_rfl, zero_le_one⟩
    fun u hu => by
      have := hseg 1
      rw [show h₁ + (h₀ - h₁) * 1 = h₀ by ring] at this
      rw [hD₀ u hu]
      exact ⟨this.1, by
        rw [mem_preimage, this.2]
        exact ⟨by simpa using hσ, by norm_num, by linarith⟩⟩
  have e₁ := hside (fun δ => 1 - δ) 1 Ω₁ (by fun_prop) (by norm_num) (hopen (hbox _ _))
    ⟨zero_le_one, le_rfl⟩ fun u hu => by
      have := hseg 0
      rw [show h₁ + (h₀ - h₁) * 0 = h₁ by ring] at this
      rw [hD₁ u hu]
      exact ⟨this.1, by
        rw [mem_preimage, this.2]
        exact ⟨by simpa using hσ, by linarith, by norm_num⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (e₀.and e₁)
  obtain ⟨δ, hδ, hδε, hδc, hδ16⟩ : ∃ δ > 0, δ < ε ∧ δ < c₀ ∧ δ ≤ 1 / 16 :=
    ⟨min (min ε c₀) (1 / 16) / 2, by positivity,
      by linarith [min_le_left (min ε c₀) (1 / 16), min_le_left ε c₀, lt_min hε hc₀],
      by linarith [min_le_left (min ε c₀) (1 / 16), min_le_right ε c₀, lt_min hε hc₀],
      by linarith [min_le_right (min ε c₀) (1 / 16)]⟩
  obtain ⟨hs₀, hs₁⟩ := hball (show dist δ 0 < ε by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ])
  -- along the lower side
  set Ω := O ∩ κ ⁻¹' {p | ‖p.1‖ < σ ∧ p.2 ∈ Ioo (0 : ℝ) 1}
  have e₂ : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ t ∈ Icc δ (1 - δ),
      (t, d) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → D (t, d) ∈ Ω := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨u, -, he, hu⟩ := hbot t (Ioo_subset_Icc_self ht')
    refine (continuous_swap.tendsto (0, t)).eventually (eventually_nhdsWithin_iff.1
      ((hDc (t, 0) ⟨Ioo_subset_Icc_self ht', le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin
        ((hopen (hbox _ _)).mem_nhds ?_)))
    rw [he]
    exact ⟨(hseg u).1, by
      rw [mem_preimage, (hseg u).2]
      exact ⟨by simpa using hσ, hu ht'⟩⟩
  obtain ⟨ε', hε', hball'⟩ := Metric.eventually_nhds_iff.1 e₂
  obtain ⟨d, hd, hdε, hd1⟩ : ∃ d > 0, d < ε' ∧ d < 1 :=
    ⟨min ε' 1 / 2, by positivity, by linarith [min_le_left ε' 1, lt_min hε' one_pos],
      by linarith [min_le_right ε' 1, lt_min hε' one_pos]⟩
  have hlow := hball' (show dist d 0 < ε' by rwa [Real.dist_eq, sub_zero, abs_of_pos hd])
  refine ⟨δ, d, hδ, hδc, hδ16, hd, hd1, fun s => ?_⟩
  obtain ⟨p1, p2, pl, pr, pm, -⟩ := rimPath_spec (d := d) (by linarith : δ < 1 / 2) hd1 s
  have hu : (rimPath δ d s).2 ∈ Icc (0 : ℝ) 1 := ⟨hd.le.trans p2.1, p2.2⟩
  rcases lt_or_ge s (1 / 6) with hs | hs
  · have hp : rimPath δ d s = (1 - δ, (rimPath δ d s).2) := Prod.ext (pl hs.le) rfl
    obtain ⟨hO, hn, hc⟩ := hs₁ _ hu ⟨⟨by linarith, by linarith⟩, hu⟩
    rw [hp]
    refine ⟨hO, hn, ⟨hc.1, by linarith [hc.2]⟩, fun _ => by linarith [hc.2],
      fun h' => absurd h' (by linarith), fun h' => absurd h'.1 (by linarith)⟩
  rcases lt_or_ge (5 / 6) s with hs' | hs'
  · have hp : rimPath δ d s = (δ, (rimPath δ d s).2) := Prod.ext (pr hs'.le) rfl
    obtain ⟨hO, hn, hc⟩ := hs₀ _ hu ⟨⟨hδ.le, by simp only [id]; linarith⟩, hu⟩
    simp only [id] at hO hn hc
    rw [hp]
    refine ⟨hO, hn, ⟨by linarith [hc.1], hc.2⟩, fun h' => absurd h' (by linarith),
      fun _ => by linarith [hc.1], fun h' => absurd h'.2 (by linarith)⟩
  · have hp : rimPath δ d s = ((rimPath δ d s).1, d) := Prod.ext rfl (pm ⟨hs, hs'⟩)
    obtain ⟨hO, hn, hc⟩ := hlow _ p1 ⟨⟨by linarith [p1.1], by linarith [p1.2]⟩, hd.le, hd1.le⟩
    rw [hp]
    exact ⟨hO, hn, ⟨by linarith [hc.1], by linarith [hc.2]⟩, fun _ => hc.2, fun _ => hc.1,
      fun _ => hc⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Next to the two ends outside the middle of the closing piece, small offsets from the graph are
in the tube, with angles outside the interval `(α, β)`. -/
private theorem exists_near_ends {J : Set ℝ} (hJ : IsOpen J) (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (hℓ : Continuous ℓ) {Ψ : ℝ × ℂ → S × ℝ}
    (hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ p)
    {K : Set ℝ} (hK : IsCompact K)
    (hcore : ∀ e ∈ K, (ℓ e, e) ∈ arcBox R ∧ ∃ τ ∈ J, χ (ℓ e, e) = Ψ (τ, 0)) :
    ∃ ε > 0, ∀ u : ℂ, ‖u‖ < ε → ∀ e ∈ K, (ℓ e + u, e) ∈ arcBox R →
      ∃ (t : ℝ) (w : ℂ), t ∈ J ∧ ‖w‖ < 1 / 2 ∧ Ψ (t, w) = χ (ℓ e + u, e) := by
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ K,
      (u, e) ∈ {p : ℂ × ℝ | (ℓ p.2 + p.1, p.2) ∈ arcBox R} →
        ∃ (t : ℝ) (w : ℂ), (e, t) ∈ {p : ℝ × ℝ | p.2 ∈ J} ∧ ‖w‖ < 1 / 2 ∧
          Ψ (t, w) = χ (ℓ e + u, e) := by
    refine eventually_exists_mem_tube (f := fun p : ℂ × ℝ => χ (ℓ p.2 + p.1, p.2)) hΨd hK
      (hJ.preimage continuous_snd) (fun e he => ?_) fun e he => ?_
    · exact (h.contMDiffOn_ofCoord.continuousOn (ℓ e + 0, e) (by simpa using (hcore e he).1)).comp
        (x := ((0, e) : ℂ × ℝ)) (f := fun p : ℂ × ℝ => (ℓ p.2 + p.1, p.2))
        (((hℓ.comp continuous_snd).add continuous_fst).prodMk continuous_snd).continuousWithinAt
        fun p hp => hp
    · obtain ⟨τ, hτ, hτe⟩ := (hcore e he).2
      exact ⟨τ, hτ, by simpa using hτe⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ε, hε, fun u hu e he hm => hball (by rwa [dist_zero_right]) e he hm⟩

/-- Widths `σ₂`, `σ₄`, `σ₃` of boxes about the segment, the parameters `δ`, `d` of the path in the
disc and `tA`, `η` of the closing piece, small enough for the construction. -/
private structure IsArcLevels (b D : ℝ × ℝ → S × ℝ) (O : Set (S × ℝ)) (κ : S × ℝ → ℂ × ℝ)
    (χ : ℂ × ℝ → S × ℝ) (t₁ : ℝ) (ℓ : ℝ → ℂ) (σ σ₂ σ₄ σ₃ δ d tA η : ℝ) : Prop where
  pos₂ : 0 < σ₂
  le₂ : σ₂ ≤ σ
  avoid₂ : ∀ p ∈ coordBox σ₂, χ p ∉ (fun t => b (t, 0)) '' Icc t₁ (1 - t₁)
  pos₄ : 0 < σ₄
  le₄ : σ₄ ≤ σ₂ / 30
  left₄ : σ₄ ≤ -(coreCoord κ b (1 - t₁)).2
  right₄ : σ₄ ≤ (coreCoord κ b t₁).2 - 1
  graph₄ : ∀ e ∈ Ioo (-σ₄) (1 + σ₄), ‖ℓ e‖ < σ₂ / 30
  pos₃ : 0 < σ₃
  le₃ : σ₃ ≤ σ₄
  avoid₃ : ∀ p ∈ coordBox σ₃, χ p ∉ D '' (Icc δ (1 - δ) ×ˢ Icc d 1)
  pos_δ : 0 < δ
  δ_lt : δ < t₁
  δ_le : δ ≤ 1 / 16
  pos_d : 0 < d
  d_lt : d < 1
  path : ∀ s : ℝ, D (rimPath δ d s) ∈ O ∧ ‖(κ (D (rimPath δ d s))).1‖ < σ₄ ∧
    (κ (D (rimPath δ d s))).2 ∈ Ioo (-σ₄) (1 + σ₄) ∧
    (s ≤ 1 / 2 → (κ (D (rimPath δ d s))).2 < 1) ∧
    (1 / 2 ≤ s → 0 < (κ (D (rimPath δ d s))).2) ∧
    (s ∈ Icc (1 / 4 : ℝ) (3 / 4) → (κ (D (rimPath δ d s))).2 ∈ Ioo (0 : ℝ) 1)
  continuous_path : Continuous fun s => κ (D (rimPath δ d s))
  path_ne : ∀ s ∈ Ioo (0 : ℝ) 1,
    (κ (D (rimPath δ d s))).1 ≠ ℓ (κ (D (rimPath δ d s))).2
  path_zero : κ (D (rimPath δ d 0)) = coreCoord κ b (1 - δ)
  path_one : κ (D (rimPath δ d 1)) = coreCoord κ b δ
  pos_tA : 0 < tA
  tA_lt : tA < δ
  left₃ : -σ₃ < (coreCoord κ b (1 - tA)).2
  right₃ : (coreCoord κ b tA).2 < 1 + σ₃
  left_neg : (coreCoord κ b (1 - tA)).2 < 0
  one_lt_right : 1 < (coreCoord κ b tA).2
  pos_η : 0 < η
  η_le₂ : η ≤ σ₂ / 120
  η_le₃ : η ≤ σ₃ / 2
  far : ∀ s ∈ Icc (0 : ℝ) 1, (κ (D (rimPath δ d s))).2 ∈
      Icc (coreCoord κ b (1 - tA)).2 (coreCoord κ b tA).2 →
    4 * η ≤ ‖(κ (D (rimPath δ d s))).1 - ℓ (κ (D (rimPath δ d s))).2‖

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The levels exist. -/
private theorem exists_arcLevels [T2Space S] (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (he : IsArcEnds b O κ t₁ ℓ P₀ P₁) (ht₁ : 0 < t₁) (ht₁' : t₁ ≤ 1 / 16)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hbd : ∀ p ∈ bandRect, b p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1)
    (hne : h₀ ≠ h₁) (hb₀ : b (0, 0) = (x₀, h₀)) (hb₁ : b (1, 0) = (x₀, h₁))
    (hDc : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1))
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, D (t, 1) = b (t, 0) ∧ (D (t, 0)).1 = x₀)
    (hside : ∀ u ∈ Icc (0 : ℝ) 1, D (0, u) = b (0, 0) ∧ D (1, u) = b (1, 0))
    (hDinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      D p = D p' → p = p' ∨ (p.1 = p'.1 ∧ (p.1 = 0 ∨ p.1 = 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ σ₂ σ₄ σ₃ δ d tA η : ℝ, IsArcLevels b D O κ χ t₁ ℓ σ σ₂ σ₄ σ₃ δ d tA η := by
  classical
  let G := coreCoord κ b
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect :=
    fun t ht => ⟨ht, by norm_num, by norm_num⟩
  have hGc₀ : ContinuousOn G (Icc 0 t₁) := he.contDiffOn₀.continuousOn
  have hGc₁ : ContinuousOn G (Icc (1 - t₁) 1) := he.contDiffOn₁.continuousOn
  have hχG : ∀ t, t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 → χ (G t) = b (t, 0) := by
    rintro t (ht | ht)
    · exact (h.toCoord_mem _ (he.germ₀ t ht).1).2
    · exact (h.toCoord_mem _ (he.germ₁ t ht).1).2
  have hsegbd : ∀ u : ℝ, (x₀, h₁ + (h₀ - h₁) * u) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
    fun u => by
      rw [← h.segment u]
      exact (h.boundary_iff _ ⟨le_of_eq (by simp), by simpa using h.pos⟩).2 (by simp)
  have hγc : ContinuousOn (fun t : ℝ => b (t, 0)) (Icc 0 1) :=
    hb.continuousOn.comp (by fun_prop) fun t ht => hin t ht
  obtain ⟨hbot', hbot⟩ := exists_bottom_eq hne (γ := fun t : ℝ => D (t, 0))
    (hDc.comp (by fun_prop) fun t ht => ⟨ht, le_rfl, zero_le_one⟩) (fun t ht => (htop t ht).2)
    (by rw [(hside 0 ⟨le_rfl, zero_le_one⟩).1, hb₀]) (by rw [(hside 0 ⟨le_rfl, zero_le_one⟩).2,
        hb₁])
    fun t ht t' ht' e => by
      rcases hDinj (t, 0) ⟨ht, le_rfl, zero_le_one⟩ (t', 0) ⟨ht', le_rfl, zero_le_one⟩ e with
        e' | e'
      · exact congrArg Prod.fst e'
      · exact e'.1
  -- the middle of the core stays off a box about the segment
  obtain ⟨σ₂', hσ₂', -, hσ₂avoid⟩ := h.exists_coordBox (C := (fun t => b (t, 0)) '' Icc t₁ (1 - t₁))
    ((isCompact_Icc.image_of_continuousOn
      (hγc.mono (Icc_subset_Icc ht₁.le (by linarith)))).isClosed)
    (fun u _ => by
      rintro ⟨t, ht, e⟩
      simp only at e
      rcases (hbd _ (hin t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1 (e ▸ hsegbd u) with e' | e'
      · linarith [ht.1, show t = 0 from e']
      · linarith [ht.2, show t = 1 from e'])
  set σ₂ := min σ₂' σ
  have hσ₂ : 0 < σ₂ := lt_min hσ₂' hσ
  have hσ₂σ : σ₂ ≤ σ := min_le_right _ _
  set cL := (G (1 - t₁)).2
  set cR := (G t₁).2
  have hcL : cL < 0 := by
    have := he.mono₁ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : 1 - t₁ < 1)
    simpa [he.one] using this
  have hcR : 1 < cR := by
    have := he.mono₀ ⟨le_rfl, ht₁.le⟩ ⟨ht₁.le, le_rfl⟩ ht₁
    simpa [he.zero] using this
  set ν := σ₂ / 30
  have hν : 0 < ν := by positivity
  obtain ⟨σ₄, hσ₄, hσ₄ν, hσ₄L, hσ₄R, hℓν⟩ : ∃ σ₄ > 0, σ₄ ≤ ν ∧ σ₄ ≤ -cL ∧ σ₄ ≤ cR - 1 ∧
      ∀ e ∈ Ioo (-σ₄) (1 + σ₄), ‖ℓ e‖ < ν := by
    have hev : ∀ᶠ q in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ‖ℓ (u + q)‖ < ν := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
      have hc : Continuous fun z : ℝ × ℝ => ‖ℓ (z.2 + z.1)‖ :=
        (he.continuous_graph.comp (continuous_snd.add continuous_fst)).norm
      exact hc.continuousAt.eventually_lt_const (by simpa [he.graph_segment u hu] using hν)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hpos : 0 < min (min ν (-cL)) (min (cR - 1) ε) :=
      lt_min (lt_min hν (by linarith)) (lt_min (by linarith) hε)
    refine ⟨min (min ν (-cL)) (min (cR - 1) ε), hpos, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      fun e hee => ?_⟩
    have hle : min (min ν (-cL)) (min (cR - 1) ε) ≤ ε :=
      (min_le_right _ _).trans (min_le_right _ _)
    set u := max 0 (min 1 e)
    have := hball (y := e - u) (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      rcases le_total e 0 with h0 | h0
      · rw [show u = 0 from max_eq_left (min_le_of_right_le h0)]
        constructor <;> linarith [hee.1]
      rcases le_total 1 e with h1 | h1
      · rw [show u = 1 by simp only [u, min_eq_left h1, max_eq_right zero_le_one]]
        constructor <;> linarith [hee.2]
      · rw [show u = e by simp only [u, min_eq_right h1, max_eq_right h0]]
        constructor <;> linarith) u ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rwa [add_sub_cancel] at this
  -- the path
  obtain ⟨δ, d, hδ, hδt, hδ16, hd, hd1, hP⟩ := exists_levels h hDc
    (fun u hu => (hside u hu).1.trans hb₀) (fun u hu => (hside u hu).2.trans hb₁) hbot hσ₄ ht₁
  set P := rimPath δ d
  have hPmem : ∀ s, P s ∈ Icc δ (1 - δ) ×ˢ Icc d 1 := fun s =>
    let hp := rimPath_spec (d := d) (by linarith : δ < 1 / 2) hd1 s
    ⟨hp.1, hp.2.1⟩
  have hPsq : ∀ s, P s ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun s =>
    ⟨⟨by linarith [(hPmem s).1.1], by linarith [(hPmem s).1.2]⟩,
      by linarith [(hPmem s).2.1], (hPmem s).2.2⟩
  let z : ℝ → ℂ := fun s => (κ (D (P s))).1
  let c : ℝ → ℝ := fun s => (κ (D (P s))).2
  have hPc : Continuous fun s => κ (D (P s)) :=
    h.contMDiffOn_toCoord.continuousOn.comp_continuous
      (hDc.comp_continuous (continuous_rimPath δ d) hPsq) fun s => (hP s).1
  have hzc : ∀ s, χ (z s, c s) = D (P s) := fun s => (h.toCoord_mem _ (hP s).1).2
  have hoff : ∀ q ∈ Icc δ (1 - δ) ×ˢ Icc d 1, ∀ t ∈ Icc (0 : ℝ) 1, D q ≠ D (t, 0) := by
    intro q hq t ht e
    rcases hDinj q ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], hq.2.2⟩
      (t, 0) ⟨ht, le_rfl, zero_le_one⟩ e with e' | ⟨-, e' | e'⟩
    · linarith [hq.2.1, show q.2 = 0 from congrArg Prod.snd e']
    · linarith [hq.1.1]
    · linarith [hq.1.2]
  have hofftop : ∀ q ∈ Icc δ (1 - δ) ×ˢ Ico d 1, ∀ t ∈ Icc (0 : ℝ) 1, D q ≠ b (t, 0) := by
    intro q hq t ht e
    rw [← (htop t ht).1] at e
    rcases hDinj q ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], hq.2.2.le⟩
      (t, 1) ⟨ht, zero_le_one, le_rfl⟩ e with e' | ⟨-, e' | e'⟩
    · linarith [hq.2.2, show q.2 = 1 from congrArg Prod.snd e']
    · linarith [hq.1.1]
    · linarith [hq.1.2]
  have hcbox : ∀ s, c s ∈ Ioo (-σ₄) (1 + σ₄) := fun s => (hP s).2.2.1
  have hzne : ∀ s ∈ Ioo (0 : ℝ) 1, z s ≠ ℓ (c s) := by
    intro s hs e
    have hlt : (P s).2 < 1 :=
      (rimPath_spec (d := d) (by linarith : δ < 1 / 2) hd1 s).2.2.2.2.2.2.1 hs
    have hq : P s ∈ Icc δ (1 - δ) ×ˢ Ico d 1 := ⟨(hPmem s).1, (hPmem s).2.1, hlt⟩
    have hD : D (P s) = χ (ℓ (c s), c s) := by rw [← e, hzc]
    rcases le_or_gt (c s) 0 with h0 | h0
    · obtain ⟨t, ht, hG⟩ := he.point₁ (c s) ⟨by linarith [(hcbox s).1], h0⟩
      refine hofftop _ hq t ⟨by linarith [ht.1], ht.2⟩ ?_
      rw [hD, ← hG, hχG t (Or.inr ht)]
    rcases le_or_gt 1 (c s) with h1 | h1
    · obtain ⟨t, ht, hG⟩ := he.point₀ (c s) ⟨h1, by linarith [(hcbox s).2]⟩
      refine hofftop _ hq t ⟨ht.1, by linarith [ht.2]⟩ ?_
      rw [hD, ← hG, hχG t (Or.inl ht)]
    · obtain ⟨t, ht, hG⟩ := hbot' (c s) ⟨h0.le, h1.le⟩
      refine hoff _ (hPmem s) t ht ?_
      rw [hD, he.graph_segment _ ⟨h0.le, h1.le⟩, h.segment, ← hG]
  -- the disc stays off a box about the segment
  obtain ⟨σ₃', hσ₃', -, hσ₃avoid⟩ := h.exists_coordBox (C := D '' (Icc δ (1 - δ) ×ˢ Icc d 1))
    (((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hDc.mono fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], hq.2.2⟩)).isClosed)
    (fun u hu => by
      rintro ⟨q, hq, e⟩
      obtain ⟨t, ht, e'⟩ := hbot' u hu
      exact hoff q hq t ht (e.trans e'.symm))
  set σ₃ := min σ₃' σ₄
  have hσ₃ : 0 < σ₃ := lt_min hσ₃' hσ₄
  have hσ₃' : σ₃ ≤ σ₄ := min_le_right _ _
  -- the closing interval
  obtain ⟨tA, htA, htAδ, htAL, htAR⟩ : ∃ tA > 0, tA < δ ∧ -σ₃ < (G (1 - tA)).2 ∧
      (G tA).2 < 1 + σ₃ := by
    have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Icc 0 t₁ → (G t).2 < 1 + σ₃ :=
      eventually_nhdsWithin_iff.1 ((hGc₀.snd 0 ⟨le_rfl, ht₁.le⟩).preimage_mem_nhdsWithin
        (isOpen_Iio.mem_nhds (show (G 0).2 < 1 + σ₃ by simp [G, he.zero]; linarith)))
    have h1 : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Icc (1 - t₁) 1 → -σ₃ < (G t).2 :=
      eventually_nhdsWithin_iff.1 ((hGc₁.snd 1 ⟨by linarith, le_rfl⟩).preimage_mem_nhdsWithin
        (isOpen_Ioi.mem_nhds (show -σ₃ < (G 1).2 by simp [G, he.one]; linarith)))
    obtain ⟨ε₀, hε₀, hb0⟩ := Metric.eventually_nhds_iff.1 h0
    obtain ⟨ε₁, hε₁, hb1⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨t, ht, ht0, ht1, htδ⟩ : ∃ t > 0, t < ε₀ ∧ t < ε₁ ∧ t < δ :=
      ⟨min (min ε₀ ε₁) δ / 2, by positivity,
        by linarith [min_le_left (min ε₀ ε₁) δ, min_le_left ε₀ ε₁, lt_min (lt_min hε₀ hε₁) hδ],
        by linarith [min_le_left (min ε₀ ε₁) δ, min_le_right ε₀ ε₁, lt_min (lt_min hε₀ hε₁) hδ],
        by linarith [min_le_right (min ε₀ ε₁) δ, lt_min (lt_min hε₀ hε₁) hδ]⟩
    refine ⟨t, ht, htδ, hb1 (y := 1 - t) ?_ ⟨by linarith, by linarith⟩,
      hb0 (y := t) ?_ ⟨ht.le, by linarith⟩⟩
    · rwa [Real.dist_eq, show 1 - t - 1 = -t by ring, abs_neg, abs_of_pos ht]
    · rwa [Real.dist_eq, sub_zero, abs_of_pos ht]
  set cA := (G (1 - tA)).2
  set cB := (G tA).2
  have hcA : cA < 0 := by
    have := he.mono₁ ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : 1 - tA < 1)
    simpa [he.one] using this
  have hcB : 1 < cB := by
    have := he.mono₀ ⟨le_rfl, ht₁.le⟩ ⟨htA.le, by linarith⟩ htA
    simpa [he.zero] using this
  have hP0 : κ (D (P 0)) = G (1 - δ) := by
    have hs := rimPath_spec (d := d) (by linarith : δ < 1 / 2) hd1 0
    rw [show P 0 = (1 - δ, 1) from Prod.ext (hs.2.2.1 (by norm_num))
        (hs.2.2.2.2.2.1 (Or.inl le_rfl)),
      (htop _ ⟨by linarith, by linarith⟩).1]
    rfl
  have hP1 : κ (D (P 1)) = G δ := by
    have hs := rimPath_spec (d := d) (by linarith : δ < 1 / 2) hd1 1
    rw [show P 1 = (δ, 1) from Prod.ext (hs.2.2.2.1 (by norm_num)) (hs.2.2.2.2.2.1 (Or.inr le_rfl)),
      (htop _ ⟨hδ.le, by linarith⟩).1]
    rfl
  have hc0 : c 0 < cA := by
    simp only [c, hP0]
    exact he.mono₁ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hc1 : cB < c 1 := by
    simp only [c, hP1]
    exact he.mono₀ ⟨htA.le, by linarith⟩ ⟨hδ.le, hδt.le⟩ htAδ
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ s ∈ Icc (0 : ℝ) 1 ∩ c ⁻¹' Icc cA cB,
      m ≤ ‖z s - ℓ (c s)‖ := by
    refine (isCompact_Icc.inter_right (isClosed_Icc.preimage hPc.snd)).exists_forall_le'
      (hPc.fst.sub (he.continuous_graph.comp hPc.snd)).norm.continuousOn fun s hs => ?_
    rw [norm_pos_iff]
    refine sub_ne_zero.2 (hzne s ⟨lt_of_le_of_ne hs.1.1 ?_, lt_of_le_of_ne hs.1.2 ?_⟩)
    · rintro rfl
      linarith [hs.2.1]
    · rintro rfl
      linarith [hs.2.2]
  set η := min (ν / 4) (min (m / 4) (σ₃ / 2))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hην : η ≤ ν / 4 := min_le_left _ _
  have hηm : η ≤ m / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ σ₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨σ₂, σ₄, σ₃, δ, d, tA, η, hσ₂, hσ₂σ, fun p hp => hσ₂avoid p
    (coordBox_subset (min_le_left _ _) hp), hσ₄, hσ₄ν, hσ₄L, hσ₄R, hℓν, hσ₃, hσ₃',
    fun p hp => hσ₃avoid p (coordBox_subset (min_le_left _ _) hp), hδ, hδt, hδ16, hd, hd1, hP,
    hPc, hzne, hP0, hP1, htA, htAδ, htAL, htAR, hcA, hcB, hη, by simp only [ν] at hην; linarith,
    hη₃, fun s hs hcs => ?_⟩
  linarith [hmle s ⟨hs, hcs⟩]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The homotopy from the path in the disc to a parallel of the closing piece, with the tube
coordinates of its end. -/
private theorem exists_parallel_homotopy (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (he : IsArcEnds b O κ t₁ ℓ P₀ P₁) (ht₁' : t₁ ≤ 1 / 16) {σ σ₂ σ₄ σ₃ δ d tA η : ℝ}
    (hl : IsArcLevels b D O κ χ t₁ ℓ σ σ₂ σ₄ σ₃ δ d tA η) (hσR : σ ≤ R)
    (hgermσ : ∀ t, t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 → coreCoord κ b t ∈ coordBox σ)
    {tb : ℝ} {ℓg zg : ℝ → ℂ} {cg τg : ℝ → ℝ} (htb : 0 < tb) (htbA : tb < tA)
    (hc : IsArcClosing (coreCoord κ b) t₁ tb tA η ℓ ℓg zg cg τg)
    {Ψ : ℝ × ℂ → S × ℝ} {ε : ℝ} (hε : 0 < ε) (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ p)
    (hmid : ∀ t ∈ Icc tb (1 - tb), Ψ (t, 0) = b (t, 0))
    (haxis : ∀ τ ∈ Icc (1 - tA) (1 + tA), ∀ x : ℝ, |x| < 1 →
      Ψ (τ, (x : ℂ)) = χ (zg τ + (ε * x : ℝ), cg τ))
    {α β : ℝ} (hα : α = 1 - (tA + tb) / 2) (hβ : β = 1 + (tA + tb) / 2) :
    ∃ K : ℝ × ℝ → S × ℝ, ContinuousOn K (Icc 0 1 ×ˢ univ) ∧
      (∀ s, K (0, s) = D (rimPath δ d s)) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, K (a, 0) = Ψ (1 - δ, 0) ∧ K (a, 1) = Ψ (δ, 0)) ∧
      (∀ s, s ∉ Ioo (1 / 3 : ℝ) (2 / 3) → ∃ (t : ℝ) (v : ℂ), |t - 1| < 1 / 8 ∧
        (∀ k : ℤ, t + k ∉ Ioo α β) ∧ ‖v‖ ≤ 1 / 2 ∧ Ψ (t, v) = K (1, s)) ∧
      (∀ s ∈ Icc (1 / 3 : ℝ) (2 / 3), ∃ τ x : ℝ, |τ - 1| < 1 / 8 ∧
        τ ∈ Ioo (β - 1) (α + 1) ∧ 0 < x ∧ x ≤ 1 / 2 ∧ Ψ (τ, (x : ℂ)) = K (1, s) ∧
        (s ∉ Ioo (1 / 3 : ℝ) (2 / 3) → ∀ k : ℤ, τ + k ∉ Ioo α β)) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ s, ∃ p ∈ coordBox σ₂, K (a, s) = χ p ∧
        (s ∈ Ioo (0 : ℝ) 1 → p.1 ≠ ℓ p.2 ∧ p.1 ≠ ℓg p.2) := by
  classical
  let G := coreCoord κ b
  have hχG : ∀ t, t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 → χ (G t) = b (t, 0) := by
    rintro t (ht | ht)
    · exact (h.toCoord_mem _ (he.germ₀ t ht).1).2
    · exact (h.toCoord_mem _ (he.germ₁ t ht).1).2
  obtain ⟨hσ₂, hσ₂σ, -, hσ₄, hσ₄ν, hσ₄L, hσ₄R, hℓν, hσ₃, hσ₃', -, hδ, hδt, hδ16, hd, hd1, hP, hPc,
    hzne, hP0, hP1, htA, htAδ, htAL, htAR, hcA, hcB, hη, hη2, -, hfar⟩ := hl
  set P := rimPath δ d
  set ν := σ₂ / 30
  have hν : 0 < ν := by positivity
  have hην : η ≤ ν / 4 := by simp only [ν]; linarith
  set cL := (G (1 - t₁)).2
  set cR := (G t₁).2
  set cA := (G (1 - tA)).2
  set cB := (G tA).2
  let z : ℝ → ℂ := fun s => (κ (D (P s))).1
  let c : ℝ → ℝ := fun s => (κ (D (P s))).2
  have hcbox : ∀ s, c s ∈ Ioo (-σ₄) (1 + σ₄) := fun s => (hP s).2.2.1
  have hzc : ∀ s, χ (z s, c s) = D (P s) := fun s => (h.toCoord_mem _ (hP s).1).2
  have hc0 : c 0 < cA := by
    simp only [c, hP0]
    exact he.mono₁ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hc1 : cB < c 1 := by
    simp only [c, hP1]
    exact he.mono₀ ⟨htA.le, by linarith⟩ ⟨hδ.le, hδt.le⟩ htAδ
  have hcgA : cg (1 - tA) = cA :=
    congrArg Prod.snd (hc.left (1 - tA) ⟨by linarith, by linarith⟩)
  have hcgB : cg (1 + tA) = cB := by
    have := congrArg Prod.snd (hc.right (1 + tA) ⟨by linarith, by linarith⟩)
    rwa [add_sub_cancel_left] at this
  -- the interval of angles of the closing piece
  have hfree : ∀ t : ℝ, |t - 1| < 1 / 8 → t ≤ α ∨ β ≤ t → ∀ k : ℤ, t + k ∉ Ioo α β := by
    intro t ht htαβ k hk
    rw [abs_lt] at ht
    rw [hα, hβ] at htαβ hk
    simp only [mem_Ioo] at hk
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      linarith [hk.1]
    · rcases htαβ with h' | h' <;> norm_num at hk <;> linarith [hk.1, hk.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith [hk.2]
  have hboxR : ∀ {p : ℂ × ℝ}, p ∈ coordBox σ → p ∈ arcBox R := fun hp =>
    ⟨hp.1, hp.2.1.trans_le hσR⟩
  obtain ⟨εu, hεu, hnear⟩ := exists_near_ends
    (J := {t : ℝ | |t - 1| < 1 / 8 ∧ (t < α ∨ β < t)})
    ((isOpen_lt (f := fun t : ℝ => |t - 1|) (by fun_prop) continuous_const).inter
      (isOpen_Iio.union isOpen_Ioi))
    h he.continuous_graph hΨd
    (K := Icc cL cA ∪ Icc cB cR) (isCompact_Icc.union isCompact_Icc) fun e hee => by
    rcases hee with hee | hee
    · obtain ⟨t, ht, hG⟩ := he.point₁ e ⟨hee.1, hee.2.trans hcA.le⟩
      rw [← hG]
      have htA' : t ≤ 1 - tA := not_lt.1 fun hlt => by
        have := he.mono₁ ⟨by linarith, by linarith⟩ ht hlt
        simp only [hG] at this
        linarith [hee.2]
      refine ⟨hboxR (hgermσ t (Or.inr ht)), t, ⟨abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        Or.inl (by rw [hα]; linarith)⟩, ?_⟩
      rw [hχG t (Or.inr ht), hmid t ⟨by linarith [ht.1], by linarith⟩]
    · obtain ⟨t, ht, hG⟩ := he.point₀ e ⟨hcB.le.trans hee.1, hee.2⟩
      rw [← hG]
      have htA' : tA ≤ t := not_lt.1 fun hlt => by
        have := he.mono₀ ht ⟨htA.le, by linarith⟩ hlt
        simp only [hG] at this
        linarith [hee.1]
      refine ⟨hboxR (hgermσ t (Or.inl ht)), t + 1, ⟨abs_lt.2 ⟨by linarith [ht.1],
        by linarith [ht.2]⟩, Or.inr (by rw [hβ]; linarith)⟩, ?_⟩
      rw [hχG t (Or.inl ht), hper, hmid t ⟨by linarith, by linarith [ht.2]⟩]
  -- the scale and the homotopy
  obtain ⟨κ', hκ', hκ'1, hκ'u, hκ'x⟩ : ∃ κ' > 0, κ' ≤ 1 ∧ κ' * (4 * ν) < εu ∧ κ' * ν ≤ ε / 2 := by
    have hpos : 0 < min 1 (min (εu / (5 * ν)) (ε / (2 * ν))) :=
      lt_min one_pos (lt_min (by positivity) (by positivity))
    refine ⟨_, hpos, min_le_left _ _, ?_, ?_⟩
    · have := ((min_le_right 1 _).trans (min_le_left (εu / (5 * ν)) (ε / (2 * ν))))
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    · have := ((min_le_right 1 _).trans (min_le_right (εu / (5 * ν)) (ε / (2 * ν))))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  obtain ⟨H, e, w, hHc, hec, -, hH0, hH1, hfix, heI, hwn, hwmid, heout, -, hHν⟩ :=
    ArcModel.exists_rim_homotopy (κ := 1) (κ' := κ') (ρ := ν) he.continuous_graph
        hc.continuous_graph
      hPc.fst hPc.snd hcA hcB he.graph_segment he.graph_pos hc.graph_out hc.above one_pos le_rfl
      hκ' hκ'1 hν (by linarith) (fun s => (h.toCoord_mem _ (hP s).1).1.1) hzne
      (fun s => (hP s).2.2.2.1) (fun s => (hP s).2.2.2.2.1) (fun s => (hP s).2.2.2.2.2)
      fun s hs hcs => by
        rw [one_mul]
        linarith [hfar s (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hcs)]
  have hcA₄ : cA ∈ Ioo (-σ₄) (1 + σ₄) := ⟨by linarith, by linarith⟩
  have hcB₄ : cB ∈ Ioo (-σ₄) (1 + σ₄) := ⟨by linarith, by linarith⟩
  have heσ : ∀ s, e s ∈ Ioo (-σ₄) (1 + σ₄) := fun s => by
    rcases heI s with h' | h'
    · exact ordConnected_Ioo.uIcc_subset (hcbox s) hcA₄ h'
    · exact ordConnected_Ioo.uIcc_subset (hcbox s) hcB₄ h'
  have hgn : ∀ u ∈ Ioo (-σ₄) (1 + σ₄), ‖ℓg u‖ ≤ ν + η := fun u hu => by
    by_cases hg : ℓg u = ℓ u
    · rw [hg]
      linarith [hℓν u hu]
    · linarith [(hc.above u hg).2, norm_le_norm_add_norm_sub' (ℓg u) (ℓ u), hℓν u hu]
  have hHbox : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → H p ∈ coordBox σ₂ := by
    rintro ⟨a, s⟩ ha
    obtain ⟨h1, h2, h3, -⟩ := hHν a ha s
    have h4 : (H (a, s)).2 ∈ Ioo (-σ₄) (1 + σ₄) :=
      ordConnected_Ioo.uIcc_subset (hcbox s) (heσ s) h1
    refine ⟨h2, h3.trans_lt ?_, ?_, ?_⟩
    · have := hℓν _ (hcbox s)
      have := hℓν _ (heσ s)
      have := hℓν _ h4
      have := hgn _ (heσ s)
      have := (hP s).2.1
      simp only [ν] at *
      linarith
    · simp only [ν] at hσ₄ν
      linarith [h4.1]
    · simp only [ν] at hσ₄ν
      linarith [h4.2]
  let K : ℝ × ℝ → S × ℝ := fun p => χ (H p)
  have hKc : ContinuousOn K (Icc 0 1 ×ˢ univ) :=
    h.contMDiffOn_ofCoord.continuousOn.comp hHc.continuousOn fun p hp =>
      hboxR (coordBox_subset hσ₂σ (hHbox p hp.1))
  have hends : ∀ a ∈ Icc (0 : ℝ) 1, K (a, 0) = Ψ (1 - δ, 0) ∧ K (a, 1) = Ψ (δ, 0) := by
    intro a _
    constructor
    · have hz0 : z 0 = ℓ (c 0) := by
        simp only [z, c, hP0]
        exact (he.graph _ (Or.inr ⟨by linarith, by linarith⟩)).symm
      show χ (H (a, 0)) = _
      rw [hfix 0 (Or.inl ⟨by norm_num, hc0.le⟩) hz0 a, show (z 0, c 0) = G (1 - δ) from hP0,
        hχG _ (Or.inr ⟨by linarith, by linarith⟩), hmid _ ⟨by linarith, by linarith⟩]
    · have hz1 : z 1 = ℓ (c 1) := by
        simp only [z, c, hP1]
        exact (he.graph _ (Or.inl ⟨hδ.le, hδt.le⟩)).symm
      show χ (H (a, 1)) = _
      rw [hfix 1 (Or.inr ⟨by norm_num, hc1.le⟩) hz1 a, show (z 1, c 1) = G δ from hP1,
        hχG _ (Or.inl ⟨hδ.le, hδt.le⟩), hmid _ ⟨by linarith, by linarith⟩]
  have heout' : ∀ s, s ∉ Ioo (1 / 3 : ℝ) (2 / 3) → e s ≤ cA ∨ cB ≤ e s := by
    have hcl : IsClosed {s : ℝ | e s ≤ cA ∨ cB ≤ e s} :=
      (isClosed_le hec continuous_const).union (isClosed_le continuous_const hec)
    intro s hs
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
    rcases hs with hs | hs
    · have hsub : Iio (1 / 3 : ℝ) ⊆ {s | e s ≤ cA ∨ cB ≤ e s} := fun r hr =>
        heout r fun h' => by linarith [h'.1, show r < 1 / 3 from hr]
      exact hcl.closure_subset_iff.2 hsub (by rw [closure_Iio]; exact hs)
    · have hsub : Ioi (2 / 3 : ℝ) ⊆ {s | e s ≤ cA ∨ cB ≤ e s} := fun r hr =>
        heout r fun h' => by linarith [h'.2, show (2 / 3 : ℝ) < r from hr]
      exact hcl.closure_subset_iff.2 hsub (by rw [closure_Ioi]; exact hs)
  have houter : ∀ s, s ∉ Ioo (1 / 3 : ℝ) (2 / 3) → ∃ (t : ℝ) (v : ℂ), |t - 1| < 1 / 8 ∧
      (∀ k : ℤ, t + k ∉ Ioo α β) ∧ ‖v‖ ≤ 1 / 2 ∧ Ψ (t, v) = K (1, s) := by
    intro s hs
    have hg : ℓg (e s) = ℓ (e s) := hc.graph_out _ (heout' s hs)
    have hH : H (1, s) = (ℓ (e s) + (κ' : ℂ) * w s, e s) := by rw [hH1, hg]
    have hwν : ‖w s‖ ≤ 4 * ν := by
      have := hwn s
      have := hℓν _ (hcbox s)
      have := hℓν _ (heσ s)
      have := (hP s).2.1
      linarith
    obtain ⟨t, v, ⟨ht, ht'⟩, hv, hev⟩ := hnear ((κ' : ℂ) * w s)
      (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ'.le]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwν hκ'.le) hκ'u)
      (e s) (by
        rcases heout' s hs with h' | h'
        · exact Or.inl ⟨by linarith [(heσ s).1], h'⟩
        · exact Or.inr ⟨h', by linarith [(heσ s).2]⟩)
      (hH ▸ hboxR (coordBox_subset hσ₂σ (hHbox (1, s) ⟨zero_le_one, le_rfl⟩)))
    exact ⟨t, v, ht, hfree t ht (ht'.imp le_of_lt le_of_lt), hv.le,
      hev.trans (congrArg χ hH.symm)⟩
  have hinner : ∀ s ∈ Icc (1 / 3 : ℝ) (2 / 3), ∃ τ x : ℝ, |τ - 1| < 1 / 8 ∧
      τ ∈ Ioo (β - 1) (α + 1) ∧ 0 < x ∧ x ≤ 1 / 2 ∧ Ψ (τ, (x : ℂ)) = K (1, s) ∧
      (s ∉ Ioo (1 / 3 : ℝ) (2 / 3) → ∀ k : ℤ, τ + k ∉ Ioo α β) := by
    intro s hs
    have hcs := (hP s).2.2.2.2.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have heAB : e s ∈ Icc cA cB := by
      have hcs' : c s ∈ Icc cA cB := ⟨by linarith [hcs.1], by linarith [hcs.2]⟩
      rcases heI s with h' | h'
      · exact ordConnected_Icc.uIcc_subset hcs' ⟨le_rfl, by linarith⟩ h'
      · exact ordConnected_Icc.uIcc_subset hcs' ⟨by linarith, le_rfl⟩ h'
    obtain ⟨hτ, hcgτ⟩ := hc.apply_inv _ heAB
    have hx : κ' * ν / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
    have hτ8 : |τg (e s) - 1| < 1 / 8 := abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨τg (e s), κ' * ν / ε, hτ8,
      ⟨by rw [hβ]; linarith [hτ.1], by rw [hα]; linarith [hτ.2]⟩, by positivity, hx,
      ?_, fun hs' => hfree _ hτ8 ?_⟩
    · rw [haxis _ hτ _ (by rw [abs_of_pos (by positivity)]; linarith)]
      show χ _ = χ (H (1, s))
      rw [hH1, hc.graph _ heAB, hcgτ, hwmid s hs, mul_div_cancel₀ _ hε.ne']
      push_cast
      rfl
    · rcases heout' s hs' with h' | h'
      · left
        have : τg (e s) = 1 - tA := by
          rw [show e s = cA from le_antisymm h' heAB.1, ← hcgA,
            hc.inv_apply _ ⟨le_rfl, by linarith⟩]
        rw [hα]
        linarith
      · right
        have : τg (e s) = 1 + tA := by
          rw [show e s = cB from le_antisymm heAB.2 h', ← hcgB,
            hc.inv_apply _ ⟨by linarith, le_rfl⟩]
        rw [hβ]
        linarith
  exact ⟨K, hKc, fun s => (congrArg χ (hH0 s)).trans (hzc s), hends, houter, hinner,
    fun a ha s => ⟨H (a, s), hHbox (a, s) ha, rfl, (hHν a ha s).2.2.2⟩⟩

/-- The arc spanning a disc with its segment moves next to the segment, with the coordinates of
the ends given. -/
private theorem exists_diffeotopy_of_ends [T2Space S] [SecondCountableTopology S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (he : IsArcEnds b O κ t₁ ℓ P₀ P₁) (ht₁ : 0 < t₁) (ht₁' : t₁ ≤ 1 / 16)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hinj : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p))
    (hbinj : InjOn b bandRect)
    (hbd : ∀ p ∈ bandRect, b p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1)
    (hne : h₀ ≠ h₁) (hb₀ : b (0, 0) = (x₀, h₀)) (hb₁ : b (1, 0) = (x₀, h₁))
    (hDc : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1))
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, D (t, 1) = b (t, 0) ∧ (D (t, 0)).1 = x₀)
    (hside : ∀ u ∈ Icc (0 : ℝ) 1, D (0, u) = b (0, 0) ∧ D (1, u) = b (1, 0))
    (hDinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      D p = D p' → p = p' ∨ (p.1 = p'.1 ∧ (p.1 = 0 ∨ p.1 = 1)))
    {X U : Set (S × ℝ)} (hX : IsClosed X) (hU : IsOpen U)
    (hDX : Disjoint (D '' (Icc 0 1 ×ˢ Icc 0 1)) X) (hbX : Disjoint (b '' bandRect) X)
    {σ : ℝ} (hσ : 0 < σ) (hσR : σ ≤ R) (hσU : ∀ p ∈ coordBox σ, χ p ∈ U ∧ χ p ∉ X)
    (hgermσ : ∀ t, t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 → coreCoord κ b t ∈ coordBox σ) :
    ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ u, ∀ x ∈ X, Φ u x = x) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Φ 1 (b (t, 0)) ∈ U := by
  classical
  let G := coreCoord κ b
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect :=
    fun t ht => ⟨ht, by norm_num, by norm_num⟩
  have hχG : ∀ t, t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 → χ (G t) = b (t, 0) := by
    rintro t (ht | ht)
    · exact (h.toCoord_mem _ (he.germ₀ t ht).1).2
    · exact (h.toCoord_mem _ (he.germ₁ t ht).1).2
  have hγc : ContinuousOn (fun t : ℝ => b (t, 0)) (Icc 0 1) :=
    hb.continuousOn.comp (by fun_prop) fun t ht => hin t ht
  obtain ⟨σ₂, σ₄, σ₃, δ, d, tA, η, hl⟩ :=
    exists_arcLevels h he ht₁ ht₁' hb hbd hne hb₀ hb₁ hDc htop hside hDinj hσ
  obtain ⟨hσ₂, hσ₂σ, hσ₂avoid, hσ₄, hσ₄ν, -, -, -, hσ₃, hσ₃', hσ₃avoid, hδ, hδt, hδ16, hd, hd1,
    hP, -, -, -, -, htA, htAδ, htAL, htAR, -, -, hη, hη2, hη₃, -⟩ := id hl
  set cA := (G (1 - tA)).2
  set cB := (G tA).2
  have hofftop : ∀ q ∈ Icc δ (1 - δ) ×ˢ Ico d 1, ∀ t ∈ Icc (0 : ℝ) 1, D q ≠ b (t, 0) := by
    intro q hq t ht e
    rw [← (htop t ht).1] at e
    rcases hDinj q ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], hq.2.2.le⟩
      (t, 1) ⟨ht, zero_le_one, le_rfl⟩ e with e' | ⟨-, e' | e'⟩
    · linarith [hq.2.2, show q.2 = 1 from congrArg Prod.snd e']
    · linarith [hq.1.1]
    · linarith [hq.1.2]
  obtain ⟨tb, ℓg, zg, cg, τg, htb, htbA, hc⟩ := exists_arcClosing htA (show tA < t₁ by linarith)
    (by linarith : t₁ ≤ 1 / 4) hη (he.contDiffOn₀.mono Ioo_subset_Icc_self)
    (he.contDiffOn₁.mono Ioo_subset_Icc_self) he.contDiffOn₀.continuousOn
        he.contDiffOn₁.continuousOn he.deriv₀ he.deriv₁ he.zero he.one
    he.re_pos₀ he.re_pos₁ he.continuous_graph he.graph_segment he.graph
  have hAmem : ∀ τ ∈ Icc (1 - tA) (1 + tA), τ ∈ Ioo (1 - t₁) (1 + t₁) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hcgA : cg (1 - tA) = cA :=
    congrArg Prod.snd (hc.left (1 - tA) ⟨by linarith, by linarith⟩)
  have hcgB : cg (1 + tA) = cB := by
    have := congrArg Prod.snd (hc.right (1 + tA) ⟨by linarith, by linarith⟩)
    rwa [add_sub_cancel_left] at this
  have hcgm : MonotoneOn cg (Icc (1 - tA) (1 + tA)) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hc.contDiffOn.continuousOn.snd.mono hAmem) fun τ hτ =>
        hc.deriv_pos τ (hAmem τ (interior_subset hτ))).monotoneOn
  have hcgI : ∀ τ ∈ Icc (1 - tA) (1 + tA), cg τ ∈ Icc cA cB := fun τ hτ =>
    ⟨hcgA ▸ hcgm ⟨le_rfl, by linarith⟩ hτ hτ.1, hcgB ▸ hcgm hτ ⟨by linarith, le_rfl⟩ hτ.2⟩
  have hclose : ∀ τ ∈ Icc (1 - tb) (1 + tb), τ ∈ Icc (1 - tA) (1 + tA) ∧
      (zg τ, cg τ) ∈ coordBox σ₃ := by
    intro τ hτ
    have hτ' : τ ∈ Icc (1 - tA) (1 + tA) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact ⟨hτ', (hc.re_pos τ (hAmem τ hτ')).le, (hc.small τ hτ).trans_lt (by linarith),
      by linarith [(hcgI τ hτ').1], by linarith [(hcgI τ hτ').2]⟩
  have h₃₂ : σ₃ ≤ σ₂ := by linarith
  obtain ⟨Ψ, ε, hε, hper, hΨd, hΨi, hΨV, hmid, haxis, hlegs⟩ := h.exists_arcTube o hb hinj hbinj
    hbd htb htbA (show tA < t₁ by linarith) (by linarith : t₁ ≤ 1 / 4) he.germ₀ he.germ₁ he.graph hc
    (show η < R by linarith)
    (fun τ hτ => hσ₂avoid _
      (coordBox_subset h₃₂ (hclose τ hτ).2))
    hX.isOpen_compl
    (fun t ht => disjoint_left.1 hbX
      (mem_image_of_mem _ (hin t ⟨by linarith [ht.1], by linarith [ht.2]⟩)))
    (fun τ hτ => (hσU _ (coordBox_subset (h₃₂.trans hσ₂σ) (hclose τ hτ).2)).2)
  have hΨclose : ∀ τ ∈ Icc (1 - tb) (1 + tb), Ψ (τ, 0) = χ (zg τ, cg τ) := fun τ hτ => by
    simpa using haxis τ (hclose τ hτ).1 0 (by simp)
  have hboxR : ∀ {p : ℂ × ℝ}, p ∈ coordBox σ → p ∈ arcBox R := fun hp =>
    ⟨hp.1, hp.2.1.trans_le hσR⟩
  -- the disc
  obtain ⟨α, hα⟩ : ∃ α, α = 1 - (tA + tb) / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = 1 + (tA + tb) / 2 := ⟨_, rfl⟩
  obtain ⟨K, hKc, hK0, hends, houter, hinner, hKp⟩ := exists_parallel_homotopy h he ht₁' hl hσR
    hgermσ htb htbA hc hε hper hΨd hmid haxis hα hβ
  -- the knot
  have hknot : ∀ t : ℝ, (∃ u ∈ Icc tb (1 - tb), Ψ (t, 0) = b (u, 0)) ∨
      ∃ τ ∈ Icc (1 - tb) (1 + tb), Ψ (t, 0) = χ (zg τ, cg τ) := by
    intro t
    have h0 := Int.fract_nonneg (t - tb)
    have h1 := Int.fract_lt_one (t - tb)
    have he' : Ψ (tb + Int.fract (t - tb), 0) = Ψ (t, 0) := by
      have := ((show Periodic (fun t => Ψ (t, 0)) 1 from fun t => hper t 0).int_mul
        ⌊t - tb⌋) (tb + Int.fract (t - tb))
      simp only [mul_one] at this
      rw [← this, Int.fract]
      ring_nf
    rw [← he']
    rcases le_or_gt (tb + Int.fract (t - tb)) (1 - tb) with h' | h'
    · exact Or.inl ⟨_, ⟨by linarith, h'⟩, hmid _ ⟨by linarith, h'⟩⟩
    · exact Or.inr ⟨_, ⟨h'.le, by linarith⟩, hΨclose _ ⟨h'.le, by linarith⟩⟩
  obtain ⟨F, T, v, p, q, hF, hFZ, hT, hv, hT1, hvper, hv1, hrim, hpq, hqp, hreal, hone, hout⟩ :=
    exists_rim_of_homotopy hper hΨd hΨi hδ hδ16 hd1 hd.le (α := α) (β := β)
      (show β - 1 < δ by rw [hβ]; linarith) (show 1 - δ < α by rw [hα]; linarith) hDc
      (fun t ht => by
        rw [(htop t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1,
          hmid t ⟨by linarith [ht.1], by linarith [ht.2]⟩])
      hKc hK0 hends houter hinner
      (Z := {y | y ∈ X ∨ y ∈ (fun t => b (t, 0)) '' Icc (0 : ℝ) 1 ∨ ∃ t, y = Ψ (t, 0)})
      (fun q hq => by
        rintro (h' | ⟨t, ht, h'⟩ | ⟨t, h'⟩)
        · exact disjoint_left.1 hDX
            ⟨q, ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], hq.2.2.le⟩,
              rfl⟩ h'
        · exact hofftop q hq t ht h'.symm
        · rcases hknot t with ⟨u, hu, hu'⟩ | ⟨τ, hτ, hτ'⟩
          · exact hofftop q hq u ⟨by linarith [hu.1], by linarith [hu.2]⟩ (h'.trans hu')
          · exact hσ₃avoid _ (hclose τ hτ).2
              ⟨q, ⟨hq.1, hq.2.1, hq.2.2.le⟩, h'.trans hτ'⟩)
      (fun a ha s hs => by
        obtain ⟨y, hbox, hKy, hne'⟩ := hKp a ha s
        rw [hKy]
        have hκH : κ (χ y) = y :=
          (h.ofCoord_mem _ (hboxR (coordBox_subset hσ₂σ hbox))).2
        have hcore : ∀ t ∈ Icc (0 : ℝ) 1, b (t, 0) ≠ χ y := by
          intro t ht e'
          by_cases htm : t ∈ Icc t₁ (1 - t₁)
          · exact hσ₂avoid _ hbox ⟨t, htm, e'⟩
          have ht' : t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 := by
            rw [mem_Icc, not_and_or, not_le, not_le] at htm
            exact htm.imp (fun h' => ⟨ht.1, h'.le⟩) fun h' => ⟨h'.le, ht.2⟩
          have hG : G t = y := (congrArg κ e').trans hκH
          have := he.graph t ht'
          rw [show coreCoord κ b t = y from hG] at this
          exact (hne' hs).1 this.symm
        rintro (h' | ⟨t, ht, h'⟩ | ⟨t, h'⟩)
        · exact (hσU _ (coordBox_subset hσ₂σ hbox)).2 h'
        · exact hcore t ht h'
        · rcases hknot t with ⟨u, hu, hu'⟩ | ⟨τ, hτ, hτ'⟩
          · exact hcore u ⟨by linarith [hu.1], by linarith [hu.2]⟩ (h'.trans hu').symm
          · have hG : y = (zg τ, cg τ) := by
              rw [← hκH, show χ y = χ (zg τ, cg τ) from h'.trans hτ',
                (h.ofCoord_mem _ (hboxR (coordBox_subset (h₃₂.trans hσ₂σ) (hclose τ hτ).2))).2]
            refine (hne' hs).2 ?_
            rw [hG]
            show zg τ = ℓg (cg τ)
            rw [hc.graph _ (hcgI τ (hclose τ hτ).1), hc.inv_apply τ (hclose τ hτ).1])
  refine exists_isInteriorDiffeotopy_of_rim (by simp) hper hΨd hΨi hX
    (fun p hp => (hΨV p hp).2) hγc htb (by linarith) hmid hlegs hU
    (fun t ht => by
      rw [hΨclose t ht]
      exact (hσU _ (coordBox_subset (h₃₂.trans hσ₂σ) (hclose t ht).2)).1)
    (fun t ht => by
      have ht' : t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 := ht.imp
        (fun h' => ⟨h'.1, by linarith [h'.2]⟩) fun h' => ⟨by linarith [h'.1], h'.2⟩
      rw [← hχG t ht']
      exact (hσU _ (hgermσ t ht')).1)
    (show α < 1 - tb by rw [hα]; linarith) (show 1 + tb < β by rw [hβ]; linarith)
    (show β < α + 1 by rw [hα, hβ]; linarith) hF (fun z hz => ?_) hT hv hT1 hvper hv1 hrim
    hpq hqp hreal hone hout
  have := hFZ z hz
  simp only [mem_ofPred_eq, not_or, not_exists] at this
  exact this

/-- **An arc spanning a disc with a vertical segment moves next to the segment.**  Let the two
ends of the core of a band lie over one boundary point at different heights, and let the core
bound, with the segment between them, a disc which misses the closed set `X`.  Then an interior
diffeotopy fixing `X` moves the core into any given neighbourhood `U` of the segment. -/
theorem exists_isInteriorDiffeotopy_core_mem [T2Space S] [SecondCountableTopology S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hinj : ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p))
    (hbinj : InjOn b bandRect)
    (hbd : ∀ p ∈ bandRect, b p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1)
    {x₀ : S} (hvert : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (b (t, s)).1 = x₀)
    (hne : (b (0, 0)).2 ≠ (b (1, 0)).2) {D : ℝ × ℝ → S × ℝ}
    (hDc : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1))
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, D (t, 1) = b (t, 0) ∧ (D (t, 0)).1 = x₀)
    (hside : ∀ u ∈ Icc (0 : ℝ) 1, D (0, u) = b (0, 0) ∧ D (1, u) = b (1, 0))
    (hDinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      D p = D p' → p = p' ∨ (p.1 = p'.1 ∧ (p.1 = 0 ∨ p.1 = 1)))
    {X : Set (S × ℝ)} (hX : IsClosed X) (hDX : Disjoint (D '' (Icc 0 1 ×ˢ Icc 0 1)) X)
    (hbX : Disjoint (b '' bandRect) X) {U : Set (S × ℝ)} (hU : IsOpen U)
    (hseg : ∀ u ∈ uIcc (b (0, 0)).2 (b (1, 0)).2, (x₀, u) ∈ U) :
    ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ u, ∀ x ∈ X, Φ u x = x) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Φ 1 (b (t, 0)) ∈ U := by
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, (b (0, 0)).2 = h₀ := ⟨_, rfl⟩
  obtain ⟨h₁, hh₁⟩ : ∃ h₁, (b (1, 0)).2 = h₁ := ⟨_, rfl⟩
  rw [hh₀, hh₁] at hne hseg
  have hb₀ : b (0, 0) = (x₀, h₀) :=
    Prod.ext (hvert 0 (Or.inl rfl) 0 ⟨by norm_num, by norm_num⟩) hh₀
  have hb₁ : b (1, 0) = (x₀, h₁) :=
    Prod.ext (hvert 1 (Or.inr rfl) 0 ⟨by norm_num, by norm_num⟩) hh₁
  obtain ⟨hbot, -⟩ := exists_bottom_eq hne (γ := fun t : ℝ => D (t, 0))
    (hDc.comp (by fun_prop) fun t ht => ⟨ht, le_rfl, zero_le_one⟩) (fun t ht => (htop t ht).2)
    (by rw [(hside 0 ⟨le_rfl, zero_le_one⟩).1, hb₀]) (by rw [(hside 0 ⟨le_rfl, zero_le_one⟩).2,
        hb₁])
    fun t ht t' ht' e => by
      rcases hDinj (t, 0) ⟨ht, le_rfl, zero_le_one⟩ (t', 0) ⟨ht', le_rfl, zero_le_one⟩ e with
        e' | e'
      · exact congrArg Prod.fst e'
      · exact e'.1
  obtain ⟨R, O, κ, χ, t₁, σ, ℓ, P₀, P₁, h, he, ht₁, ht₁', hσ, hσR, hσW, hgerm⟩ :=
    exists_arcEnds hb hinj hbd hvert hb₀ hb₁ hne (hU.inter hX.isOpen_compl) fun u hu => by
      refine ⟨hseg _ ?_, fun hmem => ?_⟩
      · rcases le_total h₀ h₁ with h' | h'
        · rw [uIcc_of_le h']
          constructor <;> nlinarith [hu.1, hu.2]
        · rw [uIcc_of_ge h']
          constructor <;> nlinarith [hu.1, hu.2]
      · obtain ⟨t, ht, he⟩ := hbot u hu
        exact disjoint_left.1 hDX ⟨(t, 0), ⟨ht, le_rfl, zero_le_one⟩, he⟩ hmem
  exact exists_diffeotopy_of_ends o h he ht₁ ht₁' hb hinj hbinj hbd hne hb₀ hb₁ hDc htop hside
    hDinj hX hU hDX hbX hσ hσR (fun p hp => hσW p hp) hgerm

end Skein

end
