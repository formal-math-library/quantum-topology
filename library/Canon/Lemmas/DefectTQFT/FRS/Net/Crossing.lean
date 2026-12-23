/-
Transversal crossings of a net with the circle of a disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Move

/-!
# Crossings of a circle

* `DefectTQFT.Net.exists_crossing_of_curve`: a net that is near a point of a circle one regular
  curve, not tangent to the circle there, crosses it cleanly at that point.
* `DefectTQFT.Net.CutsCleanly.of_crossing`: clean crossings are finite in number.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- **A crossing from a curve.** If near the point `p` of the chart of `D` the set `G` is a curve,
smooth and injective on an interval around its parameter `t` and moving there towards or away
from the centre, then `G` is at `p` a star of two rays, one outwards and one inwards. -/
theorem exists_crossing_of_curve (D : Disc X) {G U : Set X} {p : X} (hp : p ∈ D.chart.source)
    (hU : U ∈ 𝓝 p) {γ : ℝ → Plane} {t w : ℝ} (hw : 0 < w)
    (hs : ContDiffOn ℝ ∞ γ (Icc (t - w) (t + w))) (hinj : InjOn γ (Icc (t - w) (t + w)))
    (hupper : ∀ s ∈ Icc (t - w) (t + w), γ s ∈ upper) (ht : γ t = D.coord p)
    (hG : ∀ y ∈ U ∩ D.chart.source, y ∈ G ↔ ∃ s ∈ Icc (t - w) (t + w), D.coord y = γ s)
    (hne : ⟪deriv γ t, D.coord p - D.centre⟫ ≠ 0) :
    ∃ (E : Disc X) (θ : Fin 2 → ℝ → ℝ), E.chart = D.chart ∧ E.centrePt = p ∧ IsStar G E θ ∧
      0 < ⟪dir (θ 0 0), D.coord p - D.centre⟫ ∧ ⟪dir (θ 1 0), D.coord p - D.centre⟫ < 0 := by
  obtain ⟨E, hEc, hEcen, hEp⟩ := Disc.exists_centred D.chart_mem hp
  set v := deriv γ t with hv
  set u := D.coord p - D.centre with hu
  have hv0 : v ≠ 0 := fun h => hne (by rw [h, inner_zero_left])
  -- the sign of the outgoing half
  set ε : ℝ := if 0 < ⟪v, u⟫ then 1 else -1 with hε
  have hε1 : ε = 1 ∨ ε = -1 := by rw [hε]; split_ifs <;> simp
  have hεpos : 0 < ε * ⟪v, u⟫ := by
    rw [hε]
    split_ifs with h
    · linarith
    · rcases lt_or_gt_of_ne hne with h' | h'
      · linarith
      · exact absurd h' h
  set σ : Fin 2 → ℝ := ![ε, -ε] with hσ
  have hσ1 : ∀ j, σ j = 1 ∨ σ j = -1 := fun j => by
    fin_cases j <;> rcases hε1 with h | h <;> simp [hσ, h]
  have hmaps : ∀ j, MapsTo (fun s => t + σ j * s) (Icc 0 w) (Icc (t - w) (t + w)) := by
    intro j s hs'
    obtain ⟨h1, h2⟩ := hs'
    rcases hσ1 j with h | h <;> simp only [h, mem_Icc] <;> constructor <;> linarith
  have hder : ∀ j, derivWithin (fun s => γ (t + σ j * s)) (Icc 0 w) 0 = σ j • v := by
    intro j
    have hd : HasDerivAt γ v t :=
      (((hs t ⟨by linarith, by linarith⟩).differentiableWithinAt (by simp)).differentiableAt
        (Icc_mem_nhds (by linarith) (by linarith))).hasDerivAt
    have hl : HasDerivAt (fun s => t + σ j * s) (σ j * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (σ j)).const_add t
    have hc : HasDerivAt (fun s => γ (t + σ j * s)) ((σ j * 1) • v) 0 :=
      HasDerivAt.scomp (h := fun s => t + σ j * s) 0 (by simpa using hd) hl
    rw [hc.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hw 0 (left_mem_Icc.2 hw.le)), mul_one]
  have hσinj : Function.Injective σ := by
    intro j i h
    have : ε ≠ 0 := by rcases hε1 with h | h <;> simp [h]
    fin_cases j <;> fin_cases i <;>
      simp only [hσ, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] at h ⊢ <;>
      exact absurd h (by intro h; apply this; linarith)
  obtain ⟨θ, r₀, hr₀, hr₀E, hdir, hstar⟩ := exists_star_of_curves E (n := 2) two_pos hw
    (γ := fun j s => γ (t + σ j * s))
    (fun j => by
      show γ (t + σ j * 0) = E.centre
      rw [mul_zero, add_zero, ht, hEcen]
      rfl)
    (fun j => hs.comp (by fun_prop) (hmaps j))
    (fun j => by
      rw [hder j]
      rcases hσ1 j with h | h <;> simp [h, hv0])
    (fun j i c hc he => hσinj <| by
      rw [hder j, hder i, smul_smul] at he
      have := smul_left_injective ℝ hv0 he
      rcases hσ1 j with h | h <;> rcases hσ1 i with h' | h' <;> rw [h, h'] at this ⊢ <;>
        linarith)
    (fun j s hs' hd => by
      rw [hEcen, show D.chart.extend (𝓡∂ 2) p = γ t from ht.symm] at hd
      have := hinj (hmaps j (Ioc_subset_Icc_self hs')) ⟨by linarith, by linarith⟩ hd
      rcases hσ1 j with h | h <;> rw [h] at this <;> linarith [hs'.1])
    (fun j s hs' => hupper _ (hmaps j hs'))
    (U := U ∩ D.chart.source) (G := G)
    (hEp ▸ inter_mem hU (D.chart.open_source.mem_nhds hp))
    (fun y hy => by
      have hcd : E.coord y = D.coord y := by rw [Disc.coord, hEc]; rfl
      rw [hG y hy.1, hcd]
      constructor
      · rintro ⟨s, hs', he⟩
        by_cases hts : 0 ≤ ε * (s - t)
        · refine ⟨0, ε * (s - t), ⟨hts, ?_⟩, ?_⟩
          · rcases hε1 with h | h <;> rw [h] <;> linarith [hs'.1, hs'.2]
          · rw [he]
            congr 1
            rcases hε1 with h | h <;> simp [hσ, h]
        · refine ⟨1, -(ε * (s - t)), ⟨by linarith, ?_⟩, ?_⟩
          · rcases hε1 with h | h <;> rw [h] <;> linarith [hs'.1, hs'.2]
          · rw [he]
            congr 1
            rcases hε1 with h | h <;> simp [hσ, h]
      · rintro ⟨j, s, hs', he⟩
        exact ⟨_, hmaps j hs', he⟩)
  refine ⟨E.shrink r₀ hr₀ hr₀E, θ, hEc, hEp, hstar r₀ hr₀ hr₀E le_rfl, ?_, ?_⟩
  · have h := hdir 0
    rw [hder 0, show σ 0 = ε from rfl] at h
    replace h := congrArg (fun z => ⟪z, u⟫) h
    simp only [real_inner_smul_left] at h
    have hn : ε • v ≠ 0 :=
      smul_ne_zero (by rcases hε1 with h' | h' <;> norm_num [h']) hv0
    exact (mul_pos_iff_of_pos_left (norm_pos_iff.2 hn)).1 (h.symm ▸ hεpos)
  · have h := hdir 1
    rw [hder 1, show σ 1 = -ε from rfl] at h
    replace h := congrArg (fun z => ⟪z, u⟫) h
    simp only [real_inner_smul_left] at h
    by_contra hnot
    push Not at hnot
    have : 0 ≤ ‖(-ε) • v‖ * ⟪dir (θ 1 0), u⟫ := mul_nonneg (norm_nonneg _) hnot
    linarith

/-- A transversal crossing is an isolated point of the net on the circle. -/
theorem eventually_notMem_rim {G : Set X} {D E : Disc X} {θ : Fin 2 → ℝ → ℝ} {p : X}
    (hEc : E.chart = D.chart) (hEp : E.centrePt = p) (hp : p ∈ D.rim) (h : IsStar G E θ)
    (hne : ∀ j, ⟪dir (θ j 0), D.coord p - D.centre⟫ ≠ 0) :
    ∀ᶠ y in 𝓝 p, y ∈ G → y ∈ D.rim → y = p := by
  set u := D.coord p - D.centre with hu
  have hcd : ∀ y, E.coord y = D.coord y := fun y => by rw [Disc.coord, hEc]; rfl
  have hcen : E.centre = D.centre + u := by
    have := E.coord_centrePt
    rw [hEp, hcd] at this
    rw [← this, hu, add_sub_cancel]
  have hev : ∀ j, ∀ᶠ ρ in 𝓝 (0 : ℝ), ρ ≠ -2 * ⟪dir (θ j ρ), u⟫ := fun j => by
    have hc : Continuous fun ρ : ℝ => ρ + 2 * ⟪dir (θ j ρ), u⟫ :=
      continuous_id.add (continuous_const.mul
        ((continuous_dir.comp (h.continuous j)).inner continuous_const))
    refine (hc.continuousAt.eventually_ne (y := 0) ?_).mono fun ρ hρ he => hρ (by linarith)
    simp [hne j]
  obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
  set r := min E.radius (e / 2) with hr
  have hr0 : 0 < r := lt_min E.radius_pos (by linarith)
  have hstar := h.shrink hr0 (min_le_left _ _)
  filter_upwards [(E.shrink r hr0 (min_le_left _ _)).isOpen_openPart.mem_nhds (hEp ▸
    (E.shrink r hr0 (min_le_left _ _)).centrePt_mem_openPart)] with y hy hyG hyrim
  have hyc := (E.shrink r hr0 (min_le_left _ _)).openPart_subset_carrier hy
  have hm := (hstar.mem_iff hyc).1 hyG
  rcases mem_insert_iff.1 hm with hm | hm
  · exact E.coord.injOn (by rw [E.coord_source]; exact hy.1)
      (by rw [E.coord_source, hEc]; exact hp.1) (hm.trans (by rw [← hEp, E.coord_centrePt]; rfl))
  · obtain ⟨j, ρ, hρ, hρe⟩ := mem_iUnion.1 hm
    have hyu : D.coord y = D.centre + u + ρ • dir (θ j ρ) := by
      rw [← hcd, ← hcen]
      exact hρe.symm
    have hsq : ‖u + ρ • dir (θ j ρ)‖ ^ 2 = ‖u‖ ^ 2 := by
      have h1 : dist (D.coord y) D.centre = D.radius := mem_sphere.1 hyrim.2
      have h2 : dist (D.coord p) D.centre = D.radius := mem_sphere.1 hp.2
      rw [dist_eq_norm, hyu, add_assoc, add_sub_cancel_left] at h1
      rw [dist_eq_norm, ← hu] at h2
      rw [h1, h2]
    rw [norm_add_sq_real, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm] at hsq
    rcases eq_or_ne ρ 0 with rfl | hρ0
    · refine E.coord.injOn (by rw [E.coord_source]; exact hy.1)
        (by rw [E.coord_source, hEc]; exact hp.1) ?_
      rw [hcd, hcd, hyu, zero_smul, add_zero, hu, add_sub_cancel]
    · refine absurd ?_ (hesub (y := ρ) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
        have : r ≤ e / 2 := min_le_right _ _
        have : ρ ≤ r := hρ.2
        linarith) j)
      have : ρ * (ρ + 2 * ⟪dir (θ j ρ), u⟫) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hρ0
      · linarith

/-- **Clean crossings are finite in number.** -/
theorem CutsCleanly.of_crossing [T2Space X] {M G : Set X} {D : Disc X} (hG : IsClosed G)
    (hM : ∀ p ∈ G ∩ D.rim, p ∉ M)
    (h : ∀ p ∈ G ∩ D.rim, ∃ (E : Disc X) (θ : Fin 2 → ℝ → ℝ), E.chart = D.chart ∧
      E.centrePt = p ∧ IsStar G E θ ∧
      0 < ⟪dir (θ 0 0), D.coord p - D.centre⟫ ∧ ⟪dir (θ 1 0), D.coord p - D.centre⟫ < 0) :
    CutsCleanly M G D := by
  refine ⟨?_, hM, h⟩
  have hc : IsCompact (G ∩ D.rim) :=
    D.isCompact_carrier.of_isClosed_subset (hG.inter D.isClosed_rim)
      (inter_subset_right.trans D.rim_subset_carrier)
  refine hc.finite (isDiscrete_iff_nhdsNE.2 ?_)
  intro p hp
  obtain ⟨E, θ, hEc, hEp, hs, h0, h1⟩ := h p hp
  have hev := eventually_notMem_rim hEc hEp hp.2 hs fun j => by
    fin_cases j
    exacts [h0.ne', h1.ne]
  rw [nhdsWithin, inf_assoc, inf_principal, ← empty_mem_iff_bot, mem_inf_principal]
  filter_upwards [hev] with y hy
  rintro ⟨hyne, hyG, hyr⟩
  exact hyne (hy hyG hyr)

end

end DefectTQFT.Net
