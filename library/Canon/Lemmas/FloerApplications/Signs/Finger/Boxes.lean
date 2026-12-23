/-
Boxes at the crossings of a set with the core of a band.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Charts

/-!
# Boxes in band coordinates

Near a transverse crossing with the core a set meets each horizontal segment of a small box of the
band once, and the point moves continuously with the height.

## Main results

* `FarFloer.Signs.IsBandBox`: such a box.
* `FarFloer.Signs.IsBandBox.mono`: lower boxes are boxes.
* `FarFloer.Signs.exists_bandBox`: they exist in every neighbourhood of the crossing.
-/

noncomputable section

open Set Function Filter Topology Metric Complex FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.CornerChart
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type*}

/-- The box `|u - v| ≤ η`, `|y| ≤ τ` of the band `G`, in which the set `A` is the graph `u = g y`
of a continuous function inside. -/
structure IsBandBox (A : Set S) (G : ℝ × ℝ → S) (v η τ : ℝ) (g : ℝ → ℝ) : Prop where
  /-- The box is shorter than a turn. -/
  width : 0 < η ∧ η < π
  /-- The box lies in the strip. -/
  height : 0 < τ ∧ τ < 1
  /-- The set moves continuously with the height. -/
  continuousOn : ContinuousOn g (Icc (-τ) τ)
  /-- On the core it is the middle. -/
  apply_zero : g 0 = v
  /-- It leaves through the top and bottom. -/
  abs_sub_lt : ∀ y ∈ Icc (-τ) τ, |g y - v| < η
  /-- In the box it is the graph. -/
  mem_iff : ∀ u y, |u - v| ≤ η → |y| ≤ τ → (G (u, y) ∈ A ↔ u = g y)

/-- A lower box is a box. -/
theorem IsBandBox.mono {A : Set S} {G : ℝ × ℝ → S} {v η τ τ' : ℝ} {g : ℝ → ℝ}
    (h : IsBandBox A G v η τ g) (h0 : 0 < τ') (hle : τ' ≤ τ) : IsBandBox A G v η τ' g :=
  have hsub : Icc (-τ') τ' ⊆ Icc (-τ) τ := Icc_subset_Icc (neg_le_neg hle) hle
  ⟨h.width, ⟨h0, hle.trans_lt h.height.2⟩, h.continuousOn.mono hsub, h.apply_zero,
    fun y hy => h.abs_sub_lt y (hsub hy), fun u y hu hy => h.mem_iff u y hu (hy.trans hle)⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Boxes exist**: in every neighbourhood of a crossing with a straightening in which the core is
the imaginary and the set the real axis. -/
theorem exists_bandBox {G : ℝ × ℝ → S} (hG : IsBand G) {A : Set S} {p : S}
    {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening 2 p Ψ) {φ σ : ℝ} (hσ : σ ≠ 0)
    (hcore : ∀ v : ℝ, |v| < 1 → Ψ.symm (v * I) = G (φ + σ * v, 0))
    (hax : ∀ x ∈ Ψ.source, x ∈ A ↔ (Ψ x).im = 0) {U : Set S} (hU : U ∈ 𝓝 (G (φ, 0))) :
    ∃ η τ g, IsBandBox A G φ η τ g ∧
      ∀ u y, |u - φ| ≤ η → |y| ≤ τ → G (u, y) ∈ U := by
  set O : Set (ℝ × ℝ) := G ⁻¹' Ψ.source
  have hOo : IsOpen O := Ψ.open_source.preimage hG.contMDiff.continuous
  set P : ℝ × ℝ → ℂ := fun q => Ψ (G q)
  have hPd : ContDiffOn ℝ 2 P O := contDiffOn_straightening_band hG hΨ
  have haxis : ∀ v : ℝ, |v| < 1 → (φ + σ * v, (0 : ℝ)) ∈ O ∧ P (φ + σ * v, 0) = v * I :=
    fun v hv => by
      have ht : (v : ℂ) * I ∈ Ψ.target := by
        rw [hΨ.target_eq, mem_ball_zero_iff]
        simpa using hv
      refine ⟨show G (φ + σ * v, 0) ∈ Ψ.source from hcore v hv ▸ Ψ.map_target ht, ?_⟩
      simp only [P]
      rw [← hcore v hv, Ψ.right_inv ht]
  have hφO : (φ, (0 : ℝ)) ∈ O := by simpa using (haxis 0 (by norm_num)).1
  -- the height over the real axis, directed along the core
  set f : ℝ × ℝ → ℝ := fun q => σ * (P q).im
  set f' : ℝ × ℝ → ℝ := fun q => σ * (fderiv ℝ P q (1, 0)).im
  have hfd : ∀ u y, (u, y) ∈ O → HasDerivAt (fun u => f (u, y)) (f' (u, y)) u := fun u y hq => by
    have e := ((hPd.contDiffAt (hOo.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u e).const_mul σ
  have hfc : ContinuousOn f O :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hPd.continuousOn)
  have hf'c : ContinuousOn f' O := continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
    ((hPd.continuousOn_fderiv_of_isOpen hOo (by norm_num)).clm_apply continuousOn_const))
  have hf'0 : f' (φ, 0) = 1 := by
    refine (hfd φ 0 hφO).unique ((hasDerivAt_id φ).sub_const φ |>.congr_of_eventuallyEq ?_)
    filter_upwards [(show Continuous fun u => |(u - φ) / σ| by fun_prop).continuousAt.eventually_lt
      continuousAt_const (show |(φ - φ) / σ| < 1 by simp)] with u hu
    have h := (haxis _ hu).2
    rw [show φ + σ * ((u - φ) / σ) = u by field_simp; ring] at h
    simp only [f, h]
    simp
    field_simp
  obtain ⟨ε, hε, hbox⟩ := Metric.eventually_nhds_iff.1 (((hOo.eventually_mem hφO).and
    (continuousAt_const.eventually_lt (hf'c.continuousAt (hOo.mem_nhds hφO))
      (show (1 / 2 : ℝ) < f' (φ, 0) by rw [hf'0]; norm_num))).and
    (hG.contMDiff.continuous.continuousAt.preimage_mem_nhds hU))
  obtain ⟨η, hη, hηε, hηπ, hησ⟩ : ∃ η > 0, η < ε ∧ η < π ∧ η < |σ| :=
    ⟨min (min ε π) |σ| / 2, by positivity,
      by linarith [min_le_left (min ε π) |σ|, min_le_left ε π],
      by linarith [min_le_left (min ε π) |σ|, min_le_right ε π, Real.pi_pos],
      by linarith [min_le_right (min ε π) |σ|, abs_pos.2 hσ]⟩
  have hin : ∀ u y, |u - φ| ≤ η → |y| < ε →
      ((u, y) ∈ O ∧ 1 / 2 < f' (u, y)) ∧ G (u, y) ∈ U := fun u y hu hy => hbox (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (hu.trans_lt hηε) hy)
  have hf0 : ∀ x, |x| ≤ η → f (φ + x, 0) = x := fun x hx => by
    have hlt : |x / σ| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.2 hσ)]
      exact hx.trans_lt hησ
    have h := (haxis _ hlt).2
    rw [show φ + σ * (x / σ) = φ + x by field_simp] at h
    simp only [f, h]
    simp
    field_simp
  have hfy : ∀ u, |u - φ| ≤ η → ContinuousAt (fun y => f (u, y)) 0 := fun u hu =>
    (hfc.continuousAt (hOo.mem_nhds (hin u 0 hu (by simpa using hε)).1.1)).comp
      (f := fun y => (u, y)) (by fun_prop)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    (((hfy (φ - η) (by simp [abs_of_pos hη])).eventually_lt continuousAt_const
      (show f (φ - η, 0) < 0 by rw [sub_eq_add_neg, hf0 _ (by simp [abs_of_pos hη])]; linarith)).and
    (continuousAt_const.eventually_lt (hfy (φ + η) (by simp [abs_of_pos hη]))
      (show 0 < f (φ + η, 0) by rw [hf0 _ (abs_of_pos hη).le]; exact hη)))
  obtain ⟨τ, hτ, hτ1, hτε, hτδ⟩ : ∃ τ > 0, τ < 1 ∧ τ < ε ∧ τ < δ :=
    ⟨min (min 1 ε) δ / 2, by positivity,
      by linarith [min_le_left (min 1 ε) δ, min_le_left (1 : ℝ) ε],
      by linarith [min_le_left (min 1 ε) δ, min_le_right (1 : ℝ) ε],
      by linarith [min_le_right (min 1 ε) δ]⟩
  set J := Icc (φ - η) (φ + η)
  have hJ : ∀ u ∈ J, |u - φ| ≤ η := fun u hu =>
    abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmono : ∀ y, |y| ≤ τ → StrictMonoOn (fun u => f (u, y)) J := fun y hy =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (hfd u y
        (hin u y (hJ u hu) (hy.trans_lt hτε)).1.1).continuousAt.continuousWithinAt)
      fun u hu => by
        have h := (hin u y (hJ u (interior_subset hu)) (hy.trans_lt hτε)).1
        rw [(hfd u y h.1).deriv]
        linarith [h.2]
  have hzero : ∀ y ∈ Icc (-τ) τ, ∃ u ∈ Ioo (φ - η) (φ + η), f (u, y) = 0 := fun y hy => by
    have hy' : |y| ≤ τ := abs_le.2 hy
    have hc : ContinuousOn (fun u => f (u, y)) J := fun u hu =>
      (hfd u y (hin u y (hJ u hu) (hy'.trans_lt hτε)).1.1).continuousAt.continuousWithinAt
    exact intermediate_value_Ioo (by linarith) hc
      (hδ' (by rw [Real.dist_eq, sub_zero]; exact hy'.trans_lt hτδ))
  choose! g hg hg0 using hzero
  have hgJ : ∀ y ∈ Icc (-τ) τ, g y ∈ J := fun y hy => Ioo_subset_Icc_self (hg y hy)
  refine ⟨η, τ, g, ⟨⟨hη, hηπ⟩, ⟨hτ, hτ1⟩, fun y₀ hy₀ => ?_, ?_,
    fun y hy => abs_lt.2 ⟨by linarith [(hg y hy).1], by linarith [(hg y hy).2]⟩,
    fun u y hu hy => ?_⟩, fun u y hu hy => (hin u y hu (hy.trans_lt hτε)).2⟩
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · set b := max a (φ - η) with hb
      have hb₀ : b < g y₀ := max_lt ha (hg y₀ hy₀).1
      have hbJ : b ∈ J := ⟨le_max_right _ _, (hb₀.trans (hg y₀ hy₀).2).le⟩
      have hneg : f (b, y₀) < 0 :=
        hg0 y₀ hy₀ ▸ hmono y₀ (abs_le.2 hy₀) hbJ (hgJ y₀ hy₀) hb₀
      have hca : ContinuousAt (fun y => f (b, y)) y₀ :=
        (hfc.continuousAt (hOo.mem_nhds
          (hin b y₀ (hJ b hbJ) ((abs_le.2 hy₀).trans_lt hτε)).1.1)).comp (f := fun y => (b, y))
          (by fun_prop)
      filter_upwards [nhdsWithin_le_nhds (hca.eventually_lt continuousAt_const hneg),
        self_mem_nhdsWithin] with y hy hyI
      refine lt_of_le_of_lt (le_max_left a (φ - η)) (not_le.1 fun (hle : g y ≤ b) => ?_)
      have := (hmono y (abs_le.2 hyI)).monotoneOn (hgJ y hyI) hbJ hle
      simp only [hg0 y hyI] at this
      linarith
    · set b := min a (φ + η) with hb
      have hb₀ : g y₀ < b := lt_min ha (hg y₀ hy₀).2
      have hbJ : b ∈ J := ⟨((hg y₀ hy₀).1.trans hb₀).le, min_le_right _ _⟩
      have hpos : 0 < f (b, y₀) :=
        hg0 y₀ hy₀ ▸ hmono y₀ (abs_le.2 hy₀) (hgJ y₀ hy₀) hbJ hb₀
      have hca : ContinuousAt (fun y => f (b, y)) y₀ :=
        (hfc.continuousAt (hOo.mem_nhds
          (hin b y₀ (hJ b hbJ) ((abs_le.2 hy₀).trans_lt hτε)).1.1)).comp (f := fun y => (b, y))
          (by fun_prop)
      filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt hca hpos),
        self_mem_nhdsWithin] with y hy hyI
      refine lt_of_lt_of_le (not_le.1 fun (hle : b ≤ g y) => ?_) (min_le_left a (φ + η))
      have := (hmono y (abs_le.2 hyI)).monotoneOn hbJ (hgJ y hyI) hle
      simp only [hg0 y hyI] at this
      linarith
  · have h0 : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith, hτ.le⟩
    refine (hmono 0 (by simpa using hτ.le)).injOn (hgJ 0 h0) ⟨by linarith, by linarith⟩ ?_
    show f (g 0, 0) = f (φ, 0)
    rw [hg0 0 h0]
    simpa using (hf0 0 (by simpa using hη.le)).symm
  · have hyI : y ∈ Icc (-τ) τ := abs_le.1 hy
    have huJ : u ∈ J := ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
    rw [hax _ (hin u y hu (hy.trans_lt hτε)).1.1]
    refine ⟨fun h => (hmono y hy).injOn huJ (hgJ y hyI) ?_, fun h => ?_⟩
    · show f (u, y) = f (g y, y)
      rw [hg0 y hyI]
      simp [f, P, h]
    · subst h
      simpa [f, hσ] using hg0 y hyI

end FarFloer.Signs

end
