/-
The heights of the small triangles of the surgery triangle and strands in sheared coordinates.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse

/-!
# The profiles of the small triangles

A small triangle of the surgery triangle lies between two of the thin curves, which leave their
common corner at an angle.  In coordinates whose axis is the lower of them the upper one is a
sine wave of small amplitude in a tunnel and the negative of the middle height on the torus; each
keeps one sign on the way from the corner to the crossing with the lower circle.  A strand across
the axis stays one in the coordinates sheared by a flat graph.

## Main results

* `FloerAnalysis.Surgery.mul_sin_sub_pos`: the sign of the wave.
* `FloerAnalysis.Surgery.exists_middleHeight_profile`: the sign and size of the middle height.
* `FloerAnalysis.Surgery.exists_sheared_strand`: the strand in sheared coordinates.
-/

open Set Filter Function
open scoped Topology Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- A wave has the sign of the distance from its zero for less than half a turn. -/
theorem mul_sin_sub_pos {θ s : ℝ} (hs : |s - θ| < π) (hne : s ≠ θ) :
    0 < (s - θ) * Real.sin (s - θ) := by
  rw [abs_lt] at hs
  rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with h | h
  · exact mul_pos_of_neg_of_neg h (Real.sin_neg_of_neg_of_neg_pi_lt h hs.1)
  · exact mul_pos h (Real.sin_pos_of_pos_of_lt_pi h hs.2)

/-- The third graph of a tunnel over the middle one is a wave that vanishes at `π / 2`. -/
theorem longitudeGraph_sub_middleGraph (ε s : ℝ) :
    2 * ε * Real.sin (s - π / 3) - ε * Real.sin s = √3 * ε * Real.sin (s - π / 2) := by
  rw [Real.sin_sub, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

section Middle

variable {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)

/-- The middle height falls. -/
theorem strictAnti_middleHeight : StrictAnti (middleHeight hε hε') := fun u v huv => by
  refine strictMono_squeeze (by norm_num) (by norm_num) hε hε' (sub_lt_sub_left ?_ _)
  have hm : StrictMono (squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε') :=
    strictMono_squeeze (by norm_num) (by norm_num) hε hε'
  rw [← hm.lt_iff_lt, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  exact huv

/-- The slope of the middle height is negative. -/
theorem deriv_middleHeight_neg (u : ℝ) : deriv (middleHeight hε hε') u < 0 :=
  (strictAnti_middleHeight hε hε').antitone.deriv_nonpos.lt_of_ne
    (deriv_middleHeight_ne_zero hε hε' u)

/-- The middle curve meets the longitude at `3 ε / 10`. -/
theorem middleHeight_three_tenths : middleHeight hε hε' (3 / 10 * ε) = 0 := by
  rw [← middleHeight_zero hε hε']
  exact diagonalHeight_diagonalHeight _ _ hε hε' _ 0

end Middle

/-- **The middle height over the way to a crossing.**  Between the corner `3 ε / 10` and a point
inside the period it is negative and, for small `ε`, small, and near the point it is flat. -/
theorem exists_middleHeight_profile {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, Icc (v₀ - r) (v₀ + r) ⊆ Ioo (0 : ℝ) 1 ∧ ∀ δ > 0, ∃ ε₀ > 0,
      ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → 3 / 10 * ε < v₀ - r ∧
        (∀ s ∈ Ioc (3 / 10 * ε) (v₀ + r), middleHeight hε hε' s ∈ Ioo (-δ) 0) ∧
        ∀ s ∈ Icc (v₀ - r) (v₀ + r), |middleHeight hε hε' s| < δ ∧
          |deriv (middleHeight hε hε') s| < δ := by
  obtain ⟨r₀, hr₀, -, hsmall⟩ := middleHeight_small (u₀ := v₀) fun m hm => by
    subst hm
    have h1 : 0 < m := by exact_mod_cast hv₀.1
    have h2 : m < 1 := by exact_mod_cast hv₀.2
    omega
  set r := min (r₀ / 2) (min (v₀ / 2) ((1 - v₀) / 2))
  have hr : 0 < r :=
    lt_min (half_pos hr₀) (lt_min (half_pos hv₀.1) (half_pos (sub_pos.2 hv₀.2)))
  have hr1 : r ≤ v₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr2 : r ≤ (1 - v₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hr0 : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  refine ⟨r, hr, fun s hs => ⟨by linarith [hs.1, hv₀.1], by linarith [hs.2, hv₀.2]⟩,
    fun δ hδ => ?_⟩
  obtain ⟨ε₀, hε₀, hsmall⟩ := hsmall δ hδ
  refine ⟨min ε₀ (v₀ - r), lt_min hε₀ (by linarith [hv₀.1]), fun ε hε hε' hlt => ?_⟩
  have hfl : (⌊v₀⌋ : ℝ) = 0 := by
    rw [Int.floor_eq_zero_iff.2 ⟨hv₀.1.le, hv₀.2⟩, Int.cast_zero]
  have hnear : ∀ s ∈ Icc (v₀ - r) (v₀ + r),
      |middleHeight hε hε' s| < δ ∧ |deriv (middleHeight hε hε') s| < δ := fun s hs => by
    have h := hsmall ε hε hε' (hlt.trans_le (min_le_left _ _)) s
      ((abs_le.2 ⟨le_sub_iff_add_le'.2 hs.1, sub_le_iff_le_add'.2 hs.2⟩).trans_lt hr0)
    rwa [hfl, add_zero] at h
  refine ⟨by linarith [hlt.trans_le (min_le_right _ _)], fun s hs => ⟨?_, ?_⟩, hnear⟩
  · exact (abs_lt.1 (hnear (v₀ + r)
      ⟨le_add_of_le_of_nonneg (sub_le_self _ hr.le) hr.le, le_rfl⟩).1).1.trans_le
      ((strictAnti_middleHeight hε hε').antitone hs.2)
  · rw [← middleHeight_three_tenths hε hε']
    exact strictAnti_middleHeight hε hε' hs.1

/-- **The strand in sheared coordinates.**  Where the slope of the strand `σ` times that of `f`
is at most one half and `f` is small, the points `(σ u, u - f (σ u))` are over the lower heights
again a strand `ρ`, the only one, with at most twice the slope. -/
theorem exists_sheared_strand {σ f : ℝ → ℝ} {r Ls τ : ℝ} (hr : 0 < r)
    (hσ : ∀ u ∈ Ioo (-r) r, DifferentiableAt ℝ σ u ∧ |deriv σ u| ≤ Ls)
    (hσc : ContinuousOn (deriv σ) (Ioo (-r) r)) (hf : Differentiable ℝ f)
    (hfc : Continuous (deriv f))
    (hfb : ∀ u ∈ Ioo (-r) r, |f (σ u)| < r / 4 ∧ |deriv f (σ u)| ≤ τ) (hflat : Ls * τ ≤ 1 / 2) :
    ∃ ρ : ℝ → ℝ,
      (∀ t ∈ Ioo (-(r / 2)) (r / 2), t + f (ρ t) ∈ Ioo (-r) r ∧ σ (t + f (ρ t)) = ρ t ∧
        DifferentiableAt ℝ ρ t ∧ |deriv ρ t| ≤ 2 * Ls) ∧
      ContinuousOn (deriv ρ) (Ioo (-(r / 2)) (r / 2)) ∧
      ∀ t ∈ Ioo (-(r / 2)) (r / 2), ∀ s, t + f s ∈ Ioo (-r) r → σ (t + f s) = s → s = ρ t := by
  set ψ : ℝ → ℝ := fun u => u - f (σ u) with hψ
  set D : ℝ → ℝ := fun u => 1 - deriv f (σ u) * deriv σ u with hD
  have hψd : ∀ u ∈ Ioo (-r) r, HasDerivAt ψ (D u) u := fun u hu =>
    (hasDerivAt_id u).sub ((hf (σ u)).hasDerivAt.comp u (hσ u hu).1.hasDerivAt)
  have hDpos : ∀ u ∈ Ioo (-r) r, 1 / 2 ≤ D u := fun u hu => by
    have h : |deriv f (σ u) * deriv σ u| ≤ τ * Ls := by
      rw [abs_mul]
      exact mul_le_mul (hfb u hu).2 (hσ u hu).2 (abs_nonneg _)
        ((abs_nonneg _).trans (hfb u hu).2)
    have := (abs_le.1 h).2
    simp only [hD]
    linarith [mul_comm τ Ls]
  have hψc : ContinuousOn ψ (Ioo (-r) r) := fun u hu =>
    (hψd u hu).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn ψ (Ioo (-r) r) := strictMonoOn_of_deriv_pos (convex_Ioo _ _) hψc
    fun u hu => by
      rw [interior_Ioo] at hu
      rw [(hψd u hu).deriv]
      exact lt_of_lt_of_le (by norm_num) (hDpos u hu)
  set I := Ioo (-(3 * r / 4)) (3 * r / 4)
  have hI : I ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) (by linarith)
  have hIc : Icc (-(3 * r / 4)) (3 * r / 4) ⊆ Ioo (-r) r :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hsurj : ∀ t ∈ Ioo (-(r / 2)) (r / 2), ∃ u ∈ I, ψ u = t := fun t ht => by
    have h0 : -(3 * r / 4) ≤ 3 * r / 4 := by linarith
    have ha := abs_lt.1 (hfb _ (hIc (left_mem_Icc.2 h0))).1
    have hb := abs_lt.1 (hfb _ (hIc (right_mem_Icc.2 h0))).1
    exact intermediate_value_Ioo h0 (hψc.mono hIc)
      ⟨by simp only [hψ]; linarith [ht.1], by simp only [hψ]; linarith [ht.2]⟩
  choose! g hgI hgψ using hsurj
  have hginv : ∀ t ∈ Ioo (-(r / 2)) (r / 2), ∀ u ∈ Ioo (-r) r, ψ u = t → u = g t :=
    fun t ht u hu e => hmono.injOn hu (hI (hgI t ht)) (e.trans (hgψ t ht).symm)
  -- the inverse does not spread more than twice
  have hlip : ∀ t ∈ Ioo (-(r / 2)) (r / 2), ∀ t' ∈ Ioo (-(r / 2)) (r / 2),
      |g t - g t'| ≤ 2 * |t - t'| := by
    intro t ht t' ht'
    wlog hle : g t' ≤ g t generalizing t t'
    · rw [abs_sub_comm, abs_sub_comm t]
      exact this t' ht' t ht (le_of_not_ge hle)
    have h := (convex_Icc (g t') (g t)).mul_sub_le_image_sub_of_le_deriv (f := ψ) (C := 1 / 2)
      (hψc.mono fun u hu => ⟨(hI (hgI t' ht')).1.trans_le hu.1,
        hu.2.trans_lt (hI (hgI t ht)).2⟩)
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hψd u ⟨(hI (hgI t' ht')).1.trans hu.1,
          hu.2.trans (hI (hgI t ht)).2⟩).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        have hu' : u ∈ Ioo (-r) r :=
          ⟨(hI (hgI t' ht')).1.trans hu.1, hu.2.trans (hI (hgI t ht)).2⟩
        rw [(hψd u hu').deriv]
        exact hDpos u hu')
      (g t') (left_mem_Icc.2 hle) (g t) (right_mem_Icc.2 hle) hle
    rw [hgψ t ht, hgψ t' ht'] at h
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    linarith [le_abs_self (t - t')]
  have hgc : ContinuousOn g (Ioo (-(r / 2)) (r / 2)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun t ht t' ht' => ?_).continuousOn
    simpa [Real.dist_eq] using hlip t ht t' ht'
  have hgd : ∀ t ∈ Ioo (-(r / 2)) (r / 2), HasDerivAt g (D (g t))⁻¹ t := fun t ht =>
    HasDerivAt.of_local_left_inverse (hgc.continuousAt (isOpen_Ioo.mem_nhds ht))
      (hψd _ (hI (hgI t ht))) ((lt_of_lt_of_le (by norm_num) (hDpos _ (hI (hgI t ht)))).ne')
      (by filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht' using hgψ t' ht')
  have hρd : ∀ t ∈ Ioo (-(r / 2)) (r / 2),
      HasDerivAt (σ ∘ g) (deriv σ (g t) * (D (g t))⁻¹) t := fun t ht =>
    (hσ _ (hI (hgI t ht))).1.hasDerivAt.comp t (hgd t ht)
  have hsum : ∀ t ∈ Ioo (-(r / 2)) (r / 2), t + f (σ (g t)) = g t := fun t ht => by
    have := hgψ t ht
    simp only [hψ] at this
    exact eq_sub_iff_add_eq.1 this.symm
  refine ⟨σ ∘ g, fun t ht => ?_, ?_, fun t ht s hs e => ?_⟩
  · obtain ⟨h1, h2⟩ := hσ _ (hI (hgI t ht))
    refine ⟨by rw [comp_apply, hsum t ht]; exact hI (hgI t ht),
      by rw [comp_apply, hsum t ht], (hρd t ht).differentiableAt, ?_⟩
    have h3 := hDpos _ (hI (hgI t ht))
    rw [(hρd t ht).deriv, abs_mul, abs_inv, abs_of_pos
        (lt_of_lt_of_le (by norm_num) h3 : 0 < D (g t)),
      ← div_eq_mul_inv, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h3)]
    nlinarith [abs_nonneg (deriv σ (g t))]
  · have hmaps : MapsTo g (Ioo (-(r / 2)) (r / 2)) (Ioo (-r) r) := fun t ht => hI (hgI t ht)
    have hσg : ContinuousOn σ (Ioo (-r) r) := fun u hu =>
      (hσ u hu).1.continuousAt.continuousWithinAt
    have hDc : ContinuousOn D (Ioo (-r) r) :=
      continuousOn_const.sub ((hfc.comp_continuousOn hσg).mul hσc)
    exact (((hσc.comp hgc hmaps).mul ((hDc.comp hgc hmaps).inv₀ fun t ht => by
      linarith [hDpos _ (hmaps ht), show (D ∘ g) t = D (g t) from rfl])).congr
      fun t ht => (hρd t ht).deriv)
  · have hu := hginv t ht _ hs (by simp only [hψ, e, add_sub_cancel_right])
    rw [comp_apply, ← hu, e]

end FloerAnalysis.Surgery
