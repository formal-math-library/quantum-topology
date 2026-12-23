/-
Lemmas only: the thin circles and their graphs in the positive bands.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinTop
import Canon.Lemmas.FloerApplications.Signs.Slide.SlideFarData
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinDomains

/-!
# Thin circles along their graphs

For a small slope and small displacements the thin circles off the slid one are the graphs of the
heights, and the slid one is its graph up to a cut between the zero and the junction.  Between
the kept core and its graph one is inside the thin slid circle.

## Main results

* `FarFloer.Signs.eventually_thinGraphs`: the graphs.
* `FarFloer.Signs.thinForm_neg_of_between`: inside the thin slid circle.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

/-- The radius differs from that of the core by at most twice the height times the unit. -/
theorem abs_roundRadius_sub_le_two_mul {R δ y : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    |roundRadius R δ y - R| ≤ 2 * (δ * |y|) := by
  have h1 : R ≤ √(R ^ 2 + (δ * y) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : √(R ^ 2 + (δ * y) ^ 2) ≤ R + δ * |y| :=
    (Real.sqrt_le_left (by positivity)).2 (by
      nlinarith [congrArg (δ ^ 2 * ·) (sq_abs y),
        mul_nonneg hR.le (mul_nonneg hδ.le (abs_nonneg y))])
  have h3 : -(δ * |y|) ≤ δ * y ∧ δ * y ≤ δ * |y| :=
    ⟨by nlinarith [neg_abs_le y], by nlinarith [le_abs_self y]⟩
  rw [roundRadius, abs_le]
  constructor <;> linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {K : Set S} (B : SlideFrame S d K)

/-- A cosine between the zero on the slid circle and the junction. -/
def cutCos (ν : ℝ) : ℝ :=
  ((1 - ν) / (1 + ν) + (1 - ν / 2)) / 2

/-- The cut is strictly between them. -/
theorem lt_cutCos {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    (1 - ν) / (1 + ν) < cutCos ν ∧ cutCos ν < 1 - ν / 2 := by
  have h : (1 - ν) / (1 + ν) < 1 - ν / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  unfold cutCos
  constructor <;> linarith

variable {B}

/-- The positive bands are the bands at shifted angles, perhaps turned over. -/
theorem exists_posBand_eq (l : Fin d) :
    ∃ α e : ℝ, |e| = 1 ∧ ∀ p : ℝ × ℝ, posBand B l p = B.shell l (p.1 + α, e * p.2) := by
  unfold posBand
  split_ifs
  · exact ⟨π, -1, by simp, fun p => by simp [flipBand]⟩
  · obtain ⟨α, e, hcase, hval⟩ := exists_orientedBand_eq (B.shell l)
    refine ⟨α, e, ?_, hval⟩
    rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp

variable [CompactSpace S]

/-- **Inside the thin slid circle** are the points between the kept core and its graph. -/
theorem thinForm_neg_of_between {ν η : ℝ} (P : IsThinParam B ν η) {u y : ℝ}
    (hy : y ∈ uIcc 0 (translateHeight B ν (1 / 2) 0 B.kept (η, u))) :
    thinForm B ν η (roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2)
      ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (u, y)) < 0 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [keptWidth] at b2
  have hη := P.η_pos; have := P.η_le
  have hR : 0 < (B.shape.keptRight - B.shape.keptLeft) / 2 := by linarith
  set k := (B.shape.keptLeft + B.shape.keptRight) / 2 with hk
  set R := (B.shape.keptRight - B.shape.keptLeft) / 2 with hRdef
  set z := roundPoint k R B.δ (u, y) with hz
  simp only [translateHeight, B.kept_ne, ↓reduceIte] at hy
  set h := shiftHeight R B.δ (1 / 2) 0 (η, u) with hh
  have hsmall : |1 / 2 * η| < R + 0 * η := by
    rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨hg, hρ⟩ := mem_shiftDomain_of_lt hsmall u
  have hrad : roundRadius R B.δ h = shiftRadius R (1 / 2) 0 (η, u) :=
    (eq_roundRadius hR hρ (by rw [hh, shiftHeight]; field_simp)).symm
  set ρ := roundRadius R B.δ y with hρy
  have hρ0 : 0 < ρ := roundRadius_pos hR y
  have hmono := (strictMono_roundRadius hR hδ).monotone
  have hR0 : roundRadius R B.δ 0 = R := by simp [roundRadius, Real.sqrt_sq hR.le]
  -- the forms of the kept core and of the thin kept circle
  have hf : ∀ e : ℝ, roundForm (B.shape.keptLeft + e) (B.shape.keptRight + e) z =
      ρ ^ 2 - 2 * ρ * e * Real.cos u + e ^ 2 - R ^ 2 := fun e => by
    rw [hz, roundForm_roundPoint, ← hρy, hk, hRdef]
    ring
  have key : ∃ e ∈ Icc 0 (η / 2),
      roundForm (B.shape.keptLeft + e) (B.shape.keptRight + e) z ≤ 0 := by
    rcases mem_uIcc.1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨η / 2, ⟨by linarith, le_rfl⟩, ?_⟩
      have hle : ρ ≤ shiftRadius R (1 / 2) 0 (η, u) := hrad ▸ hmono h2
      set r := shiftRadius R (1 / 2) 0 (η, u) with hr
      have hroot : r ^ 2 - r * η * Real.cos u + (η / 2) ^ 2 - R ^ 2 = 0 := by
        have hs := Real.sq_sqrt hg.le
        rw [hr]
        unfold shiftRadius shiftGap at *
        linear_combination hs - (η / 2) ^ 2 * Real.sin_sq_add_cos_sq u
      have : 0 < r - η * Real.cos u := by
        by_contra hc
        nlinarith [mul_nonneg hρ.le (neg_nonneg.2 (not_lt.1 hc))]
      rw [hf]
      nlinarith [mul_nonneg (sub_nonneg.2 hle) (add_pos hρ0 this).le]
    · refine ⟨0, ⟨le_rfl, by linarith⟩, ?_⟩
      have : ρ ≤ R := hR0 ▸ hmono h2
      rw [hf]
      nlinarith
  obtain ⟨e, ⟨he0, he1⟩, he⟩ := key
  rw [roundForm_eq] at he
  have hx := mem_Icc_of_form_nonpos (by linarith) he
  have := P.lt_slid_of_kept (p := B.shape.keptLeft + e) (q := B.shape.keptRight + e) (by linarith)
    (by linarith) (by linarith) hx
  rw [thinForm]
  linarith

/-- **The graphs of the thin circles**, for small slopes and displacements. -/
theorem eventually_thinGraphs {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a)) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ν < 1 / 2 ∧ ∀ τ > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧ ∀ l,
      (ContDiff ℝ 1 (posHeight B ν η l) ∧ Periodic (posHeight B ν η l) (2 * π) ∧
        (∀ s, |posHeight B ν η l s| < min τ 1) ∧ ∀ s, |deriv (posHeight B ν η l) s| < τ) ∧
      (topCos B ν η l ∈ Ioo (-1 : ℝ) 1 ∧ (l = B.slid → topCos B ν η l < cutCos ν) ∧
        (∀ s, (0 < posHeight B ν η l s ↔ Real.cos (s - topPhase B l) < topCos B ν η l) ∧
          (posHeight B ν η l s < 0 ↔ topCos B ν η l < Real.cos (s - topPhase B l))) ∧
        0 < deriv (posHeight B ν η l) (topPhase B l + Real.arccos (topCos B ν η l))) ∧
      (∀ s, (l = B.slid → Real.cos (s - topPhase B l) ≤ cutCos ν) →
        posBand B l (s, posHeight B ν η l s) ∈ range (thinFamily B ν η l)) ∧
      (l ≠ B.slid → range (thinFamily B ν η l) ⊆
        range fun s => posBand B l (s, posHeight B ν η l s)) ∧
      (l = B.slid → ∀ s y, Real.cos (s - topPhase B l) ≤ cutCos ν →
        y ∈ uIcc 0 (posHeight B ν η l s) →
        posBand B l (s, y) ∈ range (thinFamily B ν η l) →
        posBand B l (s, y) ∈ range fun s => posBand B l (s, posHeight B ν η l s)) ∧
      (l = B.slid → ∀ z ∈ B.window, z.re ≤ B.shape.oldRight + ν * η →
        B.chart z ∈ circleSet a ∩ range (thinFamily B ν η l) →
        B.chart z ∈ range fun s => posBand B l (s, posHeight B ν η l s)) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  -- a neighbourhood of the arc off `a`
  set U := B.window ∩ B.chart ⁻¹' (circleSet a)ᶜ with hUdef
  have hU : IsOpen U :=
    (B.isDisc.contMDiffOn.continuousOn.mono B.window_subset).isOpen_inter_preimage
    B.isOpen_window
    (isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed).isOpen_compl
  have hsegU : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U := fun z hz =>
    ⟨segment_subset_window B hz, disjoint_left.1 haA (mem_image_of_mem _ hz)⟩
  obtain ⟨ν₀, hν₀, hzone⟩ := exists_thinZone hU hsegU
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min ν₀ (1 / 2) by positivity)] with ν hν
  obtain ⟨hν0, hν'⟩ := hν
  rw [lt_min_iff] at hν'
  refine ⟨hν'.2, fun τ hτ => ?_⟩
  obtain ⟨hcut, hcut'⟩ := lt_cutCos hν0 (by linarith)
  set R₀ := (B.shape.oldRight - B.shape.oldLeft) / 2 with hR₀
  set R₁ := (B.shape.keptRight - B.shape.keptLeft) / 2 with hR₁
  have hR₀pos : 0 < R₀ := by linarith
  -- the bound on the heights
  set m := min (min τ 1) (R₀ * (1 - ν / 2 - cutCos ν) / (2 * B.δ)) with hm
  have hmpos : 0 < m := lt_min (lt_min hτ one_pos)
    (div_pos (mul_pos hR₀pos (sub_pos.2 hcut')) (by linarith))
  have hsmall : ∀ l, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ContDiff ℝ ∞ (fun θ => translateHeight B ν (1 / 2) 0 l (η, θ)) ∧
      (∀ θ, |translateHeight B ν (1 / 2) 0 l (η, θ)| < m) ∧
      ∀ θ, |deriv (fun u => translateHeight B ν (1 / 2) 0 l (η, u)) θ| < m := fun l => by
    obtain ⟨hO, hmem, hg, hper, h0⟩ := translateHeight_spec B ν (1 / 2) 0 l
    exact (eventually_small_family hO hmem hg hper h0 hmpos).filter_mono nhdsWithin_le_nhds
  have hcos : ∀ l, ∀ᶠ η in 𝓝[>] (0 : ℝ), topCos B ν η l ∈ Ioo (-1 : ℝ) 1 ∧
      (l = B.slid → topCos B ν η l < cutCos ν) := fun l => by
    have ht := (tendsto_topCos B hν0 l).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    split_ifs at ht with hl
    · have h1 : -1 < (1 - ν) / (1 + ν) := by rw [lt_div_iff₀ (by linarith)]; linarith
      filter_upwards [ht.eventually (Ioo_mem_nhds h1 hcut)] with η hη
      exact ⟨⟨hη.1, hη.2.trans (hcut'.trans (by linarith))⟩, fun _ => hη.2⟩
    · filter_upwards [ht.eventually (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)]
        with η hη using ⟨hη, fun h => absurd h hl⟩
  filter_upwards [hzone ν ⟨hν0, hν'.1⟩, eventually_all.2 hsmall, eventually_all.2 hcos,
    eventually_all.2 (eventually_abs_lt (B := B) hν0),
    (eventually_range_shiftHeight B.chart (k := (B.shape.oldLeft + B.shape.oldRight) / 2)
      ((1 + ν) / 2) (-((1 - ν) / 2)) hR₀pos B.δ_pos).filter_mono nhdsWithin_le_nhds,
    (eventually_range_shiftHeight B.chart (k := (B.shape.keptLeft + B.shape.keptRight) / 2)
      (1 / 2) 0 (R := R₁) (by linarith) B.δ_pos).filter_mono nhdsWithin_le_nhds]
    with η ⟨P, hz⟩ hsm hc hlt hold hkept
  refine ⟨P, fun l => ?_⟩
  obtain ⟨hη, h₁, h₂⟩ := hlt l
  have hηle := P.η_le
  have hνη : 0 ≤ ν * η := mul_nonneg hν0.le hη.le
  have hνη' : ν * η ≤ η := by nlinarith
  set h := posHeight B ν η l with hh
  have heq : h = if l = B.slid ∨ l = B.kept then
      fun s => -translateHeight B ν (1 / 2) 0 l (η, s + π) else
      fun s => translateHeight B ν (1 / 2) 0 l (η, s) := by
    split_ifs with hl
    · exact funext fun s => if_pos hl
    · funext s
      simp [h, posHeight, translateHeight, (not_or.1 hl).1, (not_or.1 hl).2, wave]
  obtain ⟨hT1, hT2, hT3⟩ := hsm l
  have hper := (translateHeight_spec B ν (1 / 2) 0 l).2.2.2.1 η
  have hfacts : ContDiff ℝ 1 h ∧ Periodic h (2 * π) ∧ (∀ s, |h s| < m) ∧
      ∀ s, |deriv h s| < m := by
    rw [heq]
    split_ifs
    · refine ⟨((hT1.of_le (by simp)).comp (contDiff_id.add contDiff_const)).neg,
        fun s => ?_, fun s => by simpa using hT2 (s + π), fun s => ?_⟩
      · simp only
        rw [show s + 2 * π + π = s + π + 2 * π by ring]
        exact congrArg Neg.neg (hper (s + π))
      · rw [deriv.fun_neg, deriv_comp_add_const (fun u => translateHeight B ν (1 / 2) 0 l (η, u)),
          abs_neg]
        exact hT3 _
    · exact ⟨hT1.of_le (by simp), hper, hT2, hT3⟩
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hfacts
  have hm1 : ∀ s, |h s| < min τ 1 := fun s => (hf3 s).trans_le (min_le_left _ _)
  have hgraph := range_posHeight B ν η l
  rw [← hh] at hgraph
  -- the slid circle along its graph
  have hr₁ : l = B.slid → (range fun s => posBand B l (s, h s)) =
      B.chart '' roundCircle (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) := by
    rintro rfl
    rw [hgraph]
    simp only [translateHeight, ↓reduceIte, B.shell_slid]
    rw [hold]
    congr 2 <;> ring
  have hre : l = B.slid → ∀ s y, Real.cos (s - topPhase B l) ≤ cutCos ν → |y| ≤ m →
      ∃ z ∈ B.window, posBand B l (s, y) = B.chart z ∧
        z.re ≤ B.shape.oldRight + ν * η - 2 * thinSigma B ν := by
    rintro rfl s y hs hy
    have hy1 : |y| ≤ 1 := hy.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hw := roundPoint_mem_window B (l := B.slid) (Or.inl rfl) (s + π) (y := -y)
      (by rw [abs_neg]; linarith)
    simp only [coreRadius, ↓reduceIte] at hw
    refine ⟨_, hw, ?_, ?_⟩
    · simp [posBand, flipBand, B.shell_slid, roundBand,
        heightClamp_of_abs_le (show |-y| ≤ 1 by rwa [abs_neg])]
    · simp only [topPhase, true_or, if_true, sub_neg_eq_add] at hs
      simp only [roundPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hb := abs_le.1 (abs_roundRadius_sub_le_two_mul (y := -y) hR₀pos B.δ_pos)
      rw [abs_neg] at hb
      set ρ := roundRadius R₀ B.δ (-y)
      have hmy : 2 * (B.δ * |y|) ≤ R₀ * (1 - ν / 2 - cutCos ν) := by
        have := hy.trans (min_le_right (min τ 1) _)
        rw [le_div_iff₀ (by linarith)] at this
        linarith
      have hcos1 := Real.neg_one_le_cos (s + π)
      have hcos2 := Real.cos_le_one (s + π)
      have hbound : ρ * Real.cos (s + π) ≤ R₀ * cutCos ν + 2 * (B.δ * |y|) := by
        nlinarith [mul_le_mul_of_nonneg_left hs hR₀pos.le]
      unfold thinSigma oldWidth
      rw [hR₀] at hbound hmy
      nlinarith
  refine ⟨⟨hf1, hf2, hm1, fun s => (hf4 s).trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,
    ⟨(hc l).1, (hc l).2, posHeight_sign hν0 hη h₁ h₂,
      deriv_posHeight_pos hν0 hη h₁ h₂ (hc l).1.1 (hc l).1.2⟩, fun s hs => ?_, fun hl => ?_,
    fun hl s y hs hy hmem => ?_, fun hl z hzw hzr hmem => ?_⟩
  · by_cases hl : l = B.slid
    · obtain ⟨z, hzw, he, hzr⟩ := hre hl s (h s) (hs hl) (hf3 s).le
      have hs' : posBand B l (s, h s) ∈ B.chart '' roundCircle (B.shape.oldLeft + η)
          (B.shape.oldRight + ν * η) := (hr₁ hl).subset ⟨s, rfl⟩
      rw [he] at hs' ⊢
      obtain ⟨z', hz', he'⟩ := hs'
      have hz'W : z' ∈ B.window := by
        refine range_roundCurve (show B.shape.oldLeft + η < B.shape.oldRight + ν * η by linarith) ▸
          B.range_roundCurve_subset_window (by linarith) ?_ ?_ <| hz'
        · exact Or.inl (Or.inl ⟨by linarith [B.shape.outLeft_lt], by linarith⟩)
        · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      obtain rfl := B.isDisc.injOn (B.window_subset hz'W) (B.window_subset hzw) he'
      rw [hl, thinFamily_slid, range_comp]
      exact mem_image_of_mem _ ((mem_range_thinCurve_iff_of_le P hzr).2 hz')
    · by_cases hk : l = B.kept
      · subst hk
        have hmem := hgraph.subset ⟨s, rfl⟩
        simp only [translateHeight, B.kept_ne, ↓reduceIte, B.shell_kept] at hmem
        rw [hkept] at hmem
        rw [thinFamily_kept, range_comp, range_roundCurve (by linarith)]
        convert hmem using 3 <;> ring
      · have hmem := hgraph.subset ⟨s, rfl⟩
        rw [thinFamily_other B ν η hl hk, B.isBandFamily_shell.range_bandCurve]
        simpa [translateHeight, hl, hk] using hmem
  · rw [hgraph]
    by_cases hk : l = B.kept
    · subst hk
      simp only [translateHeight, B.kept_ne, ↓reduceIte, B.shell_kept]
      rw [hkept, thinFamily_kept, range_comp, range_roundCurve (by linarith)]
      refine le_of_eq ?_
      congr 2 <;> ring
    · rw [thinFamily_other B ν η hl hk, B.isBandFamily_shell.range_bandCurve]
      simp [translateHeight, hl, hk]
  · obtain ⟨z, hzw, he, hzr⟩ := hre hl s y hs
      ((by simpa using abs_sub_left_of_mem_uIcc hy : |y| ≤ |h s|).trans (hf3 s).le)
    rw [he, hl, thinFamily_slid, range_comp] at hmem
    obtain ⟨z', hz', he'⟩ := hmem
    have hz'W : z' ∈ B.window :=
      P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩
        (by obtain ⟨u, rfl⟩ := hz'; exact ⟨u, by simp [thinCurve, movingProfile, profileMap]⟩)
    obtain rfl := B.isDisc.injOn (B.window_subset hz'W) (B.window_subset hzw) he'
    rw [hr₁ hl, he]
    exact mem_image_of_mem _ ((mem_range_thinCurve_iff_of_le P hzr).1 hz')
  · have hzU : z ∉ U := fun h => h.2 hmem.1
    rw [hl, thinFamily_slid, range_comp] at hmem
    obtain ⟨z', hz', he'⟩ := hmem.2
    have hz'W : z' ∈ B.window :=
      P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩
        (by obtain ⟨u, rfl⟩ := hz'; exact ⟨u, by simp [thinCurve, movingProfile, profileMap]⟩)
    obtain rfl := B.isDisc.injOn (B.window_subset hz'W) (B.window_subset hzw) he'
    have hleft : z'.re ≤ B.shape.oldRight + ν * η - 2 * thinSigma B ν :=
      ((hz z' hzU).2 hz').elim le_of_lt fun h => absurd h (by
        have : 0 ≤ thinSigma B ν := P.isThinShape.pos.le
        linarith)
    rw [hr₁ hl]
    exact mem_image_of_mem _ ((mem_range_thinCurve_iff_of_le P hleft).1 hz')

end FarFloer.Signs

end
