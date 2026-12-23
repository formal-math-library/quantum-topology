/-
Green's functions of windows in compact Riemann surfaces.
-/
import Canon.Lemmas.BareCurves.Sheets.Pole
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Green's functions

A function `A` on a compact Riemann surface that is large on the boundary and somewhere on each
component bounds a window.  Green's function of the window with the pole `q` is harmonic but at `q`
where `A ≤ 0`, and it is `1` where `1 ≤ A`.  In between its values are at most `1 / A`, so that it
depends continuously on `A`.

## Main definitions

* `BareCurves.Sheets.IsWindow A`: the function `A` bounds a window.
* `BareCurves.Sheets.IsGreen A q V`: the function `V` is Green's function with the pole `q`.

## Main result

* `BareCurves.Sheets.IsWindow.exists_isGreen`: Green's functions exist.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {S : Type*} {A : S → ℝ}

/-- The cut-off function that is `1` where `A ≤ t - 1`, and `0` where `t ≤ A`. -/
def level (t : ℝ) (A : S → ℝ) (p : S) : ℝ := max 0 (min 1 (t - A p))

theorem level_nonneg {t : ℝ} {p : S} : 0 ≤ level t A p := le_max_left _ _

theorem level_le_one {t : ℝ} {p : S} : level t A p ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem level_eq_one {t : ℝ} {p : S} (h : A p ≤ t - 1) : level t A p = 1 := by
  rw [level, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem level_eq_zero {t : ℝ} {p : S} (h : t ≤ A p) : level t A p = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

variable [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The function `A` **bounds a window**: it is at least `4` on the boundary and somewhere on each
component. -/
structure IsWindow (A : S → ℝ) : Prop where
  continuous : Continuous A
  boundary : ∀ p ∈ (𝓡∂ 2).boundary S, 4 ≤ A p
  component : ∀ p, ∃ q ∈ connectedComponent p, 4 ≤ A q

/-- The clauses of Green's function off its pole: at the point `p` the function `V` lies between `1`
and `1 / A`, it is subharmonic where it does not touch the first and superharmonic where it does not
touch the second obstacle. -/
structure IsGreenAt (A V : S → ℝ) (p : S) : Prop where
  one_le : 1 ≤ V p
  mul_le : min (A p) 1 * V p ≤ 1
  continuousAt : ContinuousAt V p
  isSubAt : 1 < V p → IsSubAt V p
  isSubAt_neg : A p * V p < 1 → IsSubAt (fun y => -V y) p

/-- The function `V` is **Green's function** of the window with the pole `q`. -/
structure IsGreen (A : S → ℝ) (q : S) (V : S → ℝ) : Prop where
  self : V q = 0
  off : ∀ p ≠ q, IsGreenAt A V p
  pole : ∀ γ, IsDisc γ → γ 0 = q → ∃ c, ∀ᶠ z in 𝓝[≠] (0 : ℂ), |V (γ z) + Real.log ‖z‖| ≤ c

namespace IsGreenAt

variable {V : S → ℝ} {p : S} (h : IsGreenAt A V p)

include h

theorem le_one (hA : 1 ≤ A p) : V p ≤ 1 := by
  have h1 := h.mul_le
  rwa [min_eq_right hA, one_mul] at h1

theorem lt_one (hV : 1 < V p) : A p < 1 := not_le.1 fun hA => (h.le_one hA).not_gt hV

end IsGreenAt

namespace IsWindow

variable (hA : IsWindow A)

include hA

theorem continuous_level (t : ℝ) : Continuous (level t A) :=
  continuous_const.max (continuous_const.min (continuous_const.sub hA.continuous))

theorem mem_interior {p : S} (hp : A p < 4) : p ∈ (𝓡∂ 2).interior S := by
  by_contra h
  exact (hA.boundary p (by rwa [← ModelWithCorners.compl_interior])).not_gt hp

end IsWindow

variable [BorderedRiemannSurface S]

/-- The logarithms of two coordinates with the same centre differ by a bounded function. -/
theorem IsDisc.exists_abs_log_sub_le {γ δ : ℂ → S} (hγ : IsDisc γ) (hδ : IsDisc δ)
    (h : γ 0 = δ 0) : ∃ τ : ℂ → ℂ, Tendsto τ (𝓝[≠] 0) (𝓝[≠] 0) ∧ (∀ᶠ z in 𝓝 0, δ z = γ (τ z)) ∧
      ∃ c, ∀ᶠ z in 𝓝[≠] (0 : ℂ), |Real.log ‖τ z‖ - Real.log ‖z‖| ≤ c := by
  obtain ⟨τ, hτ, hτ0, hδτ⟩ := hγ.exists_analyticAt hδ h
  obtain ⟨σ, hσ, hσ0, hγσ⟩ := hδ.exists_analyticAt hγ h.symm
  have ht : Tendsto τ (𝓝 0) (𝓝 0) := by
    have := hτ.continuousAt
    rwa [ContinuousAt, hτ0] at this
  -- the inverse
  obtain ⟨U, hU, hinj⟩ := hδ.1
  have hst : ∀ᶠ z in 𝓝 (0 : ℂ), σ (τ z) = z := by
    have h1 : Tendsto (fun z => σ (τ z)) (𝓝 0) (𝓝 0) := by
      have := hσ.continuousAt
      rw [ContinuousAt, hσ0] at this
      exact this.comp ht
    filter_upwards [hδτ, ht.eventually hγσ, h1.eventually_mem hU, hU] with z h2 h3 h4 h5
    exact hinj h4 h5 (h3.symm.trans h2.symm)
  have hb {ρ : ℂ → ℂ} (hρ : AnalyticAt ℂ ρ 0) (hρ0 : ρ 0 = 0) :
      ∃ C > 0, ∀ᶠ z in 𝓝 (0 : ℂ), ‖ρ z‖ ≤ C * ‖z‖ := by
    obtain ⟨C, hC, h1⟩ := (hρ.differentiableAt.isBigO_sub).exists_pos
    exact ⟨C, hC, h1.bound.mono fun z hz => by simpa [hρ0] using hz⟩
  obtain ⟨C, hC, h1⟩ := hb hτ hτ0
  obtain ⟨C', hC', h2⟩ := hb hσ hσ0
  have h3 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), τ z ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hst, eventually_mem_nhdsWithin] with z h4 h5 h6
    exact h5 (by rw [mem_singleton_iff, ← h4, h6, hσ0])
  refine ⟨τ, tendsto_nhdsWithin_iff.2 ⟨ht.mono_left nhdsWithin_le_nhds, h3⟩, hδτ,
    max (Real.log C) (Real.log C'), ?_⟩
  filter_upwards [h3, eventually_mem_nhdsWithin, nhdsWithin_le_nhds h1,
    nhdsWithin_le_nhds (ht.eventually h2), nhdsWithin_le_nhds hst] with z h4 h5 h6 h7 h8
  have h5' : 0 < ‖z‖ := norm_pos_iff.2 h5
  have h4' : 0 < ‖τ z‖ := norm_pos_iff.2 h4
  rw [h8] at h7
  have h9 := Real.log_le_log h4' h6
  have h10 := Real.log_le_log h5' h7
  rw [Real.log_mul hC.ne' h5'.ne'] at h9
  rw [Real.log_mul hC'.ne' h4'.ne'] at h10
  rw [abs_le]
  constructor
  · linarith [le_max_right (Real.log C) (Real.log C')]
  · linarith [le_max_left (Real.log C) (Real.log C')]

/-- **Green's functions** exist. -/
theorem IsWindow.exists_isGreen [CompactSpace S] (hA : IsWindow A) {q : S} (hq : A q < 0) :
    ∃ V, IsGreen A q V := by
  classical
  obtain ⟨γ, hγ, rfl⟩ := exists_isDisc (hA.mem_interior (hq.trans (by norm_num)))
  obtain ⟨r, hr0, hr, hrA⟩ : ∃ r > 0, IsDiscOn γ (4 * r) ∧
      ∀ z ∈ closedBall (0 : ℂ) (4 * r), A (γ z) < 0 :=
    hγ.exists_isDiscOn (hA.continuous.continuousAt.eventually_mem (gt_mem_nhds hq))
  have hinv {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (4 * r)) {p : S → Prop} :
      (∀ᶠ q in 𝓝 (γ z), p q) ↔ ∀ᶠ y in 𝓝 z, p (γ y) := by rw [← (hr.2 z hz).2, eventually_map]
  obtain ⟨η, hη0, ⟨c, hηc⟩, hη, hηs⟩ := exists_pole (hA.continuous_level 4)
    (fun p => level_nonneg) (fun p => level_le_one)
    (fun p hp => level_eq_zero (hA.boundary p hp))
    (fun p => (hA.component p).imp fun q hq => ⟨hq.1, level_eq_zero hq.2⟩) hr0 hr
    (fun z hz => level_eq_one (by linarith [hrA z hz]))
  -- the lower obstacle has a pole
  set b := c - Real.log (r / 2) with hb
  let f : S → ℝ := fun p => if p ∈ γ '' closedBall 0 r then max 1 (1 + η p - b) else 1
  have hf1 (p : S) : 1 ≤ f p := by
    simp only [f]
    split_ifs
    exacts [le_max_left _ _, le_rfl]
  have hfη (p : S) : f p ≤ 1 + |b| + η p := by
    have h1 := hη0 p
    have h2 := abs_nonneg b
    have h3 := neg_abs_le b
    simp only [f]
    split_ifs
    · exact max_le (by linarith) (by linarith)
    · linarith
  have hfz {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 4 * r) :
      f (γ z) = max 1 (1 + Real.log (r / 2) - Real.log ‖z‖) := by
    by_cases h : ‖z‖ ≤ r
    · rw [show f (γ z) = _ from if_pos ⟨z, by simpa using h, rfl⟩, hηc z hz0 h, hb]
      congr 1
      ring
    · have h1 : γ z ∉ γ '' closedBall 0 r := by
        rintro ⟨y, hy, hyz⟩
        rw [hr.1 (closedBall_subset_closedBall (by linarith) hy) (by simpa using hz) hyz] at hy
        exact h (by simpa using hy)
      rw [show f (γ z) = _ from if_neg h1, max_eq_left]
      linarith [Real.log_le_log (by positivity) (show r / 2 ≤ ‖z‖ by linarith)]
  have hfnot {p : S} (hp : p ∉ γ '' closedBall 0 r) : f p = 1 := if_neg hp
  have hcl : IsClosed (γ '' closedBall 0 r) := hr.isClosed_image (by linarith)
  have hfc (p : S) (hp : p ≠ γ 0) : ContinuousAt f p := by
    by_cases hp' : p ∈ γ '' closedBall 0 r
    · obtain ⟨z, hz, rfl⟩ := hp'
      have hz0 : z ≠ 0 := fun h => hp (by rw [h])
      have hz4 : z ∈ ball (0 : ℂ) (4 * r) := closedBall_subset_ball (by linarith) hz
      rw [ContinuousAt, ← (hr.2 z (ball_subset_closedBall hz4)).2, tendsto_map'_iff,
        hfz hz0 (by simpa using ball_subset_closedBall hz4)]
      have h1 : ContinuousAt (fun y : ℂ => max 1 (1 + Real.log (r / 2) - Real.log ‖y‖)) z :=
        continuousAt_const.max (continuousAt_const.sub
          (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz0)))
      refine h1.tendsto.congr' ?_
      filter_upwards [isOpen_ball.mem_nhds hz4, isOpen_compl_singleton.mem_nhds hz0] with y h2 h3
      exact (hfz h3 (by simpa using ball_subset_closedBall h2)).symm
    · exact continuousAt_const.congr (mem_of_superset (hcl.isOpen_compl.mem_nhds hp')
        fun y hy => (hfnot hy).symm)
  have hfs (p : S) (hp : p ≠ γ 0) (hfp : 1 < f p) : IsSubAt f p := by
    have hp' : p ∈ γ '' closedBall 0 r := not_not.1 fun h => hfp.ne' (hfnot h)
    obtain ⟨z, hz, rfl⟩ := hp'
    have hz0 : z ≠ 0 := fun h => hp (by rw [h])
    have hz4 : z ∈ ball (0 : ℂ) (4 * r) := closedBall_subset_ball (by linarith) hz
    refine ⟨?_, ?_⟩
    · filter_upwards [isOpen_compl_singleton.mem_nhds hp] with y hy using hfc y hy
    obtain ⟨F, hF, hF'⟩ := exists_analyticAt_log hz0
    have h1 : AnalyticAt ℂ (fun y => (1 + Real.log (r / 2) : ℝ) - F y) 0 := by fun_prop
    have hadd : Tendsto (fun y : ℂ => z + y) (𝓝 0) (𝓝 z) := by
      have : Continuous fun y : ℂ => z + y := by fun_prop
      simpa using this.tendsto 0
    have h2 : ∀ᶠ y in 𝓝 z, f (γ y) = 1 + Real.log (r / 2) - Real.log ‖y‖ := by
      have h3 : ∀ᶠ y in 𝓝 z, 1 < f (γ y) :=
        (hr.continuousAt (ball_subset_closedBall hz4)).eventually
          ((hfc _ hp).eventually (lt_mem_nhds hfp))
      filter_upwards [isOpen_ball.mem_nhds hz4, isOpen_compl_singleton.mem_nhds hz0, h3] with y
        h4 h5 h6
      rw [hfz h5 (by simpa using ball_subset_closedBall h4)] at h6 ⊢
      exact max_eq_right ((lt_max_iff.1 h6).resolve_left (lt_irrefl _)).le
    have h4 := isSubmean_of_re (s := f) (hr.2 z (ball_subset_closedBall hz4)).1 h1 (by
      filter_upwards [hF', hadd.eventually h2] with y h5 h6
      rw [h6, Complex.sub_re, ← h5, Complex.ofReal_re])
    simpa using h4
  -- the upper obstacle
  set B := 2 + |b| with hB'
  have hB (p : S) : 1 ≤ B + η p := by linarith [hη0 p, abs_nonneg b]
  let M : S → ℝ := fun p => max (min (A p) 1) (B + η p)⁻¹
  have hM0 (p : S) : 0 < M p := lt_max_of_lt_right (inv_pos.2 (by linarith [hB p]))
  have hM1 (p : S) : M p ≤ 1 := max_le (min_le_right _ _) (inv_le_one_of_one_le₀ (hB p))
  have hfA {p : S} (hp : 0 ≤ A p) : f p = 1 := hfnot fun ⟨z, hz, hzp⟩ =>
    (hrA z (closedBall_subset_closedBall (by linarith) hz)).not_ge (hzp ▸ hp)
  have hle (p : S) : f p ≤ 1 / M p := by
    have h1 := hf1 p
    have h2 : M p ≤ 1 / f p := by
      refine max_le ?_ ?_
      · rcases le_total 0 (A p) with h | h
        · rw [hfA h, div_one]
          exact min_le_right _ _
        · exact (min_le_left _ _).trans (h.trans (by positivity))
      · rw [← one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith [hfη p])
    rw [le_div_iff₀ (hM0 p), mul_comm, ← le_div_iff₀ (by linarith)]
    exact h2
  have hMc (p : S) (hp : p ≠ γ 0) : ContinuousAt (fun p => 1 / M p) p := by
    refine continuousAt_const.div ?_ (hM0 p).ne'
    exact (hA.continuous.continuousAt.min continuousAt_const).max
      ((continuousAt_const.add (hη p hp)).inv₀ (zero_lt_one.trans_le (hB p)).ne')
  -- the taut function
  let O : Opens S := ⟨{γ 0}ᶜ, isOpen_compl_singleton⟩
  have := SkeinCount.borderedRiemannSurface_opens O
  have hT := isTaut_taut (S := O) (f := fun p => f p) (Φ := fun p => 1 / M p)
    (continuous_iff_continuousAt.2 fun p => (hfc p p.2).comp continuous_subtype_val.continuousAt)
    (continuous_iff_continuousAt.2 fun p => (hMc p p.2).comp continuous_subtype_val.continuousAt)
    (fun p => hle p) fun p hp => by
      have h1 := hA.boundary p (by rwa [ModelWithCorners.boundary_open] at hp)
      have h2 : M p = 1 := le_antisymm (hM1 _) (le_max_of_le_left (le_min (by linarith) le_rfl))
      simp only [hfA (p := (p : S)) (by linarith), h2, div_one]
  let V : S → ℝ := fun p => if hp : p ∈ O then taut (fun p : O => f p) (fun p => 1 / M p) ⟨p, hp⟩
    else 0
  have hVO : (fun p : O => V p) = taut (fun p : O => f p) fun p => 1 / M p :=
    funext fun p => dif_pos p.2
  rw [← hVO] at hT
  have hV1 (p : S) (hp : p ≠ γ 0) : f p ≤ V p := hT.left_le ⟨p, hp⟩
  have hV2 (p : S) (hp : p ≠ γ 0) : V p ≤ 1 / M p := hT.le_right ⟨p, hp⟩
  have hVc (p : S) (hp : p ≠ γ 0) : ContinuousAt V p :=
    (continuousOn_iff_continuous_domRestrict.2 hT.continuous).continuousAt (O.isOpen.mem_nhds hp)
  have hVc' (p : S) (hp : p ≠ γ 0) : ∀ᶠ y in 𝓝 p, ContinuousAt V y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hp] with y hy using hVc y hy
  have hVs (p : S) (hp : p ≠ γ 0) (h : f p < V p) : IsSubAt V p :=
    ⟨hVc' p hp, isSubmean_of_restrict (p := ⟨p, hp⟩) (hT.isSubmean ⟨p, hp⟩ h)⟩
  have hVs' (p : S) (hp : p ≠ γ 0) (h : V p < 1 / M p) : IsSubAt (fun y => -V y) p :=
    ⟨(hVc' p hp).mono fun y hy => hy.neg,
      isSubmean_of_restrict (s := fun y => -V y) (p := ⟨p, hp⟩) (hT.isSubmean_neg ⟨p, hp⟩ h)⟩
  have hVM (p : S) (hp : p ≠ γ 0) : V p * M p ≤ 1 := (le_div_iff₀ (hM0 p)).1 (hV2 p hp)
  have hVA {p : S} (hp : p ≠ γ 0) (h : 1 < V p) : A p < 1 := by
    by_contra! h1
    have h2 : M p = 1 := le_antisymm (hM1 _) (le_max_of_le_left (le_min h1 le_rfl))
    have h3 := hVM p hp
    rw [h2, mul_one] at h3
    exact h.not_ge h3
  -- the upper obstacle is not touched near the pole
  have hVη (p : S) (hp : p ≠ γ 0) : V p ≤ 1 + |b| + η p := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h0 := hη0 p
    set ε' := ε / (1 + η p)
    have hε' : 0 < ε' := by positivity
    have hεη : ε' * η p ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have h1 : V p - (1 + |b|) - (1 + ε') * η p ≤ 0 := by
      set ρ := min r (Real.exp (c - 1 / ε'))
      have hρ : 0 < ρ := lt_min hr0 (Real.exp_pos _)
      refine le_zero_off (D := fun y => V y - (1 + |b|) - (1 + ε') * η y) (W := {γ 0}) (C := ∅)
        (hr.isOpen_image (t := ρ) ((min_le_left _ _).trans (by linarith))) ?_ isClosed_empty ?_
        (by simp) ?_ ?_ ?_ hp (by simp)
      · rw [closure_singleton, singleton_subset_iff]
        exact ⟨0, mem_ball_self hρ, rfl⟩
      · rintro _ ⟨⟨z, hz, rfl⟩, hz0⟩
        have hz0' : z ≠ 0 := fun h => hz0 (by rw [h]; rfl)
        rw [mem_ball_zero_iff, lt_min_iff] at hz
        have h2 := (Real.log_lt_log (norm_pos_iff.2 hz0') hz.2).le
        rw [Real.log_exp] at h2
        have h3 : 1 ≤ ε' * η (γ z) := by
          rw [hηc z hz0' hz.1.le, mul_comm, ← div_le_iff₀ hε']
          linarith
        have h4 : V (γ z) ≤ B + η (γ z) := (hV2 _ hz0).trans (by
          rw [div_le_iff₀ (hM0 _), ← div_le_iff₀' (by linarith [hB (γ z)]), one_div]
          exact le_max_right _ _)
        show V (γ z) - (1 + |b|) - (1 + ε') * η (γ z) ≤ 0
        linarith
      · intro y hy _
        rw [closure_singleton] at hy
        exact ((hVc y hy).sub continuousAt_const).sub (continuousAt_const.mul (hη y hy))
      · intro y hy _ hyD
        have hy0 : y ≠ γ 0 := fun h => hy (h ▸ ⟨0, mem_ball_self hρ, rfl⟩)
        have h2 : 0 ≤ ε' * η y := mul_nonneg hε'.le (hη0 y)
        have h3 : f y < V y := (hfη y).trans_lt (by linarith)
        have h4 := hVA hy0 ((hf1 y).trans_lt h3)
        refine ⟨hA.mem_interior (h4.trans (by norm_num)), ?_⟩
        refine (((hVs y hy0 h3).add (isSubAt_const (-(1 + |b|)))).add
          ((hηs y hy0 (level_eq_one (by linarith))).const_mul
            (by linarith : 0 ≤ 1 + ε'))).congr (Eventually.of_forall fun x => ?_)
        ring
      · intro y
        obtain ⟨x, hx, hx'⟩ := hA.component y
        refine ⟨x, hx, fun hx0 _ => ?_⟩
        have h2 : V x ≤ 1 := not_lt.1 fun h => (hVA hx0 h).not_ge (by linarith)
        have h3 : 0 ≤ (1 + ε') * η x := mul_nonneg (by linarith) (hη0 x)
        linarith [abs_nonneg b]
    linarith
  refine ⟨V, dif_neg fun h => h rfl, fun p hp => ⟨(hf1 p).trans (hV1 p hp), ?_, hVc p hp,
    fun h => ?_, fun h => hVs' p hp ?_⟩, fun δ hδ hδ0 => ?_⟩
  · refine (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_).trans ((mul_comm _ _).trans_le
      (hVM p hp))
    linarith [hf1 p, hV1 p hp]
  · rcases (hV1 p hp).lt_or_eq with h1 | h1
    · exact hVs p hp h1
    · refine (hfs p hp (h1 ▸ h)).of_le (hVc' p hp) ?_ h1.ge
      filter_upwards [isOpen_compl_singleton.mem_nhds hp] with y hy using hV1 y hy
  · have h1 := (hf1 p).trans (hV1 p hp)
    rw [lt_div_iff₀ (hM0 p)]
    rcases max_cases (min (A p) 1) (B + η p)⁻¹ with h2 | h2
    · rw [show M p = _ from h2.1]
      rcases le_total (A p) 1 with h3 | h3
      · rwa [min_eq_left h3, mul_comm]
      · exact absurd h (not_lt.2 (by nlinarith))
    · rw [show M p = _ from h2.1, ← div_eq_mul_inv, div_lt_one (by linarith [hB p])]
      linarith [hVη p hp]
  · obtain ⟨τ, hτ, hδτ, c', hc'⟩ := hγ.exists_abs_log_sub_le hδ hδ0.symm
    refine ⟨c' + (1 + |b| + |c| + |1 + Real.log (r / 2)|), ?_⟩
    filter_upwards [hτ.eventually (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
      (ball_mem_nhds (0 : ℂ) hr0))), nhdsWithin_le_nhds hδτ, hc'] with z h1 h2 h3
    have h4 : ‖τ z‖ < r := by simpa using h1.2
    have h5 : γ (τ z) ≠ γ 0 := fun h => h1.1 (hr.1 (by simpa using by linarith)
      (mem_closedBall_self (by linarith)) h)
    have h6 := hVη _ h5
    have h7 := hV1 _ h5
    rw [hηc _ h1.1 h4.le] at h6
    rw [hfz h1.1 (by linarith)] at h7
    have h8 := (le_max_right _ _).trans h7
    have h9 := abs_le.1 h3
    rw [h2, abs_le]
    constructor
    · linarith [neg_abs_le (1 + Real.log (r / 2)), abs_nonneg b, abs_nonneg c]
    · linarith [le_abs_self c, abs_nonneg (1 + Real.log (r / 2))]

end BareCurves.Sheets
