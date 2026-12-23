/-
Lemmas only: two strands in a cube are moved to others that turn by the same angle.
-/
import Canon.Lemmas.BareCurves.FieldTurns
import Canon.Lemmas.BareCurves.LinkMoves
import Canon.Lemmas.Tangle.FramingClass

/-!
# Moving two strands in a cube

Two strands along the first axis of a cube are moved to any other two that agree with them near the
ends and turn round each other by the same angle. The value of the link does not change.

## Main definitions

* `BareCurves.across θ w`: the point at `θ` along the first axis and `w` across it.
* `BareCurves.strandMove s D`: the map that moves the strands `s` by `D`.
* `BareCurves.strandPair M E`: two strands by their middle and half their distance.

## Main results

* `BareCurves.IsSkeinValue.exists_strands`: the strands are moved in a family.
* `BareCurves.IsSkeinValue.exists_strandPair`: **two strands are moved to any others** with the same
  ends and the same turn.

This file contains definitions for lemmas only.
-/

open Function Homfly Set Skein Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {part : R3 → ι} {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → V} {φ : R3 → R3}

/-- The point of the cube at `θ` along the first axis and `w` across it. -/
def across (θ : ℝ) (w : ℂ) : R3 :=
  !₂[θ, w.re, w.im]

/-- A cutoff that is `1` for `|θ| ≤ 5 / 2` and `0` for `3 ≤ |θ|`. -/
def strandCut (θ : ℝ) : ℝ :=
  Real.smoothTransition ((9 - θ ^ 2) / (11 / 4))

theorem contDiff_strandCut : ContDiff ℝ ∞ strandCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem strandCut_eq_one {θ : ℝ} (h : |θ| ≤ 5 / 2) : strandCut θ = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs θ, abs_nonneg θ])

/-- The squared distance of two strands, made positive beyond the cube, is positive. -/
theorem norm_sq_add_cut_pos {d : ℝ → ℂ} (hd : ∀ θ ∈ Icc (-3 : ℝ) 3, d θ ≠ 0) (θ : ℝ) :
    0 < ‖d θ‖ ^ 2 + (1 - strandCut θ) := by
  have h1 : 0 ≤ 1 - strandCut θ := sub_nonneg.2 (Real.smoothTransition.le_one _)
  by_cases h : θ ∈ Icc (-3 : ℝ) 3
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 (hd θ h)) 2) h1
  · have h0 : strandCut θ = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by
        have : 3 < |θ| := by
          by_contra h'
          exact h (abs_le.1 (not_lt.1 h'))
        nlinarith [sq_abs θ, abs_nonneg θ]) (by norm_num))
    rw [h0]
    positivity

/-- The squared distance of two strands, made positive beyond the cube. -/
def strandGap (s : Fin 2 → ℝ → ℂ) (θ : ℝ) : ℝ :=
  ‖s 0 θ - s 1 θ‖ ^ 2 + (1 - strandCut θ)

theorem strandGap_pos {s : Fin 2 → ℝ → ℂ} (hs : ∀ θ ∈ Icc (-3 : ℝ) 3, s 0 θ ≠ s 1 θ) (θ : ℝ) :
    0 < strandGap s θ :=
  norm_sq_add_cut_pos (fun θ hθ => sub_ne_zero.2 (hs θ hθ)) θ

theorem contDiff_strandGap {s : Fin 2 → ℝ → ℂ} (hs : ∀ r, ContDiff ℝ ∞ (s r)) :
    ContDiff ℝ ∞ (strandGap s) :=
  (((hs 0).sub (hs 1)).norm_sq ℝ).add (contDiff_const.sub contDiff_strandCut)

/-- The share of the first strand in the motion at a point. -/
def strandShare (s : Fin 2 → ℝ → ℂ) (θ : ℝ) (w : ℂ) : ℝ :=
  Real.smoothTransition (1 / 2 + (‖w - s 1 θ‖ ^ 2 - ‖w - s 0 θ‖ ^ 2) / strandGap s θ)

/-- The place of a point across the first axis. -/
def acrossPart : R3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).smulRight Complex.I

@[simp]
theorem acrossPart_across (θ : ℝ) (w : ℂ) : acrossPart (across θ w) = w := by
  apply Complex.ext <;> simp [acrossPart, across]

@[simp]
theorem across_zero (θ : ℝ) (w : ℂ) : across θ w 0 = θ := rfl

theorem across_add (θ θ' : ℝ) (w w' : ℂ) :
    across (θ + θ') (w + w') = across θ w + across θ' w' := by
  ext k
  fin_cases k <;> simp [across]

theorem contDiff_across {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {g : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => across (f x) (g x) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact hf
  · exact Complex.reCLM.contDiff.comp hg
  · exact Complex.imCLM.contDiff.comp hg

/-- The map of the cube that moves the strands `s` by `D`. -/
def strandMove (s D : Fin 2 → ℝ → ℂ) (p : R3) : R3 :=
  p + across 0 (Real.smoothTransition ((6 - ‖acrossPart p‖ ^ 2) / 4) •
    (strandShare s (p 0) (acrossPart p) • D 0 (p 0) +
      (1 - strandShare s (p 0) (acrossPart p)) • D 1 (p 0)))

variable {s D : Fin 2 → ℝ → ℂ}

theorem contDiff_strandMove {D : ℝ → Fin 2 → ℝ → ℂ} (hs : ∀ r, ContDiff ℝ ∞ (s r))
    (hne : ∀ θ ∈ Icc (-3 : ℝ) 3, s 0 θ ≠ s 1 θ)
    (hD : ∀ r, ContDiff ℝ ∞ fun q : ℝ × ℝ => D q.1 r q.2) :
    ContDiff ℝ ∞ fun q : ℝ × R3 => strandMove s (D q.1) q.2 := by
  have hp0 : ContDiff ℝ ∞ fun q : ℝ × R3 => q.2 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun q : ℝ × R3 => acrossPart q.2 := acrossPart.contDiff.comp contDiff_snd
  have hq : ContDiff ℝ ∞ fun q : ℝ × R3 => (q.1, q.2 0) := contDiff_fst.prodMk hp0
  have hχ : ContDiff ℝ ∞ fun q : ℝ × R3 => strandShare s (q.2 0) (acrossPart q.2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add
      ((((hw.sub ((hs 1).comp hp0)).norm_sq ℝ).sub ((hw.sub ((hs 0).comp hp0)).norm_sq ℝ)).div
        ((contDiff_strandGap hs).comp hp0) fun q => (strandGap_pos hne _).ne'))
  exact contDiff_snd.add (contDiff_across contDiff_const
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.sub (hw.norm_sq ℝ)).div_const _)).smul
      ((hχ.smul ((hD 0).comp hq)).add ((contDiff_const.sub hχ).smul ((hD 1).comp hq)))))

/-- Near a strand the motion is the translation of the strand. -/
theorem eventually_strandMove (hne : ∀ θ ∈ Icc (-3 : ℝ) 3, s 0 θ ≠ s 1 θ)
    (hs1 : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖s r θ‖ ≤ 1) (hD : ∀ r θ, 2 ≤ |θ| → D r θ = 0) (r : Fin 2)
    (θ : ℝ) : ∀ᶠ w in 𝓝 (s r θ), strandMove s D (across θ w) = across θ (w + D r θ) := by
  by_cases hθ : 2 ≤ |θ|
  · exact .of_forall fun w => by
      have h0 : across 0 0 = 0 := by ext k; fin_cases k <;> simp [across]
      simp [strandMove, hD _ θ hθ, h0]
  have hθ3 : θ ∈ Icc (-3 : ℝ) 3 := abs_le.1 (by linarith)
  have hgap : strandGap s θ = ‖s 0 θ - s 1 θ‖ ^ 2 := by
    rw [strandGap, strandCut_eq_one (by linarith), sub_self, add_zero]
  have hpos : 0 < ‖s 0 θ - s 1 θ‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne θ hθ3))) 2
  have hκ : ∀ᶠ w in 𝓝 (s r θ), Real.smoothTransition ((6 - ‖w‖ ^ 2) / 4) = 1 := by
    have hc : Continuous fun w : ℂ => (6 - ‖w‖ ^ 2) / 4 := by fun_prop
    have h1 : 1 < (6 - ‖s r θ‖ ^ 2) / 4 := by nlinarith [hs1 r θ hθ3, norm_nonneg (s r θ)]
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h1)] with w hw
    exact Real.smoothTransition.one_of_one_le hw.le
  have hc : Continuous fun w : ℂ =>
      1 / 2 + (‖w - s 1 θ‖ ^ 2 - ‖w - s 0 θ‖ ^ 2) / strandGap s θ := by fun_prop
  have hfin : ∀ w, across θ w + across 0 (D r θ) = across θ (w + D r θ) := fun w => by
    rw [← across_add, add_zero]
  match r with
  | 0 =>
    have h1 : 1 < 1 / 2 + (‖s 0 θ - s 1 θ‖ ^ 2 - ‖s 0 θ - s 0 θ‖ ^ 2) / strandGap s θ := by
      rw [hgap, sub_self, norm_zero]
      norm_num [hpos.ne']
    filter_upwards [hκ, hc.continuousAt.eventually (lt_mem_nhds h1)] with w hw hw'
    have h2 : strandShare s θ w = 1 := Real.smoothTransition.one_of_one_le hw'.le
    simp [strandMove, hw, h2, hfin]
  | 1 =>
    have h1 : 1 / 2 + (‖s 1 θ - s 1 θ‖ ^ 2 - ‖s 1 θ - s 0 θ‖ ^ 2) / strandGap s θ < 0 := by
      rw [hgap, sub_self, norm_zero, norm_sub_rev (s 1 θ)]
      norm_num [neg_div, hpos.ne']
    filter_upwards [hκ, hc.continuousAt.eventually (gt_mem_nhds h1)] with w hw hw'
    have h2 : strandShare s θ w = 0 := Real.smoothTransition.zero_of_nonpos hw'.le
    simp [strandMove, hw, h2, hfin]

/-- The framed points of a strand are moved to those of the moved strand. -/
theorem pushPoints_strandMove (hs : ∀ r, ContDiff ℝ ∞ (s r)) (hDs : ∀ r, ContDiff ℝ ∞ (D r))
    (hne : ∀ θ ∈ Icc (-3 : ℝ) 3, s 0 θ ≠ s 1 θ)
    (hs1 : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖s r θ‖ ≤ 1) (hD : ∀ r θ, 2 ≤ |θ| → D r θ = 0) (r : Fin 2)
    (θ a e b : ℝ) : pushPoints (strandMove s D) (across θ (s r θ),
      a • deriv (fun θ => across θ (s r θ)) θ,
      e • vertical + b • deriv (fun θ => across θ (s r θ)) θ) = (across θ (s r θ + D r θ),
      a • deriv (fun θ => across θ (s r θ + D r θ)) θ,
      e • vertical + b • deriv (fun θ => across θ (s r θ + D r θ)) θ) := by
  have hG : Differentiable ℝ (strandMove s D) := by
    have h := (contDiff_strandMove hs hne (D := fun _ => D) fun r => (hDs r).comp contDiff_snd).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
    exact h.differentiable (by simp)
  have hev := eventually_strandMove hne hs1 hD
  have h1 : strandMove s D ∘ (fun θ => across θ (s r θ)) = fun θ => across θ (s r θ + D r θ) :=
    funext fun θ => (hev r θ).self_of_nhds
  have h2 : fderiv ℝ (strandMove s D) (across θ (s r θ)) (deriv (fun θ => across θ (s r θ)) θ) =
      deriv (fun θ => across θ (s r θ + D r θ)) θ := by
    rw [← h1]
    exact ((hG _).hasFDerivAt.comp_hasDerivAt θ
      ((contDiff_across contDiff_id (hs r)).differentiable (by simp) θ).hasDerivAt).deriv.symm
  have h3 : fderiv ℝ (strandMove s D) (across θ (s r θ)) vertical = vertical := by
    have hl : ∀ w, HasDerivAt (fun t : ℝ => across θ (w + t • Complex.I)) vertical 0 := fun w => by
      have e : (fun t : ℝ => across θ (w + t • Complex.I)) =
          fun t => across θ w + t • vertical := by
        funext t
        ext k
        fin_cases k <;> simp [across, vertical]
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add (across θ w)
    have hc : Filter.Tendsto (fun t : ℝ => s r θ + t • Complex.I) (𝓝 0) (𝓝 (s r θ)) := by
      have : Continuous fun t : ℝ => s r θ + t • Complex.I := by fun_prop
      simpa using this.tendsto 0
    have h4 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hG (across θ (s r θ))).hasFDerivAt
      (hl (s r θ)) (by simp)
    refine h4.unique (((hl (s r θ + D r θ))).congr_of_eventuallyEq ?_)
    filter_upwards [hc.eventually (hev r θ)] with t ht
    rw [comp_apply, ht, add_right_comm]
  simp [pushPoints, h2, h3, (hev r θ).self_of_nhds]

/-- **Two strands in a cube are moved in a family** of strands that stay apart. -/
theorem IsSkeinValue.exists_strands (hΦ : IsSkeinValue part a z Φ)
    (hφ : IsChartIn (thickening F) φ) {T : ClosedLink F} {s : ℝ → Fin 2 → ℝ → ℂ}
    (hs : ∀ r, ContDiff ℝ ∞ fun q : ℝ × ℝ => s q.1 r q.2)
    (h1 : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖s 0 r θ‖ ≤ 1)
    (h3 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖s u r θ‖ ≤ 3)
    (hends : ∀ u r θ, 2 ≤ |θ| → s u r θ = s 0 r θ)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-3 : ℝ) 3, s u 0 θ ≠ s u 1 θ)
    (hT : ShowsPicture φ (twoStrands (s 0)) T) :
    ∃ T' : ClosedLink F, Φ T' = Φ T ∧ ShowsPicture φ (twoStrands (s 1)) T' ∧ AgreeOff φ T T' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsu : ∀ u r, ContDiff ℝ ∞ (s u r) := fun u r =>
    (hs r).comp (contDiff_const.prodMk contDiff_id)
  let D : ℝ → Fin 2 → ℝ → ℂ := fun u r θ => s u r θ - s 0 r θ
  have hDs : ∀ r, ContDiff ℝ ∞ fun q : ℝ × ℝ => D q.1 r q.2 := fun r =>
    (hs r).sub ((hsu 0 r).comp contDiff_snd)
  have hD : ∀ u r θ, 2 ≤ |θ| → D u r θ = 0 := fun u r θ h => sub_eq_zero.2 (hends u r θ h)
  have hpush := fun u => pushPoints_strandMove (hsu 0) (D := D u)
    (fun r => (hsu u r).sub (hsu 0 r)) (hne 0 h0) h1 (hD u)
  simp only [D, add_sub_cancel] at hpush
  -- the framed points in the picture
  have hP : ∀ q ∈ twoStrands (s 0), q.1 ∈ standardBall → ∃ r, ∃ θ ∈ Icc (-3 : ℝ) 3, ∃ a e b : ℝ,
      0 < a ∧ 0 < e ∧ q = (across θ (s 0 r θ), a • deriv (fun θ => across θ (s 0 r θ)) θ,
        e • vertical + b • deriv (fun θ => across θ (s 0 r θ)) θ) := fun q hq hqb => by
    obtain ⟨r, θ, -, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
    exact ⟨r, θ, abs_le.1 (hqb 0), a, e, b, ha, he, rfl⟩
  have hball : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, across θ (s u r θ) ∈ standardBall :=
    fun u hu r θ hθ k => by
      fin_cases k
      · exact abs_le.2 hθ
      · exact (Complex.abs_re_le_norm _).trans (h3 u hu r θ hθ)
      · exact (Complex.abs_im_le_norm _).trans (h3 u hu r θ hθ)
  have hdc : ∀ u r θ, deriv (fun θ => across θ (s u r θ)) θ 0 = 1 := fun u r θ => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ
      ((contDiff_across contDiff_id (hsu u r)).differentiable (by simp) θ).hasDerivAt
    exact h.unique (hasDerivAt_id θ)
  have hz : across 0 0 = 0 := by ext k; fin_cases k <;> simp [across]
  have hout : ∀ u x k, 5 / 2 ≤ |x k| → strandMove (s 0) (D u) x = x := fun u x k hk => by
    by_cases h : k = 0
    · subst h
      simp [strandMove, hD u _ (x 0) (by linarith), hz]
    · have hn : (5 / 2) ^ 2 ≤ ‖acrossPart x‖ ^ 2 := by
        refine pow_le_pow_left₀ (by norm_num) (hk.trans ?_) 2
        fin_cases k
        · exact absurd rfl h
        · simpa [acrossPart] using Complex.abs_re_le_norm (acrossPart x)
        · simpa [acrossPart] using Complex.abs_im_le_norm (acrossPart x)
      have h0 : Real.smoothTransition ((6 - ‖acrossPart x‖ ^ 2) / 4) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [strandMove, h0, hz]
  have hval : ∀ u r θ, strandMove (s 0) (D u) (across θ (s 0 r θ)) = across θ (s u r θ) :=
    fun u r θ => congrArg Prod.fst (hpush u r θ 1 1 0)
  obtain ⟨T', hT', hs', ha⟩ := hΦ.exists_move hφ hT (G := fun u => strandMove (s 0) (D u))
    (contDiff_strandMove (hsu 0) (hne 0 h0) hDs) (fun x => by simp [strandMove, D, hz]) hout
    (fun u hu q hq hqb => by
      obtain ⟨r, θ, hθ, a, e, b, -, -, rfl⟩ := hP q hq hqb
      simp only [hval]
      exact hball u hu r θ hθ)
    (fun u hu q hq q' hq' hqb hqb' h => by
      obtain ⟨r, θ, hθ, a, e, b, -, -, rfl⟩ := hP q hq hqb
      obtain ⟨r', θ', hθ', a', e', b', -, -, rfl⟩ := hP q' hq' hqb'
      simp only [hval] at h
      obtain rfl : θ = θ' := congrArg (fun p : R3 => p 0) h
      have hw : s u r θ = s u r' θ := by simpa using congrArg acrossPart h
      obtain rfl : r = r' := by
        by_contra hr
        have h2 := hne u hu θ hθ
        fin_cases r <;> fin_cases r' <;> first | exact hr rfl | exact h2 hw | exact h2 hw.symm
      rfl)
    (fun u hu q hq hqb => by
      obtain ⟨r, θ, hθ, a, e, b, ha, he, rfl⟩ := hP q hq hqb
      have h := hpush u r θ a e b
      simp only [pushPoints, Prod.mk.injEq] at h
      rw [show fderiv ℝ (strandMove (s 0) (D u)) _ _ = _ from h.2.1,
        show fderiv ℝ (strandMove (s 0) (D u)) _ _ = _ from h.2.2, LinearIndependent.pair_iff]
      intro x y hxy
      have e0 := congrArg (fun p : R3 => p 0) hxy
      have e2 := congrArg (fun p : R3 => p 2) hxy
      simp [hdc, vertical] at e0 e2
      have hy : y = 0 := by
        have h2 : y * e = 0 := by
          linear_combination e2 - deriv (fun θ => across θ (s u r θ)) θ 2 * e0
        exact (mul_eq_zero.1 h2).resolve_right he.ne'
      subst hy
      exact ⟨by simpa [ha.ne'] using e0, rfl⟩)
  refine ⟨T', hT', ?_, ha⟩
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e : pushPoints (strandMove (s 0) (D 1)) '' (twoStrands (s 0) ∩ Prod.fst ⁻¹' standardBall) =
      twoStrands (s 1) ∩ Prod.fst ⁻¹' standardBall := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, ⟨hq, hqb⟩, rfl⟩
      obtain ⟨r, θ, hθ, a, e, b, ha, he, rfl⟩ := hP q hq hqb
      rw [hpush]
      exact ⟨mem_iUnion.2 ⟨r, θ, mem_univ _, a, e, b, ha, he, rfl⟩, hball 1 h1' r θ hθ⟩
    · rintro q ⟨hq, hqb⟩
      obtain ⟨r, θ, -, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
      exact ⟨_, ⟨mem_iUnion.2 ⟨r, θ, mem_univ _, a, e, b, ha, he, rfl⟩,
        hball 0 h0 r θ (abs_le.1 (hqb 0))⟩, hpush 1 r θ a e b⟩
  rw [ShowsPicture, hs', e, inter_assoc, inter_self]

/-- Two functions without zeros with the same ends that turn by the same angle differ by a factor
with a logarithm that vanishes at the ends. -/
theorem exists_log_of_turn {d E : ℝ → ℂ} (hd : ContDiff ℝ ∞ d) (hE : ContDiff ℝ ∞ E)
    (hd0 : ∀ θ ∈ Icc (-3 : ℝ) 3, d θ ≠ 0) (hE0 : ∀ θ ∈ Icc (-3 : ℝ) 3, E θ ≠ 0)
    (hdE : ∀ θ, 2 ≤ |θ| → d θ = E θ) {ϑ ϑ' : ℝ → ℝ} (hϑ : Continuous ϑ) (hϑ' : Continuous ϑ')
    (h : ∀ θ ∈ Icc (-3 : ℝ) 3, d θ = ‖d θ‖ * Complex.exp (ϑ θ * Complex.I))
    (h' : ∀ θ ∈ Icc (-3 : ℝ) 3, E θ = ‖E θ‖ * Complex.exp (ϑ' θ * Complex.I))
    (hα : ϑ 3 - ϑ (-3) = ϑ' 3 - ϑ' (-3)) :
    ∃ l : ℝ → ℂ, ContDiff ℝ ∞ l ∧ (∀ θ, 2 ≤ |θ| → l θ = 0) ∧
      ∀ θ, d θ * Complex.exp (l θ) = E θ := by
  let q : ℝ → ℂ := fun θ =>
    1 + (‖d θ‖ ^ 2 + (1 - strandCut θ))⁻¹ • ((E θ - d θ) * starRingEnd ℂ (d θ))
  have hN := norm_sq_add_cut_pos hd0
  have hq : ContDiff ℝ ∞ q := contDiff_const.add
    ((((hd.norm_sq ℝ).add (contDiff_const.sub contDiff_strandCut)).inv fun θ => (hN θ).ne').smul
      ((hE.sub hd).mul (Complex.conjCLE.contDiff.comp hd)))
  have hq1 : ∀ θ, 2 ≤ |θ| → q θ = 1 := fun θ h => by simp [q, hdE θ h]
  have hdq : ∀ θ, d θ * q θ = E θ := fun θ => by
    by_cases h : |θ| ≤ 5 / 2
    · have hθ := hd0 θ (abs_le.1 (h.trans (by norm_num)))
      have h1 : d θ * starRingEnd ℂ (d θ) = (‖d θ‖ ^ 2 : ℝ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : ((‖d θ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (pow_pos (norm_pos_iff.2 hθ) 2).ne'
      simp only [q, strandCut_eq_one h, sub_self, add_zero, Complex.real_smul, Complex.ofReal_inv]
      rw [mul_add, mul_one, mul_left_comm, mul_left_comm (d θ), h1, mul_left_comm,
        inv_mul_cancel₀ h2]
      ring
    · rw [hq1 θ (by linarith), mul_one, hdE θ (by linarith)]
  have hq0 : ∀ θ, q θ ≠ 0 := fun θ h => by
    by_cases h3 : θ ∈ Icc (-3 : ℝ) 3
    · exact hE0 θ h3 (by rw [← hdq, h, mul_zero])
    · have : 3 < |θ| := not_le.1 fun h' => h3 (abs_le.1 h')
      rw [hq1 θ (by linarith)] at h
      exact one_ne_zero h
  obtain ⟨L, hL, -, hqL⟩ := TangleB.Curve.exists_contDiff_log hq hq0
  have hl : ∀ θ, Complex.exp (L θ - L (-3)) = q θ := fun θ => by
    have h3 := hqL (-3)
    rw [hq1 (-3) (by norm_num)] at h3
    rw [Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _), hqL θ, mul_right_comm, ← h3, one_mul]
  have hc : Continuous fun θ => L θ - L (-3) := hL.continuous.sub continuous_const
  have h3 : L 3 - L (-3) = 0 := by
    have hn : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → (∀ θ ∈ Icc (-3 : ℝ) 3, f θ ≠ 0) →
        ContinuousOn (fun θ => Real.log ‖f θ‖) (Icc (-3) 3) := fun hf hf0 =>
      hf.continuous.norm.continuousOn.log fun θ hθ => (norm_pos_iff.2 (hf0 θ hθ)).ne'
    have h4 := eqOn_of_exp_eq isPreconnected_Icc (h := fun θ =>
      ((Real.log ‖E θ‖ - Real.log ‖d θ‖ : ℝ) : ℂ) +
        ((ϑ' θ - ϑ θ - (ϑ' (-3) - ϑ (-3)) : ℝ) : ℂ) * Complex.I) hc.continuousOn ?_ (fun θ hθ => ?_)
      (left_mem_Icc.2 (by norm_num)) ?_ (right_mem_Icc.2 (by norm_num : (-3 : ℝ) ≤ 3))
    · simp only at h4
      rw [h4, hdE 3 (by norm_num), show ϑ' 3 - ϑ 3 - (ϑ' (-3) - ϑ (-3)) = 0 by linarith]
      simp
    · exact (Complex.continuous_ofReal.comp_continuousOn ((hn hE hE0).sub (hn hd hd0))).add
        ((Complex.continuous_ofReal.comp ((hϑ'.sub hϑ).sub continuous_const)).continuousOn.mul
          continuousOn_const)
    · have hm : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := left_mem_Icc.2 (by norm_num)
      have h0 : Complex.exp (ϑ' (-3) * Complex.I) = Complex.exp (ϑ (-3) * Complex.I) := by
        have e := (h (-3) hm).symm.trans ((hdE (-3) (by norm_num)).trans (h' (-3) hm))
        rw [hdE (-3) (by norm_num)] at e
        exact (mul_left_cancel₀ (by exact_mod_cast (norm_pos_iff.2 (hE0 _ hm)).ne') e).symm
      have hdn := norm_pos_iff.2 (hd0 θ hθ)
      have hEn := norm_pos_iff.2 (hE0 θ hθ)
      have hdn' : ((‖d θ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdn.ne'
      rw [hl]
      refine mul_left_cancel₀ (hd0 θ hθ) ((hdq θ).trans ?_)
      have e1 : Complex.exp ((Real.log ‖E θ‖ - Real.log ‖d θ‖ : ℝ) : ℂ) = ‖E θ‖ / ‖d θ‖ := by
        rw [← Complex.ofReal_exp, Real.exp_sub, Real.exp_log hEn, Real.exp_log hdn]
        push_cast
        rfl
      have e2 : Complex.exp (((ϑ' θ - ϑ θ - (ϑ' (-3) - ϑ (-3)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (ϑ' θ * Complex.I) / Complex.exp (ϑ θ * Complex.I) := by
        rw [show ((ϑ' θ - ϑ θ - (ϑ' (-3) - ϑ (-3)) : ℝ) : ℂ) * Complex.I = ϑ' θ * Complex.I -
          ϑ θ * Complex.I - (ϑ' (-3) * Complex.I - ϑ (-3) * Complex.I) by push_cast; ring,
          Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, h0, div_self (Complex.exp_ne_zero _),
          div_one]
      have hd' := h θ hθ
      have hE' := h' θ hθ
      rw [Complex.exp_add, e1, e2]
      generalize (‖d θ‖ : ℂ) = n at hd' hdn'
      generalize (‖E θ‖ : ℂ) = n' at hE'
      rw [hE', hd']
      field_simp [Complex.exp_ne_zero]
    · simp [hdE (-3) (by norm_num)]
  refine ⟨fun θ => L θ - L (-3), hL.sub contDiff_const, fun θ hθ => ?_, fun θ => by rw [hl, hdq]⟩
  rcases le_abs.1 hθ with h2 | h2
  · exact eqOn_of_exp_eq isPreconnected_Ici hc.continuousOn continuousOn_const (h := fun _ => 0)
      (fun t ht => by
        rw [hl, hq1 t ((show (2 : ℝ) ≤ t from ht).trans (le_abs_self t)), Complex.exp_zero])
      (show (3 : ℝ) ∈ Ici 2 by norm_num) h3 h2
  · exact eqOn_of_exp_eq isPreconnected_Iic hc.continuousOn continuousOn_const (h := fun _ => 0)
      (fun t ht => by
        rw [hl, hq1 t ((show (2 : ℝ) ≤ -t by linarith [show t ≤ -2 from ht]).trans (neg_le_abs t)),
          Complex.exp_zero])
      (show (-3 : ℝ) ∈ Iic (-2) by norm_num) (by simp) (show θ ≤ -2 by linarith)

/-- Two strands by their middle and half their distance. -/
def strandPair (M E : ℝ → ℂ) : Fin 2 → ℝ → ℂ :=
  ![fun θ => M θ + E θ, fun θ => M θ - E θ]

theorem strandPair_half (s : Fin 2 → ℝ → ℂ) :
    strandPair (fun θ => (s 0 θ + s 1 θ) / 2) (fun θ => (s 0 θ - s 1 θ) / 2) = s := by
  funext r θ
  fin_cases r <;> simp [strandPair] <;> ring

theorem TurnBy.half {s : Fin 2 → ℝ → ℂ} {α : ℝ} (h : TurnBy s α) :
    ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ ϑ 3 = ϑ (-3) + α ∧ ∀ θ ∈ Icc (-3 : ℝ) 3, (s 0 θ - s 1 θ) / 2 ≠ 0 ∧
      (s 0 θ - s 1 θ) / 2 = ‖(s 0 θ - s 1 θ) / 2‖ * Complex.exp (ϑ θ * Complex.I) := by
  obtain ⟨ϑ, h1, h2, h3⟩ := h
  refine ⟨ϑ, h1, h2, fun θ hθ => ⟨div_ne_zero (sub_ne_zero.2 (h3 θ hθ).1) two_ne_zero, ?_⟩⟩
  conv_lhs => rw [(h3 θ hθ).2]
  rw [norm_div, Complex.norm_ofNat]
  push_cast
  ring

/-- **Two strands are moved to any others** with the same ends that turn by the same angle. -/
theorem IsSkeinValue.exists_strandPair (hΦ : IsSkeinValue part a z Φ)
    (hφ : IsChartIn (thickening F) φ) {T : ClosedLink F} {s : Fin 2 → ℝ → ℂ} {M E : ℝ → ℂ}
    (hs : ∀ r, ContDiff ℝ ∞ (s r)) (hM : ContDiff ℝ ∞ M) (hE : ContDiff ℝ ∞ E)
    (hs1 : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖s r θ‖ ≤ 1) (hM1 : ∀ θ ∈ Icc (-3 : ℝ) 3, ‖M θ‖ ≤ 1)
    (hE1 : ∀ θ ∈ Icc (-3 : ℝ) 3, ‖E θ‖ ≤ 1) (hends : ∀ r θ, 2 ≤ |θ| → s r θ = strandPair M E r θ)
    {α : ℝ} (hα : TurnBy s α) {ϑ : ℝ → ℝ} (hϑ : Continuous ϑ) (hϑα : ϑ 3 = ϑ (-3) + α)
    (hϑE : ∀ θ ∈ Icc (-3 : ℝ) 3, E θ ≠ 0 ∧ E θ = ‖E θ‖ * Complex.exp (ϑ θ * Complex.I))
    (hT : ShowsPicture φ (twoStrands s) T) :
    ∃ T' : ClosedLink F, Φ T' = Φ T ∧ ShowsPicture φ (twoStrands (strandPair M E)) T' ∧
      AgreeOff φ T T' := by
  let m : ℝ → ℂ := fun θ => (s 0 θ + s 1 θ) / 2
  let d : ℝ → ℂ := fun θ => (s 0 θ - s 1 θ) / 2
  have hm : ContDiff ℝ ∞ m := ((hs 0).add (hs 1)).div_const 2
  have hd : ContDiff ℝ ∞ d := ((hs 0).sub (hs 1)).div_const 2
  have hmM : ∀ θ, 2 ≤ |θ| → m θ = M θ := fun θ h => by
    simp only [m, hends 0 θ h, hends 1 θ h]
    simp [strandPair]
  have hdE : ∀ θ, 2 ≤ |θ| → d θ = E θ := fun θ h => by
    simp only [d, hends 0 θ h, hends 1 θ h]
    simp [strandPair]
  have hm1 : ∀ θ ∈ Icc (-3 : ℝ) 3, ‖m θ‖ ≤ 1 := fun θ hθ => by
    rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
    linarith [norm_add_le (s 0 θ) (s 1 θ), hs1 0 θ hθ, hs1 1 θ hθ]
  have hd1 : ∀ θ ∈ Icc (-3 : ℝ) 3, ‖d θ‖ ≤ 1 := fun θ hθ => by
    rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
    linarith [norm_sub_le (s 0 θ) (s 1 θ), hs1 0 θ hθ, hs1 1 θ hθ]
  obtain ⟨ϑ', hϑ', hϑα', hd0⟩ := hα.half
  obtain ⟨l, hl, hl0, hdl⟩ := exists_log_of_turn hd hE (fun θ hθ => (hd0 θ hθ).1)
    (fun θ hθ => (hϑE θ hθ).1) hdE hϑ' hϑ (fun θ hθ => (hd0 θ hθ).2) (fun θ hθ => (hϑE θ hθ).2)
    (by linarith)
  let A : ℝ → ℝ → ℂ := fun u θ => (1 - u) • m θ + u • M θ
  let B : ℝ → ℝ → ℂ := fun u θ => d θ * Complex.exp (u • l θ)
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).smul (hm.comp contDiff_snd)).add
      (contDiff_fst.smul (hM.comp contDiff_snd))
  have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2 :=
    (hd.comp contDiff_snd).mul (contDiff_fst.smul (hl.comp contDiff_snd)).cexp
  have e0 : strandPair (A 0) (B 0) = s := by
    rw [← strandPair_half s]
    simp [A, B, m, d]
  have e1 : strandPair (A 1) (B 1) = strandPair M E := by
    simp [A, B, hdl]
  have h := hΦ.exists_strands hφ (s := fun u => strandPair (A u) (B u)) (T := T) (fun r => ?_)
    (by rwa [e0]) (fun u hu r θ hθ => ?_) (fun u r θ hθ => ?_) (fun u hu θ hθ => ?_) (by rwa [e0])
  · rwa [e1] at h
  · fin_cases r
    · exact hA.add hB
    · exact hA.sub hB
  · have h1 : ‖A u θ‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu.1, Real.norm_of_nonneg (sub_nonneg.2 hu.2)]
      nlinarith [hm1 θ hθ, hM1 θ hθ, hu.1, hu.2]
    have h2 : ‖B u θ‖ ≤ 1 := by
      have h3 : ‖d θ‖ * Real.exp (l θ).re = ‖E θ‖ := by
        rw [← hdl, norm_mul, Complex.norm_exp]
      have h4 : Real.exp (u * (l θ).re) ≤ max 1 (Real.exp (l θ).re) := by
        rcases le_total 0 (l θ).re with h5 | h5
        · exact le_max_of_le_right (Real.exp_le_exp.2 (by nlinarith [hu.2]))
        · exact le_max_of_le_left (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hu.1 h5))
      rw [norm_mul, Complex.norm_exp, Complex.real_smul, Complex.re_ofReal_mul]
      refine (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans ?_
      rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_one, h3]
      exact max_le (hd1 θ hθ) (hE1 θ hθ)
    have h3 : ‖strandPair (A u) (B u) r θ‖ ≤ ‖A u θ‖ + ‖B u θ‖ := by
      fin_cases r
      · exact norm_add_le _ _
      · exact norm_sub_le _ _
    linarith
  · have h1 : A u θ = A 0 θ := by simp only [A, hmM θ hθ]; module
    have h2 : B u θ = B 0 θ := by simp [B, hl0 θ hθ]
    fin_cases r <;> simp [strandPair, h1, h2]
  · have h1 : B u θ ≠ 0 := mul_ne_zero (hd0 θ hθ).1 (Complex.exp_ne_zero _)
    intro h
    refine h1 (self_eq_neg.1 ?_)
    simpa [strandPair, sub_eq_add_neg] using h

end BareCurves
