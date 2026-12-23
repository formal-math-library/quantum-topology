/-
Local geometry of differentiable curves in the complex plane.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Local geometry of plane curves

The plane is the field of complex numbers.  This file collects three elementary facts on
differentiable curves `γ : ℝ → ℂ` used to describe a curve near one of its points.

* `ComplexCurve.cross u w` is the determinant of the pair of plane vectors `u`, `w`; it is positive
  when `w` points to the left of `u`.
* `ComplexCurve.exists_offset_ne`: pushing a short piece of a curve off itself in a direction
  transversal to its tangent never lands on the same piece.
* `ComplexCurve.exists_norm_sub_le`: near a parameter the curve stays in a thin cone about its
  tangent line.
* `ComplexCurve.exists_near_param_of_dist_lt`: for finitely many periodic curves, the points of the
  curves close to a point `x` have parameters close to the parameters of `x`.
-/

open Set

open scoped Topology

namespace ComplexCurve

/-- The determinant of two complex numbers seen as vectors of the plane: the signed area of the
parallelogram on `u`, `w`, positive when `w` points to the left of `u`. -/
def cross (u w : ℂ) : ℝ := u.re * w.im - u.im * w.re

theorem cross_self (u : ℂ) : cross u u = 0 := by
  unfold cross; exact sub_eq_zero.2 (mul_comm _ _)

theorem cross_swap (u w : ℂ) : cross w u = -cross u w := by
  unfold cross; ring

theorem cross_add_left (u v w : ℂ) : cross (u + v) w = cross u w + cross v w := by
  simp only [cross, Complex.add_re, Complex.add_im]; ring

theorem cross_add_right (u v w : ℂ) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, Complex.add_re, Complex.add_im]; ring

theorem cross_sub_left (u v w : ℂ) : cross (u - v) w = cross u w - cross v w := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

theorem cross_sub_right (u v w : ℂ) : cross u (v - w) = cross u v - cross u w := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

theorem cross_neg_left (u w : ℂ) : cross (-u) w = -cross u w := by
  simp only [cross, Complex.neg_re, Complex.neg_im]; ring

theorem cross_neg_right (u w : ℂ) : cross u (-w) = -cross u w := by
  simp only [cross, Complex.neg_re, Complex.neg_im]; ring

theorem cross_real_mul_left (a : ℝ) (u w : ℂ) : cross (a * u) w = a * cross u w := by
  simp only [cross, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem cross_real_mul_right (a : ℝ) (u w : ℂ) : cross u (a * w) = a * cross u w := by
  simp only [cross, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem cross_zero_left (w : ℂ) : cross 0 w = 0 := by
  simp [cross]

theorem cross_zero_right (u : ℂ) : cross u 0 = 0 := by
  simp [cross]

/-- The determinant is the imaginary part of `conj u * w`. -/
theorem cross_eq_im (u w : ℂ) : cross u w = (starRingEnd ℂ u * w).im := by
  simp only [cross, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- The determinant of `u` and `u * a` is `‖u‖ ^ 2` times the imaginary part of `a`. -/
theorem cross_mul_self_left (u a : ℂ) : cross u (u * a) = Complex.normSq u * a.im := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring

theorem abs_cross_le (u w : ℂ) : |cross u w| ≤ ‖u‖ * ‖w‖ := by
  rw [cross_eq_im]
  calc |(starRingEnd ℂ u * w).im| ≤ ‖starRingEnd ℂ u * w‖ := Complex.abs_im_le_norm _
    _ = ‖u‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]

theorem continuous_cross : Continuous fun p : ℂ × ℂ => cross p.1 p.2 := by
  unfold cross
  fun_prop

/-- Cramer's rule in the plane. -/
theorem cross_smul_eq (u₀ u₁ v : ℂ) :
    (cross u₀ u₁ : ℂ) * v = (cross v u₁ : ℂ) * u₀ + (cross u₀ v : ℂ) * u₁ := by
  apply Complex.ext <;> simp [cross] <;> ring

/-- The determinant of a fixed vector with a differentiable curve is differentiable. -/
theorem hasDerivAt_cross {γ : ℝ → ℂ} {v : ℂ} {t : ℝ} (w : ℂ) (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => cross w (γ s)) (cross w v) t := by
  have hre : HasDerivAt (fun s => (γ s).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have him : HasDerivAt (fun s => (γ s).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  exact (him.const_mul w.re).sub (hre.const_mul w.im)

/-- **Offsets of a curve in a transversal direction miss the curve.** If the direction `w₁` is
transversal to the tangent of the curve `γ` at the parameter `t₁`, then for parameters `t`, `t'`
near `t₁` and directions `w` near `w₁` the point `γ t + ε w`, `ε ≠ 0`, is never the point
`γ t'`. -/
theorem exists_offset_ne {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {t₁ : ℝ} {w₁ : ℂ} (h : cross (γ' t₁) w₁ ≠ 0) :
    ∃ η > 0, ∀ t t' : ℝ, |t - t₁| < η → |t' - t₁| < η → ∀ w : ℂ, ‖w - w₁‖ < η →
      (∀ s : ℝ, |s - t₁| < η → cross (γ' s) w ≠ 0) ∧ ∀ ε : ℝ, ε ≠ 0 → γ t + ε * w ≠ γ t' := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  -- the determinant stays nonzero near `(t₁, w₁)`
  have hopen : IsOpen {p : ℝ × ℂ | cross (γ' p.1) p.2 ≠ 0} :=
    isOpen_ne_fun (continuous_cross.comp ((hγ'.comp continuous_fst).prodMk continuous_snd))
      continuous_const
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen (t₁, w₁) h
  have hne : ∀ s : ℝ, |s - t₁| < η → ∀ w : ℂ, ‖w - w₁‖ < η → cross (γ' s) w ≠ 0 := by
    intro s hs w hw
    have : (s, w) ∈ Metric.ball (t₁, w₁) η := by
      rw [← ball_prod_same]
      exact ⟨by rwa [Metric.mem_ball, Real.dist_eq], by rwa [Metric.mem_ball, dist_eq_norm]⟩
    exact hball this
  refine ⟨η, hη, fun t t' ht ht' w hw => ⟨fun s hs => hne s hs w hw, fun ε hε heq => ?_⟩⟩
  -- the function `s ↦ cross w (γ s)` takes the same value at `t` and `t'`
  have hval : cross w (γ t) = cross w (γ t') := by
    rw [← heq, cross_add_right, cross_real_mul_right, cross_self, mul_zero, add_zero]
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hne t ht 0 hw (cross_zero_right _)
  -- by Rolle's theorem the parameters agree
  have key : ∀ a b : ℝ, |a - t₁| < η → |b - t₁| < η → a < b → cross w (γ a) = cross w (γ b) →
      False := by
    intro a b ha hb hab hv
    obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero hab
      ((continuous_cross.comp (continuous_const.prodMk hγc)).continuousOn) hv
      (fun x _ => hasDerivAt_cross w (hγ x))
    have hs' : |s - t₁| < η := by
      rw [abs_lt] at ha hb ⊢
      exact ⟨by linarith [hs.1], (sub_le_sub hs.2.le le_rfl).trans_lt hb.2⟩
    have := hne s hs' w hw
    rw [cross_swap] at hs0
    exact this (neg_eq_zero.1 hs0)
  rcases lt_trichotomy t t' with hlt | heq' | hgt
  · exact key t t' ht ht' hlt hval
  · rw [heq'] at heq
    have : (ε : ℂ) * w = 0 := by
      have := congrArg (fun z => z - γ t') heq
      simpa using this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hε (by exact_mod_cast h1)
    · exact hw0 h1
  · exact key t' t ht' ht hgt hval.symm

/-- **A curve stays in a thin cone about its tangent line.** If `γ` has derivative `v` at `t₀`,
then for every `ω > 0` and all small `τ` the point `γ (t₀ + τ)` is within `ω |τ|` of the point
`γ t₀ + τ v` of the tangent line. -/
theorem exists_norm_sub_le {γ : ℝ → ℂ} {v : ℂ} {t₀ : ℝ} (hγ : HasDerivAt γ v t₀) {ω : ℝ}
    (hω : 0 < ω) :
    ∃ η > 0, ∀ τ : ℝ, |τ| < η → ‖γ (t₀ + τ) - γ t₀ - τ * v‖ ≤ ω * |τ| := by
  have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 hγ).def hω
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨η, hη, fun τ hτ => ?_⟩
  have := hball (y := τ) (by rwa [Real.dist_eq, sub_zero])
  simpa [Complex.real_smul] using this

/-- **Points of periodic curves near a given point have parameters near its parameters.** For
finitely many continuous curves of period `T` in a metric space, a point `x` and `η > 0`, there
is a radius `r > 0` such that every parameter at which a curve comes within `r` of `x` is within
`η` of a parameter at which the same curve passes through `x`. -/
theorem exists_near_param_of_dist_lt {ι E : Type*} [Finite ι] [MetricSpace E]
    {f : ι → ℝ → E} {T : ℝ} (hT : 0 < T) (hf : ∀ i, Continuous (f i))
    (hper : ∀ i, Function.Periodic (f i) T) (x : E) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ i s, dist (f i s) x < r → ∃ s', f i s' = x ∧ |s - s'| < η := by
  -- one curve, parameters in a period
  have one : ∀ i, ∃ r > 0, ∀ s ∈ Icc 0 T, dist (f i s) x < r → ∃ s', f i s' = x ∧ |s - s'| < η := by
    intro i
    let K : Set ℝ := Icc 0 T ∩ ⋂ s' ∈ {s' | f i s' = x}, {s | η ≤ |s - s'|}
    have hK : IsCompact K := by
      refine isCompact_Icc.inter_right (isClosed_biInter fun s' _ => ?_)
      exact isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hmem : ∀ s ∈ Icc 0 T, (¬ ∃ s', f i s' = x ∧ |s - s'| < η) → s ∈ K := by
      intro s hs hcon
      refine ⟨hs, mem_iInter₂.2 fun s' hs' => ?_⟩
      by_contra hlt
      exact hcon ⟨s', hs', not_le.1 hlt⟩
    rcases K.eq_empty_or_nonempty with hKe | hKn
    · refine ⟨1, one_pos, fun s hs _ => ?_⟩
      by_contra hcon
      have := hmem s hs hcon
      rw [hKe] at this
      exact this
    · obtain ⟨s₀, hs₀, hmin⟩ := hK.exists_isMinOn hKn
        ((continuous_dist.comp ((hf i).prodMk continuous_const)).continuousOn)
      have hpos : 0 < dist (f i s₀) x := by
        rw [dist_pos]
        intro h0
        have := mem_iInter₂.1 hs₀.2 s₀ h0
        simp only [mem_ofPred_eq, sub_self, abs_zero] at this
        exact hη.not_ge this
      refine ⟨dist (f i s₀) x, hpos, fun s hs hlt => ?_⟩
      by_contra hcon
      have h1 : dist (f i s₀) x ≤ dist (f i s) x := hmin (hmem s hs hcon)
      exact hlt.not_ge h1
  choose r hr hr' using one
  -- the smallest of the radii
  have hmin : ∃ r₀ > 0, ∀ i, r₀ ≤ r i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min r
      exact ⟨r i₀, hr i₀, hi₀⟩
  obtain ⟨r₀, hr₀, hle⟩ := hmin
  refine ⟨r₀, hr₀, fun i s hs => ?_⟩
  -- bring the parameter into a period
  obtain ⟨n, ⟨hn0, hnT⟩, -⟩ := existsUnique_zsmul_near_of_pos' hT s
  have hval : f i (s - n • T) = f i s := (hper i).sub_zsmul_eq n
  obtain ⟨s', hs', hlt⟩ := hr' i (s - n • T) ⟨hn0, hnT.le⟩
    (by rw [hval]; exact lt_of_lt_of_le hs (hle i))
  refine ⟨s' + n • T, ?_, ?_⟩
  · rw [(hper i).zsmul n s', hs']
  · have : s - (s' + n • T) = s - n • T - s' := by ring
    rw [this]
    exact hlt

end ComplexCurve
