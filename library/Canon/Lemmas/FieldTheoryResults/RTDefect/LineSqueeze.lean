/-
Squeezes of the line around a segment, and lifts through increasing functions.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Tangle.MorsePieces.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Squeezes of the line

The line squeezes increasingly into any small neighbourhood of the unit interval, carrying a given
segment affinely onto the interval.  An increasing function between two values of another lifts
through it.

## Main results

* `FieldTheoryResults.RTDefect.exists_squeeze`: the squeeze.
* `FieldTheoryResults.RTDefect.exists_pullback`: the lift.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- **The line squeezed** into a neighbourhood of `[0, 1]`, affinely on `[l, r]`. -/
theorem exists_squeeze {l r ε : ℝ} (hlr : l < r) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ y, 0 < deriv f y) ∧ (∀ y, f y ∈ Ioo (-ε) (1 + ε)) ∧
      ∀ y ∈ Icc l r, f y = (y - l) / (r - l) := by
  have hd : 0 < r - l := sub_pos.2 hlr
  have hw : 0 < 1 + 2 * ε := by linarith
  set A : ℝ → ℝ := fun y => ((y - l) / (r - l) + ε) / (1 + 2 * ε) with hA
  set g : ℝ → ℝ := fun y => Real.log (A y) - Real.log (1 - A y) with hg
  set p := l - ε * (r - l)
  set q := r + ε * (r - l)
  have hAd : ∀ y, HasDerivAt A (((r - l)⁻¹) / (1 + 2 * ε)) y := fun y =>
    (((((hasDerivAt_id y).sub_const l).div_const (r - l)).add_const ε).div_const
      (1 + 2 * ε)).congr_deriv (by rw [one_div])
  have hAm : ∀ y ∈ Ioo p q, 0 < A y ∧ A y < 1 := fun y hy => by
    have h1 : -ε < (y - l) / (r - l) := by rw [lt_div_iff₀ hd]; linarith [hy.1]
    have h2 : (y - l) / (r - l) < 1 + ε := by rw [div_lt_iff₀ hd]; linarith [hy.2]
    exact ⟨div_pos (by linarith) hw, (div_lt_one hw).2 (by linarith)⟩
  have hAc : ContDiff ℝ ∞ A :=
    (((contDiff_id.sub contDiff_const).div_const _).add contDiff_const).div_const _
  have hgs : ContDiffOn ℝ ∞ g (Ioo p q) :=
    (hAc.contDiffOn.log fun y hy => (hAm y hy).1.ne').sub
      ((contDiff_const.sub hAc).contDiffOn.log fun y hy => (sub_pos.2 (hAm y hy).2).ne')
  have hgd : ∀ y ∈ Ioo p q, 0 < deriv g y := fun y hy => by
    have h : HasDerivAt g ((r - l)⁻¹ / (1 + 2 * ε) / A y -
        -((r - l)⁻¹ / (1 + 2 * ε)) / (1 - A y)) y :=
      ((hAd y).log (hAm y hy).1.ne').sub
        (((hAd y).const_sub 1).log (sub_pos.2 (hAm y hy).2).ne')
    rw [h.deriv, neg_div, sub_neg_eq_add]
    have hk : 0 < (r - l)⁻¹ / (1 + 2 * ε) := div_pos (inv_pos.2 hd) hw
    exact add_pos (div_pos hk (hAm y hy).1) (div_pos hk (sub_pos.2 (hAm y hy).2))
  obtain ⟨ψ, hψ, hψd, hψg⟩ := Real.exists_increasing_extend hgs hgd
    (show p < l by simp only [p]; nlinarith) hlr.le (show r < q by simp only [q]; nlinarith)
  refine ⟨fun y => -ε + (1 + 2 * ε) * Real.sigmoid (ψ y),
    contDiff_const.add (contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp hψ)),
    fun y => ?_, fun y => ?_, fun y hy => ?_⟩
  · have h := ((((differentiable_sigmoid) (ψ y)).hasDerivAt.comp y
      (hψ.differentiable (by simp) y).hasDerivAt).const_mul (1 + 2 * ε)).const_add (-ε)
    refine lt_of_lt_of_eq ?_ h.deriv.symm
    refine mul_pos hw (mul_pos ?_ (hψd y))
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))
  · have h1 := Real.sigmoid_pos (ψ y)
    have h2 := Real.sigmoid_lt_one (ψ y)
    constructor <;> nlinarith
  · obtain ⟨h1, h2⟩ := hAm y
      ⟨by simp only [p]; nlinarith [hy.1], by simp only [q]; nlinarith [hy.2]⟩
    have e : Real.sigmoid (g y) = A y := by
      show Real.sigmoid (Real.log (A y) - Real.log (1 - A y)) = A y
      rw [Real.sigmoid_def, ← Real.log_div h1.ne' (sub_pos.2 h2).ne', Real.exp_neg,
        Real.exp_log (div_pos h1 (sub_pos.2 h2))]
      have := h1.ne'
      field_simp
      ring
    show -ε + (1 + 2 * ε) * Real.sigmoid (ψ y) = _
    rw [hψg y hy, e, hA]
    simp only
    rw [mul_div_cancel₀ _ hw.ne']
    ring

/-- **A lift through an increasing function**: between the times at which `h` has two values of
`ζ`, it is `ζ` after an increasing function. -/
theorem exists_pullback {ζ h : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζd : ∀ y, 0 < deriv ζ y)
    (hh : ContDiff ℝ ∞ h) (hhd : ∀ s, 0 < deriv h s) {a b u v : ℝ} (hu : h u = ζ a)
    (hv : h v = ζ b) (hab : a < b) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ s, 0 < deriv H s) ∧ ∀ s ∈ Icc u v, ζ (H s) = h s := by
  have hζm : StrictMono ζ := strictMono_of_deriv_pos hζd
  have hhm : StrictMono h := strictMono_of_deriv_pos hhd
  have huv : u < v := hhm.lt_iff_lt.1 (by rw [hu, hv]; exact hζm hab)
  set g := Function.invFunOn ζ (Ioo (a - 1) (b + 1))
  have hgs : ContDiffOn ℝ ∞ g (Ioo (ζ (a - 1)) (ζ (b + 1))) := by
    have h1 := MorsePieces.contDiffOn_invFunOn hζ (show a - 1 < b + 1 by linarith)
      fun y _ => (hζd y).ne'
    rwa [min_eq_left (hζm.monotone (by linarith)), max_eq_right (hζm.monotone (by linarith))] at h1
  have hgi : ∀ t ∈ Ioo (ζ (a - 1)) (ζ (b + 1)), ζ (g t) = t := fun t ht => by
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo (show a - 1 ≤ b + 1 by linarith)
      hζ.continuous.continuousOn ht
    exact Function.invFunOn_eq ⟨y, hy, rfl⟩
  set W := h ⁻¹' Ioo (ζ (a - 1)) (ζ (b + 1))
  have hW : IsOpen W := isOpen_Ioo.preimage hh.continuous
  have hsub : Icc u v ⊆ W := fun s hs =>
    ⟨((hζm (by linarith : a - 1 < a)).trans_eq hu.symm).trans_le (hhm.monotone hs.1),
      (hhm.monotone hs.2).trans_lt (hv.trans_lt (hζm (by linarith)))⟩
  obtain ⟨η, hη, hηW⟩ := isCompact_Icc.exists_thickening_subset_open hW hsub
  have hin : Ioo (u - η) (v + η) ⊆ W := fun s hs => hηW (Metric.mem_thickening_iff.2
    ⟨max u (min v s), ⟨le_max_left _ _, max_le huv.le (min_le_left _ _)⟩, by
      rw [Real.dist_eq, abs_lt]
      constructor <;> cases max_cases u (min v s) <;> cases min_cases v s <;>
        linarith [hs.1, hs.2]⟩)
  have hf : ContDiffOn ℝ ∞ (g ∘ h) (Ioo (u - η) (v + η)) :=
    hgs.comp hh.contDiffOn fun s hs => hin hs
  have hfd : ∀ s ∈ Ioo (u - η) (v + η), 0 < deriv (g ∘ h) s := fun s hs => by
    have hd1 : HasDerivAt (g ∘ h) (deriv (g ∘ h) s) s :=
      ((hf.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (ζ ∘ (g ∘ h)) (deriv ζ ((g ∘ h) s) * deriv (g ∘ h) s) s :=
      (hζ.differentiable (by simp) _).hasDerivAt.comp s hd1
    have he : ζ ∘ (g ∘ h) =ᶠ[𝓝 s] h :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr => hgi _ (hin hr)
    have h3 := (hd2.congr_of_eventuallyEq he.symm).deriv
    exact pos_of_mul_pos_right (h3 ▸ hhd s) (hζd _).le
  obtain ⟨H, hH, hHd, hHe⟩ := Real.exists_increasing_extend hf hfd
    (show u - η < u by linarith) huv.le (show v < v + η by linarith)
  exact ⟨H, hH, hHd, fun s hs => by rw [hHe s hs]; exact hgi _ (hsub hs)⟩

end FieldTheoryResults.RTDefect

end
