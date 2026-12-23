/-
Maps of `E × ℝ` that move the points along the vertical lines.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Vertical maps of `E × ℝ`

The second coordinate of `E × ℝ` is the height.  For a function `σ` on `E × ℝ` the map
`(x, s) ↦ (x, s + σ (x, s))` moves every point along its vertical line.  If `s ↦ s + σ (x, s)` has
positive derivative on a vertical line, the map is increasing on that line.

* `VerticalShear.strictMono_vertical`: the map is increasing on a vertical line on which the
  derivative of `s ↦ s + σ (x, s)` is positive.
* `VerticalShear.injective_comp`: the image of an injective map under a vertical map which is
  increasing on the vertical lines through its points is injective.
* `VerticalShear.injective_fderiv`: the differential of a vertical map is injective at the points
  where the derivative of `s ↦ s + σ (x, s)` does not vanish.
* `VerticalShear.fderiv_shearFun`, `VerticalShear.abs_deriv_mul_lt_one`: the vertical derivative
  of the function `(x, s) ↦ β s * ℓ x` of a linear shear cut off by a function of the height.
* `VerticalShear.exists_cutoff`: a smooth function of the height with bounded derivative that is
  `1` on the middle of a range of heights and vanishes near its ends and outside.
-/

open scoped ContDiff Topology

namespace VerticalShear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a function on `E × ℝ` along a vertical line. -/
theorem hasDerivAt_vertical {σ : E × ℝ → ℝ} {x : E} {s : ℝ}
    (hσ : DifferentiableAt ℝ σ (x, s)) :
    HasDerivAt (fun s' => σ (x, s')) (fderiv ℝ σ (x, s) (0, 1)) s :=
  hσ.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))

/-- A function `s ↦ s + σ (x, s)` whose derivative is positive is strictly increasing. -/
theorem strictMono_vertical {σ : E × ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : E)
    (hpos : ∀ s, 0 < 1 + fderiv ℝ σ (x, s) (0, 1)) : StrictMono fun s => s + σ (x, s) := by
  refine strictMono_of_deriv_pos fun s => ?_
  have h : HasDerivAt (fun s => s + σ (x, s)) (1 + fderiv ℝ σ (x, s) (0, 1)) s :=
    (hasDerivAt_id s).add (hasDerivAt_vertical (hσ (x, s)))
  rw [h.deriv]
  exact hpos s

/-- **A vertical map keeps an injective map injective.**  If `f` is injective with values in
`E × ℝ` and `s ↦ s + σ (x, s)` has positive derivative on every vertical line through a point of
the image of `f`, then `y ↦ ((f y).1, (f y).2 + σ (f y))` is injective. -/
theorem injective_comp {X : Type*} {f : X → E × ℝ} (hf : Function.Injective f)
    {σ : E × ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (hpos : ∀ y s, 0 < 1 + fderiv ℝ σ ((f y).1, s) (0, 1)) :
    Function.Injective fun y => ((f y).1, (f y).2 + σ (f y)) := by
  intro y y' h
  have hx : (f y).1 = (f y').1 := (Prod.mk.inj h).1
  have hs : (f y).2 + σ (f y) = (f y').2 + σ (f y') := (Prod.mk.inj h).2
  have hs' : (fun s => s + σ ((f y).1, s)) (f y).2 = (fun s => s + σ ((f y).1, s)) (f y').2 := by
    simp only [Prod.mk.eta]
    rw [hs, hx, Prod.mk.eta]
  exact hf (Prod.ext hx ((strictMono_vertical hσ _ (hpos y)).injective hs'))

/-- The differential of a vertical map. -/
theorem hasFDerivAt_vertical {σ : E × ℝ → ℝ} {z : E × ℝ} (hσ : DifferentiableAt ℝ σ z) :
    HasFDerivAt (fun z : E × ℝ => (z.1, z.2 + σ z))
      ((ContinuousLinearMap.fst ℝ E ℝ).prod (ContinuousLinearMap.snd ℝ E ℝ + fderiv ℝ σ z)) z :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hσ.hasFDerivAt)

/-- **The differential of a vertical map is injective** at a point where the derivative of
`s ↦ s + σ (x, s)` does not vanish. -/
theorem injective_fderiv {σ : E × ℝ → ℝ} {z : E × ℝ} (hσ : DifferentiableAt ℝ σ z)
    (hne : 1 + fderiv ℝ σ z (0, 1) ≠ 0) :
    Function.Injective (fderiv ℝ (fun z : E × ℝ => (z.1, z.2 + σ z)) z) := by
  rw [(hasFDerivAt_vertical hσ).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
  have hd1 : d.1 = 0 := (Prod.mk.inj hd).1
  have hd2 : d.2 + fderiv ℝ σ z d = 0 := (Prod.mk.inj hd).2
  have hdv : d = d.2 • ((0 : E), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [hd1]
    · simp
  have hd3 : d.2 * (1 + fderiv ℝ σ z (0, 1)) = 0 := by
    have h : fderiv ℝ σ z d = d.2 * fderiv ℝ σ z (0, 1) := by
      conv_lhs => rw [hdv]
      rw [map_smul, smul_eq_mul]
    rw [h] at hd2
    linarith
  exact Prod.ext hd1 ((mul_eq_zero.1 hd3).resolve_right hne)

/-- The vertical derivative of the shear function `(x, s) ↦ β s * ℓ x`. -/
theorem fderiv_shearFun {β : ℝ → ℝ} (hβ : Differentiable ℝ β) (ℓ : E →L[ℝ] ℝ) (x : E) (s : ℝ) :
    fderiv ℝ (fun z : E × ℝ => β z.2 * ℓ z.1) (x, s) (0, 1) = deriv β s * ℓ x := by
  have hσ : Differentiable ℝ fun z : E × ℝ => β z.2 * ℓ z.1 :=
    (hβ.comp differentiable_snd).mul (ℓ.differentiable.comp differentiable_fst)
  have h1 := hasDerivAt_vertical (hσ (x, s))
  have h2 : HasDerivAt (fun s' => β s' * ℓ x) (deriv β s * ℓ x) s :=
    (hβ s).hasDerivAt.mul_const _
  exact h1.unique h2

/-- The vertical derivative of the shear function is small when the functional is. -/
theorem abs_deriv_mul_lt_one {β : ℝ → ℝ} {C R : ℝ} (hC : ∀ s, |deriv β s| ≤ C)
    {ℓ : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ * (C * R) < 1) {x : E} (hx : ‖x‖ ≤ R) (s : ℝ) :
    |deriv β s * ℓ x| < 1 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC s)
  have h1 : |ℓ x| ≤ ‖ℓ‖ * R :=
    (ℓ.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  calc |deriv β s * ℓ x| = |deriv β s| * |ℓ x| := abs_mul _ _
    _ ≤ C * (‖ℓ‖ * R) := mul_le_mul (hC s) h1 (abs_nonneg _) hC0
    _ = ‖ℓ‖ * (C * R) := by ring
    _ < 1 := hℓ

/-- A smooth function of the height that vanishes up to `a + δ` and from `b - δ` on, is `1`
between `a + 2 * δ` and `b - 2 * δ`, and has bounded derivative. -/
theorem exists_cutoff (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ s, s ≤ a + δ → β s = 0) ∧ (∀ s, b - δ ≤ s → β s = 0) ∧
      (∀ s, a + 2 * δ ≤ s → s ≤ b - 2 * δ → β s = 1) ∧ ∃ C, ∀ s, |deriv β s| ≤ C := by
  set β : ℝ → ℝ := fun s =>
    Real.smoothTransition ((s - (a + δ)) / δ) * Real.smoothTransition ((b - δ - s) / δ)
    with hβdef
  have hβ : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have h0 : ∀ s, s ≤ a + δ → β s = 0 := fun s hs => by
    simp only [hβdef]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]
  have h1 : ∀ s, b - δ ≤ s → β s = 0 := fun s hs => by
    simp only [hβdef]
    rw [Real.smoothTransition.zero_of_nonpos (x := (b - δ - s) / δ)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_zero]
  have h2 : ∀ s, a + 2 * δ ≤ s → s ≤ b - 2 * δ → β s = 1 := fun s hs hs' => by
    simp only [hβdef]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)), one_mul]
  refine ⟨β, hβ, h0, h1, h2, ?_⟩
  have hc : Continuous (deriv β) := hβ.continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv β) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := a + δ) (b := b - δ)) ?_
    intro s hs
    by_contra hmem
    apply hs
    rcases not_and_or.1 hmem with h | h
    · have hev : β =ᶠ[𝓝 s] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds (not_le.1 h)) fun x hx => h0 x (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const]
    · have hev : β =ᶠ[𝓝 s] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds (not_le.1 h)) fun x hx => h1 x (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C, fun s => by simpa using hC s⟩

end VerticalShear
