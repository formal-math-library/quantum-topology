import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Monotone interpolation of smooth germs on the line

Two tools of one-variable calculus, used for collars of manifolds with boundary.

* `MonotoneInterpolation.exists_contDiff_deriv_pos_of_le`: two smooth functions with positive
  derivative, the first defined up to `b`, the second from `a < b` on, with the first below the
  second on `[a, b]`, are joined by a smooth function with positive derivative on the whole line.
  The joining function is `(1 - χ) * f₀ + χ * f₁` for a smooth monotone switch `χ`; no bound on
  the derivative of `χ` is needed.
* A smooth `φ : ℝ → ℝ` with positive derivative is injective and open, its range is an open
  interval, and its inverse `Function.invFun φ` is smooth with positive derivative on the range
  (`contDiffAt_invFun`, `hasDerivAt_invFun`, `deriv_invFun_pos`).  If `φ` is onto, it is a
  homeomorphism of the line whose inverse is smooth (`homeomorph`, `contDiff_homeomorph_symm`).
-/

open Set Filter
open scoped ContDiff Topology

namespace MonotoneInterpolation

/-- The switching function from `0` on `(-∞, a]` to `1` on `[b, ∞)`. -/
noncomputable def switch (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

/-- The switch vanishes to the left of `a`. -/
theorem switch_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : switch a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The switch is `1` to the right of `b`. -/
theorem switch_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : switch a b t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith)]; linarith)

/-- The switch takes values in `[0, 1]`: lower bound. -/
theorem switch_nonneg (a b t : ℝ) : 0 ≤ switch a b t := Real.smoothTransition.nonneg _

/-- The switch takes values in `[0, 1]`: upper bound. -/
theorem switch_le_one (a b t : ℝ) : switch a b t ≤ 1 := Real.smoothTransition.le_one _

/-- The switch is smooth. -/
theorem contDiff_switch (a b : ℝ) : ContDiff ℝ ∞ (switch a b) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

/-- The switch is monotone. -/
theorem monotone_switch {a b : ℝ} (hab : a < b) : Monotone (switch a b) := fun _ _ h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- The derivative of the switch is nonnegative. -/
theorem deriv_switch_nonneg {a b : ℝ} (hab : a < b) (t : ℝ) : 0 ≤ deriv (switch a b) t :=
  (monotone_switch hab).deriv_nonneg

/-- **Monotone interpolation of two germs.**  Let `a < b`, let `f₀` be smooth with positive
derivative on an open set containing `(-∞, b]` and `f₁` smooth with positive derivative on an
open set containing `[a, ∞)`, and suppose `f₀ ≤ f₁` on `[a, b]`.  Then there is a smooth function
on the line with everywhere positive derivative which is `f₀` on `(-∞, a]` and `f₁` on
`[b, ∞)`. -/
theorem exists_contDiff_deriv_pos_of_le {a b : ℝ} (hab : a < b) {f₀ f₁ : ℝ → ℝ}
    {U₀ U₁ : Set ℝ} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hbU₀ : Iic b ⊆ U₀) (haU₁ : Ici a ⊆ U₁)
    (hf₀ : ContDiffOn ℝ ∞ f₀ U₀) (hf₁ : ContDiffOn ℝ ∞ f₁ U₁)
    (hd₀ : ∀ t ∈ U₀, 0 < deriv f₀ t) (hd₁ : ∀ t ∈ U₁, 0 < deriv f₁ t)
    (hle : ∀ t ∈ Icc a b, f₀ t ≤ f₁ t) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, t ≤ a → φ t = f₀ t) ∧
      ∀ t, b ≤ t → φ t = f₁ t := by
  set φ : ℝ → ℝ := fun t => (1 - switch a b t) * f₀ t + switch a b t * f₁ t with hφ
  have hleft : ∀ t, t ≤ a → φ t = f₀ t := fun t ht => by
    simp [hφ, switch_of_le hab ht]
  have hright : ∀ t, b ≤ t → φ t = f₁ t := fun t ht => by
    simp [hφ, switch_of_ge hab ht]
  have hev₀ : ∀ t, t < a → φ =ᶠ[𝓝 t] f₀ := fun t ht => by
    filter_upwards [gt_mem_nhds ht] with s hs using hleft s hs.le
  have hev₁ : ∀ t, b < t → φ =ᶠ[𝓝 t] f₁ := fun t ht => by
    filter_upwards [lt_mem_nhds ht] with s hs using hright s hs.le
  have hc₀ : ∀ t, t ≤ b → ContDiffAt ℝ ∞ f₀ t := fun t ht =>
    hf₀.contDiffAt (hU₀.mem_nhds (hbU₀ ht))
  have hc₁ : ∀ t, a ≤ t → ContDiffAt ℝ ∞ f₁ t := fun t ht =>
    hf₁.contDiffAt (hU₁.mem_nhds (haU₁ ht))
  have hχ : ∀ t, ContDiffAt ℝ ∞ (switch a b) t := fun t => (contDiff_switch a b).contDiffAt
  refine ⟨φ, ?_, ?_, hleft, hright⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_trichotomy t a with ht | rfl | ht
    · exact (hc₀ t (by linarith)).congr_of_eventuallyEq (hev₀ t ht)
    · exact ((contDiffAt_const.sub (hχ t)).mul (hc₀ t hab.le)).add ((hχ t).mul (hc₁ t le_rfl))
    · rcases le_or_gt t b with htb | htb
      · exact ((contDiffAt_const.sub (hχ t)).mul (hc₀ t htb)).add ((hχ t).mul (hc₁ t ht.le))
      · exact (hc₁ t (by linarith)).congr_of_eventuallyEq (hev₁ t htb)
  · intro t
    rcases lt_or_ge t a with ht | ht
    · rw [(hev₀ t ht).deriv_eq]
      exact hd₀ t (hbU₀ (by simp only [mem_Iic]; linarith))
    rcases le_or_gt t b with htb | htb
    · have h0 : HasDerivAt f₀ (deriv f₀ t) t :=
        ((hc₀ t htb).differentiableAt (by simp)).hasDerivAt
      have h1 : HasDerivAt f₁ (deriv f₁ t) t :=
        ((hc₁ t ht).differentiableAt (by simp)).hasDerivAt
      have hs : HasDerivAt (switch a b) (deriv (switch a b) t) t :=
        ((hχ t).differentiableAt (by simp)).hasDerivAt
      have h := (((hasDerivAt_const t (1:ℝ)).sub hs).mul h0).add (hs.mul h1)
      have hφ' : HasDerivAt φ ((0 - deriv (switch a b) t) * f₀ t +
          (1 - switch a b t) * deriv f₀ t +
          (deriv (switch a b) t * f₁ t + switch a b t * deriv f₁ t)) t := h
      rw [hφ'.deriv]
      have p0 := hd₀ t (hbU₀ htb)
      have p1 := hd₁ t (haU₁ ht)
      have q0 := switch_nonneg a b t
      have q1 := switch_le_one a b t
      have q2 := deriv_switch_nonneg hab t
      have q3 := mul_nonneg q2 (sub_nonneg.2 (hle t ⟨ht, htb⟩))
      rcases le_or_gt (switch a b t) (1 / 2) with hhalf | hhalf
      · have r1 : 0 < (1 - switch a b t) * deriv f₀ t := mul_pos (by linarith) p0
        have r2 : 0 ≤ switch a b t * deriv f₁ t := mul_nonneg q0 p1.le
        nlinarith
      · have r1 : 0 ≤ (1 - switch a b t) * deriv f₀ t := mul_nonneg (by linarith) p0.le
        have r2 : 0 < switch a b t * deriv f₁ t := mul_pos (by linarith) p1
        nlinarith
    · rw [(hev₁ t htb).deriv_eq]
      exact hd₁ t (haU₁ (by simp only [mem_Ici]; linarith))

/-! ### Smooth functions with positive derivative and their inverses -/

section Inverse

variable {φ : ℝ → ℝ}

/-- A smooth function has its `deriv` as derivative at every point. -/
theorem hasDerivAt_of_contDiff (hφ : ContDiff ℝ ∞ φ) (t : ℝ) : HasDerivAt φ (deriv φ t) t :=
  (hφ.differentiable (by simp)).differentiableAt.hasDerivAt

/-- A smooth function has its `deriv` as strict derivative at every point. -/
theorem hasStrictDerivAt_of_contDiff (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    HasStrictDerivAt φ (deriv φ t) t :=
  (hφ.contDiffAt.hasStrictDerivAt (by simp))

/-- A function with positive derivative is injective. -/
theorem injective_of_deriv_pos (hd : ∀ t, 0 < deriv φ t) : Function.Injective φ :=
  (strictMono_of_deriv_pos hd).injective

/-- A smooth function with positive derivative is an open map. -/
theorem isOpenMap_of_deriv_pos (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) : IsOpenMap φ :=
  isOpenMap_of_hasStrictDerivAt (hasStrictDerivAt_of_contDiff hφ) fun t => (hd t).ne'

/-- The range of a smooth function with positive derivative is open. -/
theorem isOpen_range_of_deriv_pos (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) :
    IsOpen (range φ) :=
  (isOpenMap_of_deriv_pos hφ hd).isOpen_range

/-- The range of a smooth function on the line is an interval. -/
theorem ordConnected_range (hφ : ContDiff ℝ ∞ φ) : (range φ).OrdConnected :=
  (isPreconnected_range hφ.continuous).ordConnected

/-- `Function.invFun φ` is a left inverse of a function with positive derivative. -/
theorem invFun_apply (hd : ∀ t, 0 < deriv φ t) (t : ℝ) : Function.invFun φ (φ t) = t :=
  Function.leftInverse_invFun (injective_of_deriv_pos hd) t

/-- `Function.invFun φ` is a right inverse of `φ` on its range. -/
theorem apply_invFun {s : ℝ} (hs : s ∈ range φ) : φ (Function.invFun φ s) = s :=
  Function.invFun_eq hs

/-- The inverse of a smooth function with positive derivative is smooth at every point of the
range. -/
theorem contDiffAt_invFun (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) {s : ℝ}
    (hs : s ∈ range φ) : ContDiffAt ℝ ∞ (Function.invFun φ) s := by
  set t := Function.invFun φ s with ht
  have hst : φ t = s := apply_invFun hs
  have hd' : deriv φ t ≠ 0 := (hd t).ne'
  have hf : ContDiffAt ℝ ∞ φ t := hφ.contDiffAt
  have hf' : HasFDerivAt φ
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv φ t) hd') : ℝ ≃L[ℝ] ℝ) :
        ℝ →L[ℝ] ℝ) t :=
    (hasDerivAt_of_contDiff hφ t).hasFDerivAt_equiv hd'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : ContDiffAt ℝ ∞ (ContDiffAt.localInverse hf hf' hn) (φ t) :=
    ContDiffAt.to_localInverse hf hf' hn
  have h2 : ∀ᶠ y in 𝓝 (φ t), φ (ContDiffAt.localInverse hf hf' hn y) = y :=
    (ContDiffAt.hasStrictFDerivAt' hf hf' hn).eventually_right_inverse
  rw [hst] at h1 h2
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h2] with y hy
  conv_lhs => rw [← hy]
  exact invFun_apply hd _

/-- The inverse of a smooth function with positive derivative is smooth on the range. -/
theorem contDiffOn_invFun (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) :
    ContDiffOn ℝ ∞ (Function.invFun φ) (range φ) := fun _ hs =>
  (contDiffAt_invFun hφ hd hs).contDiffWithinAt

/-- The derivative of the inverse at `φ t` is the inverse of the derivative of `φ` at `t`. -/
theorem hasDerivAt_invFun (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) (t : ℝ) :
    HasDerivAt (Function.invFun φ) (deriv φ t)⁻¹ (φ t) :=
  ((hasStrictDerivAt_of_contDiff hφ t).to_local_left_inverse (hd t).ne'
    (Filter.Eventually.of_forall (invFun_apply hd))).hasDerivAt

/-- The inverse of a smooth function with positive derivative has positive derivative on the
range. -/
theorem deriv_invFun_pos (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) {s : ℝ}
    (hs : s ∈ range φ) : 0 < deriv (Function.invFun φ) s := by
  obtain ⟨t, rfl⟩ := hs
  rw [(hasDerivAt_invFun hφ hd t).deriv]
  exact inv_pos.2 (hd t)

/-- A smooth surjective function with positive derivative, as a homeomorphism of the line. -/
noncomputable def homeomorph (φ : ℝ → ℝ) (hd : ∀ t, 0 < deriv φ t) (hsurj : Function.Surjective φ) :
    ℝ ≃ₜ ℝ :=
  ((strictMono_of_deriv_pos hd).orderIsoOfSurjective φ hsurj).toHomeomorph

/-- The homeomorphism `homeomorph φ` is `φ` as a function. -/
theorem homeomorph_apply (hd : ∀ t, 0 < deriv φ t) (hsurj : Function.Surjective φ) (t : ℝ) :
    homeomorph φ hd hsurj t = φ t := rfl

/-- The inverse of `homeomorph φ` is `Function.invFun φ`. -/
theorem homeomorph_symm_eq_invFun (hd : ∀ t, 0 < deriv φ t) (hsurj : Function.Surjective φ) :
    ((homeomorph φ hd hsurj).symm : ℝ → ℝ) = Function.invFun φ := by
  funext s
  rw [Homeomorph.symm_apply_eq, homeomorph_apply, apply_invFun (hsurj s)]

/-- The inverse of `homeomorph φ` is smooth when `φ` is. -/
theorem contDiff_homeomorph_symm (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hsurj : Function.Surjective φ) : ContDiff ℝ ∞ (homeomorph φ hd hsurj).symm := by
  rw [homeomorph_symm_eq_invFun, contDiff_iff_contDiffAt]
  exact fun s => contDiffAt_invFun hφ hd (hsurj s)

end Inverse

end MonotoneInterpolation
