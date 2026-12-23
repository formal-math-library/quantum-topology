/-
The quotient of a solid torus by the flip, as an explicit map.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Lifted
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# The folding map of a tube

`BranchedCover.tubeFold` is open and onto, and two points have the same image exactly when they
differ by periods and the flip: it is the quotient map of `ℝ × ℂ` by these.  It is the identity in
the real coordinate of the disc and `cos` in the remaining complex coordinate.

## Main results

* `BranchedCover.tubeFold_eq_iff`, `BranchedCover.tubeFold_surjective`,
  `BranchedCover.isOpenMap_tubeFold`.
* `BranchedCover.tubeFold_snd_eq_one_iff`, `BranchedCover.tubeFold_snd_eq_neg_one_iff`: the fixed
  lines of the flip are the preimages of the lines `(a, ± 1)`.
-/

open Set Function Topology
open scoped ComplexConjugate

noncomputable section

namespace BranchedCover

/-- Two points of `ℝ × ℂ` are in one orbit of the period and the flip. -/
def SameFold (p q : ℝ × ℂ) : Prop :=
  (q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) ∨ (q.2 = conj p.2 ∧ ∃ k : ℤ, q.1 = -p.1 + k)

/-- The angle and the imaginary coordinate as one complex number. -/
def foldVar (p : ℝ × ℂ) : ℂ :=
  (2 * Real.pi * p.1 : ℝ) + (p.2.im : ℂ) * Complex.I

/-- The real part of the folding variable is the angle. -/
@[simp] theorem foldVar_re (p : ℝ × ℂ) : (foldVar p).re = 2 * Real.pi * p.1 := by simp [foldVar]

/-- The imaginary part of the folding variable is the imaginary coordinate. -/
@[simp] theorem foldVar_im (p : ℝ × ℂ) : (foldVar p).im = p.2.im := by simp [foldVar]

/-- The folding map in the folding variable. -/
theorem tubeFold_eq (p : ℝ × ℂ) : tubeFold p = (p.2.re, Complex.cos (foldVar p)) := rfl

/-- The fibres of the folding map are the orbits. -/
theorem tubeFold_eq_iff {p q : ℝ × ℂ} : tubeFold p = tubeFold q ↔ SameFold p q := by
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [tubeFold_eq, tubeFold_eq, Prod.mk.injEq, Complex.cos_eq_cos_iff]
  constructor
  · rintro ⟨hre, k, hk | hk⟩
    · have e1 := congrArg Complex.re hk
      have e2 := congrArg Complex.im hk
      simp at e1 e2
      exact .inl ⟨Complex.ext hre.symm (by linarith), k,
        mul_left_cancel₀ h2.ne' (by linear_combination e1)⟩
    · have e1 := congrArg Complex.re hk
      have e2 := congrArg Complex.im hk
      simp at e1 e2
      exact .inr ⟨Complex.ext (by simpa using hre.symm) (by simp; linarith), k,
        mul_left_cancel₀ h2.ne' (by linear_combination e1)⟩
  · rintro (⟨hz, k, hk⟩ | ⟨hz, k, hk⟩)
    · refine ⟨by rw [hz], k, .inl (Complex.ext ?_ ?_)⟩
      · simp [hk]; ring
      · simp [hz]
    · refine ⟨by rw [hz]; simp, k, .inr (Complex.ext ?_ ?_)⟩
      · simp [hk]; ring
      · simp [hz]

/-- The folding map is continuous. -/
theorem continuous_tubeFold : Continuous tubeFold := by
  unfold tubeFold
  fun_prop

/-- The folding map is onto. -/
theorem tubeFold_surjective : Surjective tubeFold := fun ⟨a, w⟩ => by
  obtain ⟨s, hs⟩ := Complex.cos_surjective w
  have hq : foldVar (s.re / (2 * Real.pi), ⟨a, s.im⟩) = s :=
    Complex.ext (by rw [foldVar_re]; exact mul_div_cancel₀ _ Real.two_pi_pos.ne') (by simp)
  exact ⟨_, Prod.ext rfl ((congrArg Complex.cos hq).trans hs)⟩

/-- The cosine is open. -/
theorem isOpenMap_cos : IsOpenMap Complex.cos := by
  have hd : Differentiable ℂ Complex.cos := Complex.differentiable_cos
  rcases (hd.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpen
    isPreconnected_univ with ⟨w, hw⟩ | h
  · exact absurd ((hw 0 trivial).trans (hw Real.pi trivial).symm) (by simp; norm_num)
  · exact fun U hU => h U (subset_univ U) hU

/-- The folding variable and the real coordinate are coordinates on `ℝ × ℂ`. -/
def foldHomeomorph : ℝ × ℂ ≃ₜ ℝ × ℂ where
  toFun p := (p.2.re, foldVar p)
  invFun q := (q.2.re / (2 * Real.pi), ⟨q.1, q.2.im⟩)
  left_inv p := Prod.ext (by simp) (Complex.ext rfl (by simp))
  right_inv q := Prod.ext rfl (Complex.ext (by rw [foldVar_re]; field_simp) (by simp))
  continuous_toFun := by unfold foldVar; fun_prop
  continuous_invFun := ((Complex.continuous_re.comp continuous_snd).div_const _).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (Complex.continuous_im.comp continuous_snd)))

/-- The folding map is open. -/
theorem isOpenMap_tubeFold : IsOpenMap tubeFold :=
  (IsOpenMap.id.prodMap isOpenMap_cos).comp foldHomeomorph.isOpenMap

/-- The folding map is a quotient map. -/
theorem isQuotientMap_tubeFold : IsQuotientMap tubeFold :=
  isOpenMap_tubeFold.isQuotientMap continuous_tubeFold tubeFold_surjective

/-- The line `(a, 1)` has as preimage the fixed lines `t ∈ ℤ`, `im z = 0`. -/
theorem tubeFold_snd_eq_one_iff (p : ℝ × ℂ) :
    (tubeFold p).2 = 1 ↔ p.2.im = 0 ∧ ∃ k : ℤ, p.1 = k := by
  rw [tubeFold_eq, Complex.cos_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have e1 := congrArg Complex.re hk
    have e2 := congrArg Complex.im hk
    simp at e1 e2
    exact ⟨e2.symm, k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -e1)⟩
  · rintro ⟨hb, k, hk⟩
    exact ⟨k, Complex.ext (by simp [hk]; ring) (by simp [hb])⟩

/-- The line `(a, -1)` has as preimage the fixed lines `t ∈ ℤ + 1/2`, `im z = 0`. -/
theorem tubeFold_snd_eq_neg_one_iff (p : ℝ × ℂ) :
    (tubeFold p).2 = -1 ↔ p.2.im = 0 ∧ ∃ k : ℤ, p.1 = k + 1 / 2 := by
  rw [tubeFold_eq, Complex.cos_eq_neg_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have e1 := congrArg Complex.re hk
    have e2 := congrArg Complex.im hk
    simp at e1 e2
    exact ⟨e2.symm, k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -e1)⟩
  · rintro ⟨hb, k, hk⟩
    exact ⟨k, Complex.ext (by simp [hk]; ring) (by simp [hb])⟩

end BranchedCover
