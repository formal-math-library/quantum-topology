import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Valid labelled functions of one variable

A function of one variable with a label is valid when each zero is simple or double, a downward
zero has a label of a definite sign, and at a double zero this sign is that of the second
derivative.  In terms of the value, the first two derivatives and the label this is an open
condition.  It is kept by multiplying the function by a positive one.

## Main definitions

* `CobordismLow.DimensionTwo.IsGoodJet`: the condition on the value, derivatives and label.
* `CobordismLow.DimensionTwo.IsValidAt`: validity of a labelled function at a point.
* `CobordismLow.DimensionTwo.jetMap`: the jets of a family of labelled functions.

## Main results

* `CobordismLow.DimensionTwo.isOpen_setOf_isGoodJet`.
* `CobordismLow.DimensionTwo.IsValidAt.mul`: multiplication by a positive function.
* `CobordismLow.DimensionTwo.isOpen_setOf_isValidAt`: validity is open in families.
-/

open Set Filter Function Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

/-- The value `a`, the first and second derivatives `b`, `c` and the label `e` of a labelled
function are good: no zero, or a simple upward zero, or a labelled simple downward zero, or a
label of the sign of the second derivative. -/
def IsGoodJet (a b c e : ℝ) : Prop :=
  a ≠ 0 ∨ 0 < b ∨ (b < 0 ∧ e ≠ 0) ∨ 0 < e * c

/-- A double zero is good exactly when its label has the sign of the second derivative. -/
theorem isGoodJet_zero_zero {c e : ℝ} : IsGoodJet 0 0 c e ↔ 0 < e * c := by
  simp [IsGoodJet]

/-- A jet with the same zero, with derivatives scaled by a positive number and the second one
changed only at a simple zero, stays good. -/
theorem IsGoodJet.scale {a b c e a' c' r : ℝ} (h : IsGoodJet a b c e) (hr : 0 < r)
    (ha : a ≠ 0 → a' ≠ 0) (hc : b = 0 → c' = r * c) : IsGoodJet a' (r * b) c' e := by
  rcases h with h | h | ⟨h, h'⟩ | h
  · exact .inl (ha h)
  · exact .inr (.inl (mul_pos hr h))
  · exact .inr (.inr (.inl ⟨mul_neg_of_pos_of_neg hr h, h'⟩))
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact .inr (.inr (.inl ⟨mul_neg_of_pos_of_neg hr hb, left_ne_zero_of_mul h.ne'⟩))
    · exact .inr (.inr (.inr (by rw [hc hb, mul_left_comm]; exact mul_pos hr h)))
    · exact .inr (.inl (mul_pos hr hb))

/-- The good jets form an open set. -/
theorem isOpen_setOf_isGoodJet :
    IsOpen {j : ℝ × ℝ × ℝ × ℝ | IsGoodJet j.1 j.2.1 j.2.2.1 j.2.2.2} := by
  simp only [IsGoodJet, ofPred_or, ofPred_and]
  exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).union
    ((isOpen_lt continuous_const (by fun_prop)).union
      (((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_ne_fun (by fun_prop) (by fun_prop))).union
        (isOpen_lt continuous_const (by fun_prop))))

/-- The function `f` with label `g` is valid at `u`. -/
def IsValidAt (f g : ℝ → ℝ) (u : ℝ) : Prop :=
  IsGoodJet (f u) (deriv f u) (deriv (deriv f) u) (g u)

variable {f f' g g' : ℝ → ℝ} {u : ℝ}

/-- A function is valid where it is not zero. -/
theorem isValidAt_of_ne_zero (h : f u ≠ 0) : IsValidAt f g u := .inl h

/-- Validity at a point depends on the function near it and on the label there. -/
theorem IsValidAt.congr (h : IsValidAt f g u) (hf : f' =ᶠ[𝓝 u] f) (hg : g' u = g u) :
    IsValidAt f' g' u := by
  unfold IsValidAt at *
  rwa [hf.eq_of_nhds, hf.deriv_eq, hf.deriv.deriv_eq, hg]

/-- A valid labelled function times a positive one is valid. -/
theorem IsValidAt.mul {r : ℝ → ℝ} (h : IsValidAt f g u) (hf : ContDiff ℝ 2 f)
    (hr : ContDiff ℝ 2 r) (hpos : 0 < r u) : IsValidAt (r * f) g u := by
  have hf₁ : Differentiable ℝ f := hf.differentiable (by simp)
  have hr₁ : Differentiable ℝ r := hr.differentiable (by simp)
  by_cases h0 : f u = 0
  · have hf₂ : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
    have hr₂ : Differentiable ℝ (deriv r) := hr.differentiable_deriv_two
    have e₁ : deriv (r * f) = fun x => deriv r x * f x + r x * deriv f x := by
      funext x
      exact deriv_mul (hr₁ x) (hf₁ x)
    have e₂ : deriv (deriv (r * f)) u =
        deriv (deriv r) u * f u + 2 * deriv r u * deriv f u + r u * deriv (deriv f) u := by
      rw [e₁, deriv_fun_add ((hr₂ u).fun_mul (hf₁ u)) ((hr₁ u).fun_mul (hf₂ u)),
        deriv_fun_mul (hr₂ u) (hf₁ u), deriv_fun_mul (hr₁ u) (hf₂ u)]
      ring
    unfold IsValidAt at *
    rw [e₂, congrFun e₁ u]
    simp only [Pi.mul_apply, h0, mul_zero, zero_add]
    rw [h0] at h
    exact h.scale hpos id fun hb => by simp [hb]
  · exact isValidAt_of_ne_zero (mul_ne_zero hpos.ne' h0)

/-- The jets of a family of labelled functions of one variable. -/
def jetMap {P : Type*} (F G : ℝ × P → ℝ) (q : ℝ × P) : ℝ × ℝ × ℝ × ℝ :=
  (F q, deriv (fun x => F (x, q.2)) q.1, deriv (deriv fun x => F (x, q.2)) q.1, G q)

/-- The jets of a family twice differentiable along lines with continuous label are continuous. -/
theorem continuous_jetMap {P : Type*} [TopologicalSpace P] {F G : ℝ × P → ℝ}
    (hF : IsContDiffAlongFibres 2 F univ) (hG : Continuous G) : Continuous (jetMap F G) := by
  have h₁ : IsContDiffAlongFibres 1 (fibreDeriv F) univ := hF.fibreDeriv isOpen_univ
  have h₂ : Continuous (fibreDeriv (fibreDeriv F)) :=
    continuousOn_univ.1 (h₁.fibreDeriv isOpen_univ).continuousOn
  have e₁ : ∀ q : ℝ × P, deriv (fun x => F (x, q.2)) q.1 = fibreDeriv F q 1 :=
    fun q => (fderiv_apply_one_eq_deriv ..).symm
  have e₂ : ∀ q : ℝ × P,
      deriv (deriv fun x => F (x, q.2)) q.1 = fibreDeriv (fibreDeriv F) q 1 1 := fun q => by
    have e : (deriv fun x => F (x, q.2)) =
        fun x => (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fibreDeriv F (x, q.2)) :=
      funext fun x => e₁ (x, q.2)
    rw [e, ← fderiv_apply_one_eq_deriv]
    show fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fun x => fibreDeriv F (x, q.2))
      q.1 1 = _
    rw [((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp q.1
        (h₁.hasFDerivAt (q := q) (mem_univ q))).fderiv]
    rfl
  refine (continuousOn_univ.1 hF.continuousOn).prodMk (Continuous.prodMk ?_
    (Continuous.prodMk ?_ hG))
  · simp only [e₁]
    exact (continuousOn_univ.1 h₁.continuousOn).clm_apply continuous_const
  · simp only [e₂]
    exact (h₂.clm_apply continuous_const).clm_apply continuous_const

/-- Validity is an open condition on the points of a family. -/
theorem isOpen_setOf_isValidAt {P : Type*} [TopologicalSpace P] {F G : ℝ × P → ℝ}
    (hF : IsContDiffAlongFibres 2 F univ) (hG : Continuous G) :
    IsOpen {q : ℝ × P | IsValidAt (fun x => F (x, q.2)) (fun x => G (x, q.2)) q.1} :=
  isOpen_setOf_isGoodJet.preimage (continuous_jetMap hF hG)

end CobordismLow.DimensionTwo
