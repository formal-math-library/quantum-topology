/-
Möbius transformations on the vacuum sector of a net.
-/
import Canon.ConformalNet.MuIndex
import Mathlib.Algebra.Order.Group.End
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Möbius representation on the vacuum sector

The vacuum sector of a conformal net carries a unitary representation of the universal cover of the
group of Möbius transformations of the circle, in which every element moves the actions of the
intervals of the circle as it moves the intervals.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsMoebiusRepresentation`: the Möbius representation on the vacuum sector.
-/

open ConformalNet VonNeumannAlgebra
open scoped ComplexConjugate Real Topology

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The universal cover of the group of Möbius transformations of the circle `ℝ / 4ℤ`, whose point
`t` is read as the complex number `exp (iπt/2)`: the increasing bijections of the line that lift a
transformation `z ↦ (a z + b) / (b̄ z + ā)` with `|b| < |a|`. -/
def moebiusCover : Subgroup (ℝ ≃o ℝ) where
  carrier := {g | ∃ a b : ℂ, ‖b‖ < ‖a‖ ∧ ∀ t, Circle.exp (π / 2 * g t) *
    (conj b * Circle.exp (π / 2 * t) + conj a) = a * Circle.exp (π / 2 * t) + b}
  one_mem' := ⟨1, 0, by simp, by simp⟩
  mul_mem' := by
    rintro g h ⟨a, b, hab, hg⟩ ⟨c, d, hcd, hh⟩
    refine ⟨a * c + b * conj d, a * d + b * conj c, ?_, fun t => ?_⟩
    · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.1 ?_)
      rw [show ‖a * c + b * conj d‖ ^ 2 - ‖a * d + b * conj c‖ ^ 2 =
          (‖a‖ ^ 2 - ‖b‖ ^ 2) * (‖c‖ ^ 2 - ‖d‖ ^ 2) by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring]
      exact mul_pos (sub_pos.2 (by gcongr)) (sub_pos.2 (by gcongr))
    · simp only [map_add, map_mul, Complex.conj_conj, RelIso.mul_apply]
      linear_combination (conj d * Circle.exp (π / 2 * t) + conj c) * hg (h t) +
        (a - conj b * Circle.exp (π / 2 * g (h t))) * hh t
  inv_mem' := by
    rintro g ⟨a, b, hab, hg⟩
    refine ⟨conj a, -b, by simpa using hab, fun t => ?_⟩
    have := hg (g⁻¹ t)
    rw [RelIso.apply_inv_self] at this
    simp only [map_neg, Complex.conj_conj]
    linear_combination -this

variable {B : Net}

/-- `a` is the action of `x` on the vacuum sector of the circle `ℝ / 4ℤ` when its interval `K` is
placed on the circle by `f`: the upper half `[-1, 1]` acts from the left on the standard form `T` of
its algebra, and the lower half, reflected by `t ↦ 2 - t`, from the right. -/
def IsArcAction (T : StandardForm (B.alg upperHalf).alg) {K : Interval} (f : ℝ → ℝ)
    (x : (B.alg K).Elements) (a : T.space →L[ℂ] T.space) : Prop :=
  ∃ (k : Interval.Emb K upperHalf) (n : ℤ),
    (∀ t, (k t : ℝ) = f t + 4 * n) ∧ a = T.rep (B.map k x) ∨
      (∀ t, (k t : ℝ) = 2 - f t + 4 * n) ∧ a = (T.right (B.map k x)).unop

/-- `U` is the Möbius representation on the vacuum sector of the net `B`, realised on a standard
form `T` of the algebra of the upper half circle: a strongly continuous unitary representation in
which every `g` carries the action of an interval of the circle to the action of the image of this
interval. Transformations converge when they do so at every point of the line.

See more: standard notion (Bartels, Douglas, Henriques, Conformal nets I, Theorem 2.13)
Convention: a representation of the universal cover of the Möbius group, hence of the group itself when the full turn acts trivially; the law is asked of intervals that lie with their images in half circles, which generate. In full: for a conformal net `U` is unique, and it is continuous. -/
def IsMoebiusRepresentation (T : StandardForm (B.alg upperHalf).alg)
    (U : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space)) : Prop :=
  (∀ v, Continuous[.induced (fun g t => g.1 t) inferInstance, inferInstance] fun g => U g v) ∧
    ∀ (g : moebiusCover) {K : Interval} (x : (B.alg K).Elements) (a b : T.space →L[ℂ] T.space),
      IsArcAction T id x a → IsArcAction T g.1 x b → ∀ v, U g (a v) = b (U g v)

end FieldTheoryResults.ConformalNets
