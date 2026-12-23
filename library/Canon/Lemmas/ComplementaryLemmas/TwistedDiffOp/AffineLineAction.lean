import Canon.Lemmas.ComplementaryLemmas.TwistedDiffOp.AdditiveGroupAction
import Canon.Lemmas.ComplementaryLemmas.TwistedDiffOp.AffineLine

/-!
# The additive group acting on the differential operators on the affine line

The commutators with the coordinate `X` and with the derivative `∂` are locally nilpotent
derivations of the differential operators on the affine line, so they integrate to actions of the
additive group: the conjugation by `exp (t X)`, which fixes the functions, and by `exp (t ∂)`, the
translation.

* `exists_inner_X_pow`, `exists_inner_δ_pow`: the statements.
-/

noncomputable section

open Algebra Polynomial TensorProduct ComplementaryLemmas.AdditiveGroupAction

namespace ComplementaryLemmas.AffineLine

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

theorem coe_inner_X (x : DX) : (inner ℚ (ιDX X) x : E) = (-ad) (x : E) := by
  rw [LinearMap.neg_apply, ad_apply, neg_sub]
  rfl

theorem coe_inner_X_pow (n : ℕ) (x : DX) :
    ((inner ℚ (ιDX X) ^ n) x : E) = ((-ad) ^ n) (x : E) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, coe_inner_X, pow_succ (-ad),
      Module.End.mul_apply]

/-- The commutator with the coordinate is locally nilpotent. -/
theorem exists_inner_X_pow (x : DX) : ∃ n, (inner ℚ (ιDX X) ^ n) x = 0 := by
  have h (n : ℕ) : ∀ P : E, (ad ^ n) P = 0 → ((-ad) ^ n) P = 0 := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro P hP
      rw [pow_succ, Module.End.mul_apply] at hP ⊢
      rw [LinearMap.neg_apply, map_neg, ih _ hP, neg_zero]
  obtain ⟨n, hn⟩ := exists_ad_pow_eq_zero x.2
  exact ⟨n, Subtype.ext ((coe_inner_X_pow n x).trans (h n _ hn))⟩

/-- The coordinate commutes with the functions. -/
theorem inner_X_ι (a : ℚ[X]) : inner ℚ (ιDX X) (ιDX a) = 0 :=
  Subtype.ext (LinearMap.ext fun q => by
    change X * (a * q) - a * (X * q) = 0
    ring)

/-- `[X, d/dX] = -1`. -/
theorem inner_X_δ : inner ℚ (ιDX X) δ = -1 :=
  Subtype.ext (LinearMap.ext fun q => by
    change X * derivative q - derivative (X * q) = -q
    rw [derivative_mul, derivative_X]
    ring)

theorem inner_δ_ι (a : ℚ[X]) : inner ℚ δ (ιDX a) = ιDX (derivative a) :=
  Subtype.ext (LinearMap.ext fun q => by
    change derivative (a * q) - a * derivative q = derivative a * q
    rw [derivative_mul, add_sub_cancel_right])

theorem inner_δ_pow_ι (n : ℕ) (a : ℚ[X]) :
    (inner ℚ δ ^ n) (ιDX a) = ιDX (derivative^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, inner_δ_ι, ih,
      Function.iterate_succ_apply]

/-- The commutator with the derivative is locally nilpotent. -/
theorem exists_inner_δ_pow (x : DX) : ∃ n, (inner ℚ δ ^ n) x = 0 := by
  have hcomm (x : DX) : inner ℚ (ιDX X) (inner ℚ δ x) = inner ℚ δ (inner ℚ (ιDX X) x) := by
    refine (inner_inner_comm ℚ (fun y => ?_) x).symm
    rw [← inner_apply ℚ, inner_δ_ι, derivative_X, map_one]
    exact Commute.one_left y
  have hcomm' (n : ℕ) (x : DX) : inner ℚ (ιDX X) ((inner ℚ δ ^ n) x) =
      (inner ℚ δ ^ n) (inner ℚ (ιDX X) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hcomm]
  obtain ⟨m, hm⟩ := exists_inner_X_pow x
  induction m generalizing x with
  | zero => exact ⟨0, hm⟩
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply] at hm
    obtain ⟨n, hn⟩ := ih _ hm
    rw [← hcomm'] at hn
    obtain ⟨p, hp⟩ : ∃ p, (inner ℚ δ ^ n) x = ιDX p := by
      refine ⟨_, Subtype.ext (eq_mul_of_ad_eq_zero ?_)⟩
      rw [← neg_eq_zero, ← LinearMap.neg_apply, ← coe_inner_X, hn]
      rfl
    exact ⟨p.natDegree + 1 + n, by rw [pow_add, Module.End.mul_apply, hp, inner_δ_pow_ι,
      iterate_derivative_eq_zero (Nat.lt_succ_self _), map_zero]⟩

theorem exists_derivative_pow (p : ℚ[X]) : ∃ n, ((derivative : Module.End ℚ ℚ[X]) ^ n) p = 0 :=
  ⟨p.natDegree + 1, by rw [Module.End.pow_apply, iterate_derivative_eq_zero (Nat.lt_succ_self _)]⟩

/-- The additive group acting on the affine line by translation. -/
def translation : RightComodule ℚ ℚ[X] ℚ[X] := expComodule derivative exists_derivative_pow

/-- Translation sends the coordinate `X` to `X + t`. -/
theorem translation_coact_X : translation.coact X = X ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] X := by
  have h : ((derivative : Module.End ℚ ℚ[X]) ^ 2) X = 0 := by
    rw [Module.End.pow_apply]
    simp
  refine (expCoact_apply _ exists_derivative_pow h).trans ?_
  simp [Finset.sum_range_succ]

/-- The additive group acting trivially on the affine line. -/
def trivialAction : RightComodule ℚ ℚ[X] ℚ[X] := expComodule 0 fun _ => ⟨1, rfl⟩

/-- The additive group acting on the operators on the affine line by conjugation with
`exp (t X)`. -/
def phaseAction := conjugation ℚ (ιDX X) exists_inner_X_pow

end ComplementaryLemmas.AffineLine
