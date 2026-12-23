/-
Kosaki's index of a conditional expectation.
-/
import Canon.Subfactor.ConditionalExpectation
import Canon.Subfactor.Factor
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Defs

/-!
# Kosaki's index of a conditional expectation

Kosaki attaches to a normal faithful conditional expectation `E` of a von Neumann algebra `M` onto
`N` an operator-valued weight `E⁻¹` of the commutant of `N` to the commutant of `M`.  If `M` is a
factor, then `E⁻¹ 1` is a scalar in `[1, ∞]`, the index of `E`.

The values of an operator-valued weight are positive self-adjoint operators that need be neither
bounded nor densely defined.  Such an operator `q` is given here by its quadratic form
`ξ ↦ ⟪ξ, q ξ⟫` with values in `[0, ∞]`.

## Main definitions

* `FurtherNotions.kosakiIndex.IsOperatorValuedWeight A P T`: `T` is a normal faithful semifinite
  operator-valued weight of `P` to `A`.
* `FurtherNotions.kosakiIndex.spatialForm M φ ξ`: the operator `θ^φ(ξ, ξ)` of Connes.
* `FurtherNotions.kosakiIndex.IsInverseWeight N M E T`: `T` is the operator-valued weight `E⁻¹`.
* `FurtherNotions.kosakiIndex N M E`: the index of `E`.

## See more

* A. Connes, *On the spatial theory of von Neumann algebras*, J. Funct. Anal. 35 (1980)
* U. Haagerup, *Operator-valued weights in von Neumann algebras, I*, J. Funct. Anal. 32 (1979)
* H. Kosaki, *Extension of Jones' theory on index to arbitrary factors*, J. Funct. Anal. 66 (1986)
-/

open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace FurtherNotions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace kosakiIndex

/-- `q` is the quadratic form of an element of the extended positive part of the von Neumann
algebra `M`, that is, of a positive self-adjoint operator on a closed subspace that is affiliated
with `M`: it satisfies the parallelogram law, is lower semicontinuous and does not change under the
unitaries that commute with `M`. -/
def IsExtendedPositive (M : VonNeumannAlgebra H) (q : H → ℝ≥0∞) : Prop :=
  (∀ (c : ℂ) (ξ : H), q (c • ξ) = ‖c‖ₑ ^ 2 * q ξ) ∧
    (∀ ξ η : H, q (ξ + η) + q (ξ - η) = 2 * q ξ + 2 * q η) ∧
    LowerSemicontinuous q ∧
    ∀ u ∈ M.commutant, u ∈ unitary (H →L[ℂ] H) → ∀ ξ, q (u ξ) = q ξ

/-- `φ` is a normal weight on the von Neumann algebra `M`: an additive, positively homogeneous map
of the positive elements of `M` to `[0, ∞]` that preserves the suprema of directed sets. -/
def IsNormalWeight (M : VonNeumannAlgebra H) (φ : (H →L[ℂ] H) → ℝ≥0∞) : Prop :=
  (∀ x ∈ M, ∀ y ∈ M, 0 ≤ x → 0 ≤ y → φ (x + y) = φ x + φ y) ∧
    (∀ (r : ℝ≥0), ∀ x ∈ M, 0 ≤ x → φ ((r : ℂ) • x) = r * φ x) ∧
    ∀ s : Set (H →L[ℂ] H), s ⊆ M → (∀ x ∈ s, 0 ≤ x) → s.Nonempty → DirectedOn (· ≤ ·) s →
      ∀ x, IsLUB s x → φ x = ⨆ y ∈ s, φ y

/-- `T` is a normal faithful semifinite operator-valued weight of the von Neumann algebra `P` to its
von Neumann subalgebra `A`: it carries the positive elements of `P` to the extended positive part of
`A`, is additive, positively homogeneous and normal, and `T (a⋆ x a) = a⋆ (T x) a` for `a` in `A`.
It is faithful, `T x = 0` only for `x = 0`, and semifinite: the left ideal of the `x` in `P` for
which `T (x⋆ x)` is bounded is weakly dense, or equivalently kills no nonzero vector. -/
def IsOperatorValuedWeight (A P : VonNeumannAlgebra H) (T : (H →L[ℂ] H) → H → ℝ≥0∞) : Prop :=
  A ≤ P ∧
    (∀ x ∈ P, 0 ≤ x → IsExtendedPositive A (T x)) ∧
    (∀ ξ, IsNormalWeight P fun x => T x ξ) ∧
    (∀ a ∈ A, ∀ x ∈ P, 0 ≤ x → ∀ ξ, T (star a * x * a) ξ = T x (a ξ)) ∧
    (∀ x ∈ P, 0 ≤ x → T x = 0 → x = 0) ∧
    ∀ ξ : H, (∀ x ∈ P, (∃ r : ℝ≥0, ∀ η, T (star x * x) η ≤ r * ‖η‖ₑ ^ 2) → x ξ = 0) → ξ = 0

/-- The operator `θ^φ(ξ, ξ)` of Connes for a weight `φ` on `M` and a vector `ξ`, as a quadratic
form.  It is `R R⋆` for the operator `R` that carries the class of `x` in the space of `φ` to
`x ξ`. -/
def spatialForm (M : VonNeumannAlgebra H) (φ : (H →L[ℂ] H) → ℝ≥0∞) (ξ η : H) : ℝ≥0∞ :=
  ⨆ (x ∈ M) (_ : φ (star x * x) ≤ 1), ‖⟪η, x ξ⟫_ℂ‖ₑ ^ 2

/-- `T` is the operator-valued weight `E⁻¹` of the commutant of `N` to the commutant of `M` that
Kosaki attaches to a normal faithful conditional expectation `E` of `M` onto `N`.  It is
characterised by `E⁻¹ (θ^φ(ξ, ξ)) = θ^(φ ∘ E)(ξ, ξ)` for the normal weights `φ` on `N` and the
vectors `ξ` for which `θ^φ(ξ, ξ)` is a bounded operator `a`. -/
def IsInverseWeight (N M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (T : (H →L[ℂ] H) → H → ℝ≥0∞) : Prop :=
  Subfactor.IsExpectation N M E ∧ Subfactor.IsNormalOn M E ∧ Subfactor.IsFaithfulOn M E ∧
    IsOperatorValuedWeight M.commutant N.commutant T ∧
    ∀ φ, IsNormalWeight N φ → ∀ ξ : H, ∀ a ∈ N.commutant, 0 ≤ a →
      (∀ η, ENNReal.ofReal (a.reApplyInnerSelf η) = spatialForm N φ ξ η) →
      T a = spatialForm M (φ ∘ E) ξ

end kosakiIndex

/-- **Kosaki's index** of a normal faithful conditional expectation `E` of a factor `M` onto a
subfactor `N`: the scalar `E⁻¹ 1` in `[1, ∞]`, where `E⁻¹` is Kosaki's operator-valued weight of the
commutant of `N` to the commutant of `M`.  It is the sum `∑ bᵢ bᵢ⋆` of any finite basis of `M` for
`E`, and infinite if there is no such basis
(`FurtherNotions.kosakiIndex_eq_coe_iff_exists_finite_basis`).  Kosaki's formula also holds with the
roles of `E` and `E⁻¹` exchanged: `FurtherNotions.kosakiIndex.IsInverseWeight.map_eq_spatialForm`.  If
`M` has a trace and `E` preserves it, the index is the Jones index
(`FurtherNotions.kosakiIndex_eq_jonesIndex`).

There is exactly one such scalar, and the value is written as the infimum of the set of them.

See more: standard textbooks
Convention: `E⁻¹` solves `E⁻¹(θ^φ(ξ,ξ)) = θ^(φ∘E)(ξ,ξ)`, Kosaki's equation of spatial derivatives inverted; unbounded operators are quadratic forms; default `∞` unless `N` and `M` are factors on a nonzero space and `E` is a normal faithful conditional expectation of `M` onto `N` -/
def kosakiIndex (N M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : ℝ≥0∞ :=
  sInf {r | Nontrivial H ∧ N.IsFactorB ∧ M.IsFactorB ∧
    ∃ T, kosakiIndex.IsInverseWeight N M E T ∧ ∀ ξ, T 1 ξ = r * ‖ξ‖ₑ ^ 2}

end FurtherNotions

end
