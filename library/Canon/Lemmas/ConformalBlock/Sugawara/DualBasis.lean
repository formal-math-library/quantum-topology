/-
Identities for the canonical element of an invariant form on a Lie algebra.
-/
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The canonical element of an invariant form

For a basis `b i` of a Lie algebra with a nondegenerate symmetric invariant form and the dual
basis `b' i`, the element `∑ b i ⊗ b' i` is symmetric and invariant.  Both facts are stated for
the value `∑ B (b i) (b' i)` of an arbitrary bilinear map `B`.

## Main results

* `LinearMap.BilinForm.sum_apply_dualBasis_comm`: symmetry.
* `LinearMap.BilinForm.sum_lie_apply_dualBasis`: invariance.
* `LinearMap.BilinForm.sum_lie_lie_dualBasis_eq`: its action on the Lie algebra.
-/

open Module

namespace LinearMap.BilinForm

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : LinearMap.BilinForm k V}

/-- The coordinates in a basis are the pairings with the dual basis. -/
theorem repr_eq_dualBasis_apply (hκ : κ.Nondegenerate) (b : Basis ι k V) (x : V) (i : ι) :
    b.repr x i = κ (κ.dualBasis hκ b i) x := by
  conv_rhs => rw [← b.sum_repr x, map_sum]
  simp [apply_dualBasis_left]

/-- A vector is the sum of the basis vectors weighted by the pairings with the dual basis. -/
theorem sum_dualBasis_apply_smul (hκ : κ.Nondegenerate) (b : Basis ι k V) (x : V) :
    ∑ i, κ (κ.dualBasis hκ b i) x • b i = x := by
  simp only [← repr_eq_dualBasis_apply hκ b x, b.sum_repr]

/-- A vector is the sum of the dual basis weighted by the pairings with the basis. -/
theorem sum_apply_smul_dualBasis (hκ : κ.Nondegenerate) (b : Basis ι k V) (x : V) :
    ∑ i, κ x (b i) • κ.dualBasis hκ b i = x := by
  conv_rhs => rw [← (κ.dualBasis hκ b).sum_repr x]
  simp [dualBasis_repr_apply]

/-- The canonical element is symmetric. -/
theorem sum_apply_dualBasis_comm (hκ : κ.Nondegenerate) (hs : κ.IsSymm) (b : Basis ι k V)
    (B : V →ₗ[k] V →ₗ[k] W) :
    ∑ i, B (b i) (κ.dualBasis hκ b i) = ∑ i, B (κ.dualBasis hκ b i) (b i) := by
  set b' := κ.dualBasis hκ b
  calc ∑ i, B (b i) (b' i) = ∑ i, ∑ j, κ (b' j) (b' i) • B (b i) (b j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← sum_dualBasis_apply_smul hκ b (b' i), map_sum]
        simp [b']
    _ = ∑ j, ∑ i, κ (b' i) (b' j) • B (b i) (b j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hs.eq]
    _ = ∑ i, B (b' i) (b i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← sum_dualBasis_apply_smul hκ b (b' j), map_sum, LinearMap.sum_apply]
        simp [b']

/-- The pairings of a basis with its dual basis add up to the dimension. -/
theorem sum_apply_dualBasis_self (hκ : κ.Nondegenerate) (hs : κ.IsSymm) (b : Basis ι k V) :
    ∑ i, κ (b i) (κ.dualBasis hκ b i) = (Fintype.card ι : k) := by
  simp [apply_dualBasis_right hκ hs]

/-- The canonical element does not depend on the basis. -/
theorem sum_apply_dualBasis_eq {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (hκ : κ.Nondegenerate)
    (b : Basis ι k V) (c : Basis ι' k V) (B : V →ₗ[k] V →ₗ[k] W) :
    ∑ i, B (b i) (κ.dualBasis hκ b i) = ∑ j, B (c j) (κ.dualBasis hκ c j) := by
  calc ∑ i, B (b i) (κ.dualBasis hκ b i) =
        ∑ i, ∑ j, κ (κ.dualBasis hκ c j) (b i) • B (c j) (κ.dualBasis hκ b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← sum_dualBasis_apply_smul hκ c (b i), map_sum, LinearMap.sum_apply]
        simp
    _ = ∑ j, B (c j) (κ.dualBasis hκ c j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← sum_apply_smul_dualBasis hκ b (κ.dualBasis hκ c j), map_sum]
        simp

variable {g : Type*} [LieRing g] [LieAlgebra k g] {Φ : LinearMap.BilinForm k g}

/-- The canonical element is invariant. -/
theorem sum_lie_apply_dualBasis (hΦ : Φ.Nondegenerate) (hi : Φ.lieInvariant g) (b : Basis ι k g)
    (B : g →ₗ[k] g →ₗ[k] W) (x : g) :
    ∑ i, B ⁅x, b i⁆ (Φ.dualBasis hΦ b i) = -∑ i, B (b i) ⁅x, Φ.dualBasis hΦ b i⁆ := by
  set b' := Φ.dualBasis hΦ b
  have h1 : ∀ i, B ⁅x, b i⁆ (b' i) = ∑ j, Φ (b' j) ⁅x, b i⁆ • B (b j) (b' i) := fun i => by
    conv_lhs => rw [← sum_dualBasis_apply_smul hΦ b ⁅x, b i⁆, map_sum, LinearMap.sum_apply]
    simp [b']
  have h2 : ∀ j, B (b j) ⁅x, b' j⁆ = ∑ i, -Φ (b' j) ⁅x, b i⁆ • B (b j) (b' i) := fun j => by
    conv_lhs => rw [← sum_apply_smul_dualBasis hΦ b ⁅x, b' j⁆, map_sum]
    simp [b', hi x]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun j _ => h2 j,
    Finset.sum_comm]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_neg]

/-- The Casimir element of an invariant form `Φ` acts on the Lie algebra by `2h` when the Killing
form is `2h Φ`. -/
theorem sum_lie_lie_dualBasis_eq (hΦ : Φ.Nondegenerate) (hi : Φ.lieInvariant g)
    (b : Basis ι k g) {h : k} (hK : killingForm k g = (2 * h) • Φ) (y : g) :
    ∑ i, ⁅b i, ⁅Φ.dualBasis hΦ b i, y⁆⁆ = (2 * h) • y := by
  refine sub_eq_zero.1 (hΦ.1 _ fun z => ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have htr : killingForm k g y z = ∑ i, Φ (Φ.dualBasis hΦ b i) ⁅y, ⁅z, b i⁆⁆ := by
    rw [killingForm, LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace k b,
      Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, repr_eq_dualBasis_apply hΦ]
    rfl
  rw [map_sum, LinearMap.sum_apply, map_smul, ← LinearMap.smul_apply, ← hK, htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : ⁅Φ.dualBasis hΦ b i, y⁆ = -⁅y, Φ.dualBasis hΦ b i⁆ := (lie_skew _ _).symm
  have e2 : ⁅b i, z⁆ = -⁅z, b i⁆ := (lie_skew _ _).symm
  have e3 := hi y (Φ.dualBasis hΦ b i) ⁅z, b i⁆
  rw [hi, e1, e2, map_neg, map_neg, LinearMap.neg_apply, neg_neg, e3, neg_neg]

/-- The brackets of a basis with its dual basis add up to zero. -/
theorem sum_lie_dualBasis_self [CharZero k] (hΦ : Φ.Nondegenerate) (hs : Φ.IsSymm)
    (b : Basis ι k g) : ∑ i, ⁅b i, Φ.dualBasis hΦ b i⁆ = 0 := by
  have h := sum_apply_dualBasis_comm hΦ hs b (LinearMap.mk₂ k (fun x y : g => ⁅x, y⁆)
    (fun x y z => add_lie x y z) (fun c x y => smul_lie c x y)
    (fun x y z => lie_add x y z) (fun c x y => lie_smul c x y))
  simp only [LinearMap.mk₂_apply] at h
  have h2 : (2 : k) • ∑ i, ⁅b i, Φ.dualBasis hΦ b i⁆ = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by rw [← lie_skew, neg_add_cancel]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end LinearMap.BilinForm
