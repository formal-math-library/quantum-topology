import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Generators
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The derivative of a matrix representation with regular entries

Let `K` be a group with an algebra of regular functions and `c` a homomorphism from `K` to matrices
whose entries are regular.  Sending a point derivation to the matrix of its values at the entries is
a homomorphism of Lie algebras.  It turns the adjoint action of `K` into conjugation by `c`, and it
is the derivative of the representation of `K` on columns.  The derivative of the conjugation action
on matrices is the commutator.

## Main results

* `ComplementaryLemmas.RegularFunctions.matrixDifferential`: the homomorphism of Lie algebras.
* `ComplementaryLemmas.RegularFunctions.matrixDifferential_adjoint`: equivariance.
* `ComplementaryLemmas.RegularFunctions.isAlgebraic_mulVec`: the representation on columns.
* `ComplementaryLemmas.RegularFunctions.isAlgebraic_conj`: the representation on matrices.
-/

noncomputable section

open HopfAlgebra TensorProduct Matrix

namespace ComplementaryLemmas.RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K}

/-- The comultiplication of a function with a given addition formula. -/
theorem comul_eq_sum {ι : Type*} [Fintype ι] {f : S.Ring} {a b : ι → S.Ring}
    (h : ∀ x y, S.eval (x * y) f = ∑ i, S.eval x (a i) * S.eval y (b i)) :
    Coalgebra.comul (R := k) f = ∑ i, a i ⊗ₜ[k] b i :=
  eval₂_ext fun x y ↦ by rw [eval₂_comul, h, map_sum]; simp only [eval₂_tmul]

/-- The bracket of two point derivations at a function with a given addition formula. -/
theorem toForm_lie_eq_sum {ι : Type*} [Fintype ι] {f : S.Ring} {a b : ι → S.Ring}
    (h : ∀ x y, S.eval (x * y) f = ∑ i, S.eval x (a i) * S.eval y (b i))
    (ξ η : PointDerivation k S.Ring) :
    PointDerivation.toForm k S.Ring ⁅ξ, η⁆ f =
      ∑ i, (PointDerivation.toForm k S.Ring ξ (a i) * PointDerivation.toForm k S.Ring η (b i) -
        PointDerivation.toForm k S.Ring η (a i) * PointDerivation.toForm k S.Ring ξ (b i)) := by
  have key (ξ η : PointDerivation k S.Ring) :
      (WithConv.toConv (PointDerivation.toForm k S.Ring ξ) *
        WithConv.toConv (PointDerivation.toForm k S.Ring η)) f =
      ∑ i, PointDerivation.toForm k S.Ring ξ (a i) * PointDerivation.toForm k S.Ring η (b i) := by
    change LinearMap.mul' k k (TensorProduct.map (PointDerivation.toForm k S.Ring ξ)
      (PointDerivation.toForm k S.Ring η) (Coalgebra.comul f)) = _
    rw [comul_eq_sum h, map_sum, map_sum]
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
  rw [PointDerivation.toForm_lie, key, key, Finset.sum_sub_distrib]

/-- The values of the conjugate of a regular function. -/
theorem eval_pointConjugation (g x : K) (f : S.Ring) :
    S.eval x (pointConjugation (S.eval g) f) = S.eval (g * x * g⁻¹) f := by
  have key (x y : K) (f : S.Ring) :
      (WithConv.toConv (S.eval x) * WithConv.toConv (S.eval y)).ofConv f = S.eval (x * y) f := by
    rw [AlgHom.convMul_apply, ← S.eval₂_comul f x y]
    rfl
  have hinv : pointInv (S.eval g) = S.eval g⁻¹ := AlgHom.ext fun f ↦ S.eval_antipode f g
  rw [pointConjugation, AlgHom.comp_apply, apply_leftShift, key, apply_rightShift, hinv, key]

/-- A point derivation changes sign under the antipode. -/
theorem toForm_antipode (ξ : PointDerivation k S.Ring) (f : S.Ring) :
    PointDerivation.toForm k S.Ring ξ (antipode k f) = -PointDerivation.toForm k S.Ring ξ f := by
  obtain ⟨n, a, b, h⟩ := exists_eq_sum_tmul (Coalgebra.comul (R := k) f)
  have h₁ : ∑ i, antipode k (a i) * b i = algebraMap k S.Ring (Coalgebra.counit f) := by
    have := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) f
    rw [h, map_sum, map_sum] at this
    simpa using this
  have h₂ : ∑ i, (Coalgebra.counit (R := k) (a i)) • b i = f := by
    have := Coalgebra.rTensor_counit_comul (R := k) f
    rw [h, map_sum] at this
    simpa [← TensorProduct.tmul_sum] using congrArg (TensorProduct.lid k S.Ring) this
  have h₃ : ∑ i, (Coalgebra.counit (R := k) (b i)) • a i = f := by
    have := Coalgebra.lTensor_counit_comul (R := k) f
    rw [h, map_sum] at this
    simpa using congrArg (TensorProduct.rid k S.Ring) this
  have h₄ := congrArg (PointDerivation.toForm k S.Ring ξ) h₁
  rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero, map_sum]
    at h₄
  simp only [PointDerivation.toForm_mul, HopfAlgebra.counit_antipode] at h₄
  rw [Finset.sum_add_distrib] at h₄
  have h₅ : ∑ i, Coalgebra.counit (R := k) (a i) * PointDerivation.toForm k S.Ring ξ (b i) =
      PointDerivation.toForm k S.Ring ξ f := by
    conv_rhs => rw [← h₂, map_sum]
    simp
  have h₆ : ∑ i, PointDerivation.toForm k S.Ring ξ (antipode k (a i)) * Coalgebra.counit (b i) =
      PointDerivation.toForm k S.Ring ξ (antipode k f) := by
    conv_rhs => rw [← h₃, map_sum, map_sum]
    simp [mul_comm]
  rw [h₅, h₆] at h₄
  exact eq_neg_of_add_eq_zero_right h₄

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {c : K →* Matrix n n k} {x : Matrix n n S.Ring}

/-- The derivative at the unit of a matrix representation with regular entries, as a homomorphism of
Lie algebras. -/
def matrixDifferential (hx : ∀ g, x.map (S.eval g) = c g) :
    PointDerivation k S.Ring →ₗ⁅k⁆ Matrix n n k where
  toFun ξ := x.map (PointDerivation.toForm k S.Ring ξ)
  map_add' ξ η := by ext i j; simp
  map_smul' t ξ := by ext i j; simp
  map_lie' {ξ η} := by
    have h (g g' : K) (i j : n) :
        S.eval (g * g') (x i j) = ∑ l, S.eval g (x i l) * S.eval g' (x l j) := by
      have hg (g : K) (i j : n) : S.eval g (x i j) = c g i j := congrFun (congrFun (hx g) i) j
      simp only [hg, map_mul, Matrix.mul_apply]
    ext i j
    rw [map_apply, toForm_lie_eq_sum (fun g g' ↦ h g g' i j), Finset.sum_sub_distrib]
    rfl

/-- The entries of the derivative. -/
@[simp]
theorem matrixDifferential_apply (hx : ∀ g, x.map (S.eval g) = c g) (ξ : PointDerivation k S.Ring)
    (i j : n) : matrixDifferential hx ξ i j = PointDerivation.toForm k S.Ring ξ (x i j) :=
  rfl

/-- The derivative turns the adjoint action into conjugation. -/
theorem matrixDifferential_adjoint (hx : ∀ g, x.map (S.eval g) = c g) (g : K)
    (ξ : PointDerivation k S.Ring) :
    matrixDifferential hx (PointDerivation.adjoint (S.eval g) ξ) =
      c g * matrixDifferential hx ξ * c g⁻¹ := by
  have hg (g : K) (i j : n) : S.eval g (x i j) = c g i j := congrFun (congrFun (hx g) i) j
  ext i j
  have h : pointConjugation (S.eval g) (x i j) =
      ∑ m, ∑ l, (c g i l * c g⁻¹ m j) • x l m := Ring.ext fun y ↦ by
    rw [eval_pointConjugation, hg, map_mul, map_mul, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, hg, smul_eq_mul]
    ring
  rw [matrixDifferential_apply, PointDerivation.adjoint_apply, h, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, matrixDifferential_apply]
  ring

/-- A matrix representation with regular entries is algebraic on columns, with the derivative of the
matrices as its derivative. -/
theorem isAlgebraic_mulVec (hx : ∀ g, x.map (S.eval g) = c g) (ρ : Representation k K (n → k))
    (hρ : ∀ g v, ρ g v = c g *ᵥ v) :
    S.IsAlgebraic ρ fun ξ ↦ (matrixDifferential hx ξ).mulVecLin where
  locallyFinite v := ⟨⊤, trivial, inferInstance, fun _ _ _ ↦ trivial⟩
  hasDerivative ℓ v := by
    have hg (g : K) (i j : n) : S.eval g (x i j) = c g i j := congrFun (congrFun (hx g) i) j
    have hℓ (w : n → k) : ℓ w = ∑ i, w i * ℓ (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
      simp
    refine ⟨∑ i, ∑ j, (v j * ℓ (Pi.single i 1)) • x i j, fun g ↦ ?_, fun ξ ↦ ?_⟩
    · rw [hρ, hℓ, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mulVec, dotProduct, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hg, smul_eq_mul]
      ring
    · rw [hℓ, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mulVecLin_apply, mulVec, dotProduct, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, matrixDifferential_apply, smul_eq_mul]
      ring

/-- The conjugation of matrices by a matrix representation with regular entries is algebraic, with
the commutator as its derivative. -/
theorem isAlgebraic_conj (hx : ∀ g, x.map (S.eval g) = c g) (ρ : Representation k K (Matrix n n k))
    (hρ : ∀ g X, ρ g X = c g * X * c g⁻¹) :
    S.IsAlgebraic ρ fun ξ ↦ (LieAlgebra.ad k (Matrix n n k) (matrixDifferential hx ξ)) where
  locallyFinite v := ⟨⊤, trivial, inferInstance, fun _ _ _ ↦ trivial⟩
  hasDerivative ℓ X := by
    have hg (g : K) (i j : n) : S.eval g (x i j) = c g i j := congrFun (congrFun (hx g) i) j
    have hℓ (Y : Matrix n n k) : ℓ Y = ∑ i, ∑ j, Y i j * ℓ (Matrix.single i j 1) := by
      conv_lhs => rw [matrix_eq_sum_single Y, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    refine ⟨∑ i, ∑ j, ∑ m, ∑ l, (X l m * ℓ (Matrix.single i j 1)) •
      (x i l * antipode k (x m j)), fun g ↦ ?_, fun ξ ↦ ?_⟩
    · rw [hρ, hℓ, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, map_mul, eval_antipode, hg, hg, smul_eq_mul]
      ring
    · rw [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, hℓ, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hone (i j : n) : Coalgebra.counit (R := k) (x i j) = (1 : Matrix n n k) i j := by
        rw [counit_eq, hg, map_one]
      simp only [map_sum, map_smul, smul_eq_mul, PointDerivation.toForm_mul, toForm_antipode,
        HopfAlgebra.counit_antipode, hone, Matrix.sub_apply, Matrix.mul_apply,
        matrixDifferential_apply, Matrix.one_apply, sub_mul, Finset.sum_mul, mul_add,
        Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Matrix

end ComplementaryLemmas.RegularFunctions
