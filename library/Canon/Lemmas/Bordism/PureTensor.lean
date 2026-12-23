/-
Pure tensors in the space of `n` circles of a unitary surface theory.
-/
import Canon.Bordism.LoopSurface
import Canon.Lemmas.Bordism.SurfaceTheory
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Pure tensors

Let `T` be a unitary topological quantum field theory in two dimensions and `H = T.H circle`.
The pure tensors `x₁ ⊗ ⋯ ⊗ xₙ` of the space of `n` circles have the product inner product
(`inner_pureTensor`), those of the vectors of an orthonormal basis of `H` are orthonormal
(`inner_pureTensor_basis`), and the tensor products of the vectors of two orthonormal bases form
an orthonormal basis of the space of a disjoint union (`tensorBasis`).  The exchange of the first
two of the circles exchanges the first two factors (`U_sumSwapFirst`).
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The diffeomorphism of `X ⊔ (X ⊔ Y)` that exchanges the first two summands. -/
def sumSwapFirst (X Y : ClosedOrientedManifold 1) :
    (X.sum (X.sum Y)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (X.sum (X.sum Y)).carrier :=
  (sumAssoc X X Y).symm.trans
    ((sumCongr (sumComm X X) (Diffeomorph.refl (𝓡 1) Y.carrier ∞)).trans (sumAssoc X X Y))

/-- The exchange of the first two summands of `X ⊔ (X ⊔ Y)` preserves orientation. -/
theorem preserves_sumSwapFirst (X Y : ClosedOrientedManifold 1) :
    (X.sum (X.sum Y)).orientation.Preserves (X.sum (X.sum Y)).orientation (sumSwapFirst X Y) :=
  preserves_trans (preserves_symm _ (preserves_sumAssoc X X Y))
    (preserves_trans (preserves_sumCongr (preserves_sumComm X X) (preserves_refl Y))
      (preserves_sumAssoc X X Y))

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

/-! ### Pure tensors -/

/-- The pure tensor of `n + 1` vectors is the tensor product of the first vector with the pure
tensor of the others. -/
theorem pureTensor_succ {n : ℕ} (x : Fin (n + 1) → T.H circle) :
    T.pureTensor x =
      T.tensor circle (BraidRep.tensorPow circle n) (x 0 ⊗ₜ[ℂ] T.pureTensor (Fin.tail x)) :=
  rfl

/-- The inner product of two pure tensors is the product of the inner products of their
factors. -/
theorem inner_pureTensor : ∀ {n : ℕ} (x y : Fin n → T.H circle),
    inner ℂ (T.pureTensor x) (T.pureTensor y) = ∏ i, inner ℂ (x i) (y i)
  | 0, x, y =>
    (LinearIsometryEquiv.inner_map_map T.unit.symm (1 : ℂ) 1).trans (by simp)
  | n + 1, x, y =>
    (T.inner_tensor circle (BraidRep.tensorPow circle n) (x 0) (y 0) (T.pureTensor (Fin.tail x))
      (T.pureTensor (Fin.tail y))).trans (by
        rw [inner_pureTensor, Fin.prod_univ_succ]
        rfl)

/-- The maps `U` of the exchange of the first two summands of `X ⊔ (X ⊔ Y)` exchanges the first
two factors. -/
theorem U_sumSwapFirst (X Y : ClosedOrientedManifold 1) (x y : T.H X) (z : T.H Y) :
    T.U (sumSwapFirst X Y) (preserves_sumSwapFirst X Y)
        (T.tensor X (X.sum Y) (x ⊗ₜ[ℂ] T.tensor X Y (y ⊗ₜ[ℂ] z))) =
      T.tensor X (X.sum Y) (y ⊗ₜ[ℂ] T.tensor X Y (x ⊗ₜ[ℂ] z)) := by
  have h₁ : T.U (sumAssoc X X Y).symm (preserves_symm _ (preserves_sumAssoc X X Y))
      (T.tensor X (X.sum Y) (x ⊗ₜ[ℂ] T.tensor X Y (y ⊗ₜ[ℂ] z))) =
        T.tensor (X.sum X) Y (T.tensor X X (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) := by
    rw [← T.U_sumAssoc, T.U_symm_apply]
  unfold sumSwapFirst
  rw [T.U_trans _ (preserves_symm _ (preserves_sumAssoc X X Y)) _
    (preserves_trans (preserves_sumCongr (preserves_sumComm X X) (preserves_refl Y))
      (preserves_sumAssoc X X Y)), h₁,
    T.U_trans _ (preserves_sumCongr (preserves_sumComm X X) (preserves_refl Y)) _
      (preserves_sumAssoc X X Y), T.U_sumCongr _ (preserves_sumComm X X) _ (preserves_refl Y),
    T.U_sumComm, T.U_refl, T.U_sumAssoc]

/-! ### Orthonormal bases of tensor products -/

section Basis

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {M N : ClosedOrientedManifold 1}

/-- The orthonormal basis `e_i ⊗ f_j` of the space of a disjoint union `M ⊔ N`, for orthonormal
bases `e` of the space of `M` and `f` of the space of `N`. -/
def tensorBasis (e : OrthonormalBasis ι ℂ (T.H M)) (f : OrthonormalBasis κ ℂ (T.H N)) :
    OrthonormalBasis (ι × κ) ℂ (T.H (M.sum N)) :=
  ((e.toBasis.tensorProduct f.toBasis).map (T.tensor M N)).toOrthonormalBasis (by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨i, j⟩ ⟨i', j'⟩
    simp only [Module.Basis.map_apply, Module.Basis.tensorProduct_apply,
      OrthonormalBasis.coe_toBasis, T.inner_tensor,
      orthonormal_iff_ite.1 e.orthonormal i i', orthonormal_iff_ite.1 f.orthonormal j j',
      Prod.mk.injEq]
    split_ifs <;> simp_all)

theorem tensorBasis_apply (e : OrthonormalBasis ι ℂ (T.H M)) (f : OrthonormalBasis κ ℂ (T.H N))
    (i : ι) (j : κ) : T.tensorBasis e f (i, j) = T.tensor M N (e i ⊗ₜ[ℂ] f j) := by
  simp [tensorBasis]

/-- The orthonormal basis of the space `ℂ` of the empty manifold: the vector `1`. -/
def unitBasis : OrthonormalBasis Unit ℂ (T.H (empty 1)) :=
  (OrthonormalBasis.singleton Unit ℂ).map T.unit.symm

theorem unitBasis_apply (u : Unit) : T.unitBasis u = T.unit.symm 1 := by
  simp [unitBasis]

end Basis

section PureBasis

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (T.H circle))

/-- The pure tensors of the vectors of an orthonormal basis are orthonormal. -/
theorem inner_pureTensor_basis [DecidableEq ι] {n : ℕ} (f g : Fin n → ι) :
    inner ℂ (T.pureTensor fun k => b (f k)) (T.pureTensor fun k => b (g k)) =
      if f = g then 1 else 0 := by
  rw [inner_pureTensor]
  simp only [orthonormal_iff_ite.1 b.orthonormal]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

/-- A vector of the space of one circle is the sum of its inner products with the vectors
`x_i ⊗ 1` times these vectors. -/
theorem sum_inner_pureTensor_one (v : T.H (BraidRep.tensorPow circle 1)) :
    ∑ i, inner ℂ (T.pureTensor ![b i]) v • T.pureTensor ![b i] = v := by
  have h := (T.tensorBasis b T.unitBasis).sum_repr' v
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, tensorBasis_apply, unitBasis_apply] at h
  exact h

/-- A vector of the space of two circles is the sum of its inner products with the vectors
`x_i ⊗ x_j` times these vectors. -/
theorem sum_inner_pureTensor_two (v : T.H (BraidRep.tensorPow circle 2)) :
    ∑ i, ∑ j, inner ℂ (T.pureTensor ![b i, b j]) v • T.pureTensor ![b i, b j] = v := by
  have h := (T.tensorBasis b (T.tensorBasis b T.unitBasis)).sum_repr' v
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, tensorBasis_apply, unitBasis_apply] at h
  exact h

/-- A vector of the space of three circles is the sum of its inner products with the vectors
`x_i ⊗ x_j ⊗ x_k` times these vectors. -/
theorem sum_inner_pureTensor_three (v : T.H (BraidRep.tensorPow circle 3)) :
    ∑ i, ∑ j, ∑ k, inner ℂ (T.pureTensor ![b i, b j, b k]) v • T.pureTensor ![b i, b j, b k] =
      v := by
  have h := (T.tensorBasis b (T.tensorBasis b (T.tensorBasis b T.unitBasis))).sum_repr' v
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, tensorBasis_apply, unitBasis_apply] at h
  exact h

/-- The inner product of `x_i ⊗ 1` with a combination of such vectors is its coefficient. -/
theorem inner_pureTensor_sum_one (c : ι → ℂ) (i : ι) :
    inner ℂ (T.pureTensor ![b i]) (∑ i', c i' • T.pureTensor ![b i']) = c i := by
  classical
  have e : ∀ i' : ι, inner ℂ (T.pureTensor ![b i]) (T.pureTensor ![b i']) =
      if i = i' then 1 else 0 := fun i' => by
    have h' := T.inner_pureTensor_basis b ![i] ![i']
    simp only [Matrix.vecCons_inj, and_true] at h'
    rw [← h']
    congr 2 <;> funext k <;> fin_cases k <;> rfl
  rw [inner_sum]
  simp [inner_smul_right, e]

/-- The inner product of `x_i ⊗ x_j` with a combination of such vectors is its coefficient. -/
theorem inner_pureTensor_sum_two (c : ι → ι → ℂ) (i j : ι) :
    inner ℂ (T.pureTensor ![b i, b j]) (∑ i', ∑ j', c i' j' • T.pureTensor ![b i', b j']) =
      c i j := by
  classical
  have e : ∀ i' j' : ι, inner ℂ (T.pureTensor ![b i, b j]) (T.pureTensor ![b i', b j']) =
      if i = i' ∧ j = j' then 1 else 0 := fun i' j' => by
    have h' := T.inner_pureTensor_basis b ![i, j] ![i', j']
    simp only [Matrix.vecCons_inj, and_true] at h'
    rw [← h']
    congr 2 <;> funext k <;> fin_cases k <;> rfl
  rw [inner_sum]
  simp only [inner_sum, inner_smul_right, e, mul_ite, mul_one, mul_zero, ite_and]
  simp

/-- The inner product of `x_i ⊗ x_j ⊗ x_k` with a combination of such vectors is its
coefficient. -/
theorem inner_pureTensor_sum_three (c : ι → ι → ι → ℂ) (i j k : ι) :
    inner ℂ (T.pureTensor ![b i, b j, b k])
        (∑ i', ∑ j', ∑ k', c i' j' k' • T.pureTensor ![b i', b j', b k']) = c i j k := by
  classical
  have e : ∀ i' j' k' : ι,
      inner ℂ (T.pureTensor ![b i, b j, b k]) (T.pureTensor ![b i', b j', b k']) =
        if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := fun i' j' k' => by
    have h' := T.inner_pureTensor_basis b ![i, j, k] ![i', j', k']
    simp only [Matrix.vecCons_inj, and_true] at h'
    rw [← h']
    congr 2 <;> funext l <;> fin_cases l <;> rfl
  rw [inner_sum]
  simp only [inner_sum, inner_smul_right, e, mul_ite, mul_one, mul_zero, ite_and]
  simp

end PureBasis

/-- The map of the diffeomorphism `S¹ ⊔ ∅ ≃ S¹` carries the vector `x ⊗ 1` to `x`. -/
theorem U_sumEmpty_pureTensor (x : T.H circle) :
    T.U (sumEmpty circle) (preserves_sumEmpty circle) (T.pureTensor ![x]) = x := by
  refine (T.U_sumEmpty circle x (T.unit.symm 1)).trans ?_
  rw [LinearIsometryEquiv.apply_symm_apply, one_smul]

end UnitarySurfaceTheory

end BordismB
