/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Equivariant.Idempotent
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The product of equivariant `K_0` groups of commuting algebras

Two equivariant algebra maps `R → D` and `S → D` whose images commute give a biadditive map
`K_0^G(R) × K_0^G(S) → K_0^G(D)`: the tensor product of modules, that is the Kronecker product of
idempotent matrices.

## Main definitions

* `KTheory.equivariantK0.cross`: the product.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace KTheory

/-- Two equivariant maps of algebras to an algebra `D` with commuting images. -/
structure CommutingMaps {G R S D : Type*} [Group G] [Semiring R] [Algebra ℂ R] [Semiring S]
    [Algebra ℂ S] [Semiring D] [Algebra ℂ D] (α : G →* (R →ₐ[ℂ] R)) (β : G →* (S →ₐ[ℂ] S))
    (δ : G →* (D →ₐ[ℂ] D)) where
  /-- The map from the first algebra. -/
  left : R →ₐ[ℂ] D
  /-- The map from the second algebra. -/
  right : S →ₐ[ℂ] D
  /-- The first map is equivariant. -/
  left_comm : ∀ g r, left (α g r) = δ g (left r)
  /-- The second map is equivariant. -/
  right_comm : ∀ g s, right (β g s) = δ g (right s)
  /-- The images commute. -/
  commute : ∀ r s, Commute (left r) (right s)

/-- The Kronecker product of matrices over a ring multiplies componentwise when the entries of
the two inner factors commute. -/
theorem kronecker_mul_of_commute {R : Type*} [Semiring R] {l m n l' m' n' : Type*} [Fintype m]
    [Fintype m'] (A : Matrix l m R) (B : Matrix l' m' R) (C : Matrix m n R) (D : Matrix m' n' R)
    (h : ∀ i j k k', Commute (C i j) (B k k')) : (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, ← mul_assoc (B i' b), ← (h a j i' b).eq, mul_assoc, mul_assoc]

namespace EquivariantIdempotent

variable {G : Type*} [Group G] [TopologicalSpace G] {R : Type*} [Semiring R] [Algebra ℂ R]
  {α : G →* (R →ₐ[ℂ] R)}

/-- An equivariant idempotent is equivalent to the one given by renumbering its index set. -/
theorem equivalent_of_reindex {P Q : EquivariantIdempotent α} (e : Fin P.rank ≃ Fin Q.rank)
    (hm : Q.matrix = reindex e e P.matrix) (hr : ∀ g, Q.rep g = reindex e e (P.rep g)) :
    P.Equivalent Q := by
  refine ⟨P.matrix.submatrix e.symm id, P.matrix.submatrix id e.symm, ?_, ?_, fun g => ?_,
    fun g => ?_⟩
  · rw [submatrix_mul_equiv, P.isIdempotentElem.eq, submatrix_id_id]
  · rw [← submatrix_mul _ _ _ id _ Function.bijective_id, P.isIdempotentElem.eq, hm]
    rfl
  · rw [hr, reindex_apply, ← submatrix_map, ← submatrix_map, submatrix_mul_equiv,
      P.equivariant g]
    exact submatrix_mul _ _ _ id _ Function.bijective_id
  · rw [hr, reindex_apply, ← submatrix_map, ← submatrix_map, submatrix_mul_equiv,
      ← P.equivariant g]
    exact (submatrix_mul ((P.rep g).map (algebraMap ℂ R)) _ id id _ Function.bijective_id).symm

end EquivariantIdempotent

variable {G R S D : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R] [Semiring S]
  [Algebra ℂ S] [Semiring D] [Algebra ℂ D] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}
  {δ : G →* (D →ₐ[ℂ] D)}

namespace CommutingMaps

variable (i : CommutingMaps α β δ)

/-- The Kronecker product of matrices over the two algebras, over `D`, numbered by pairs. -/
def kron {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m') (Fin n') S) :
    Matrix (Fin (m * m')) (Fin (n * n')) D :=
  reindex finProdFinEquiv finProdFinEquiv ((A.map i.left) ⊗ₖ (B.map i.right))

omit [TopologicalSpace G] in
/-- The product of Kronecker products is the Kronecker product of the products. -/
theorem kron_mul {l m n l' m' n' : ℕ} (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin l') (Fin m') S) (C : Matrix (Fin m) (Fin n) R)
    (E : Matrix (Fin m') (Fin n') S) : i.kron A B * i.kron C E = i.kron (A * C) (B * E) := by
  simp only [kron, reindex_apply, submatrix_mul_equiv, Matrix.map_mul]
  rw [kronecker_mul_of_commute]
  exact fun a b c d => i.commute _ _

omit [TopologicalSpace G] in
/-- The action on a Kronecker product is that on the factors. -/
theorem map_kron (g : G) {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin m') (Fin n') S) :
    (i.kron A B).map (δ g) = i.kron (A.map (α g)) (B.map (β g)) := by
  ext a b
  simp [kron, kroneckerMap_apply, i.left_comm, i.right_comm]

omit [TopologicalSpace G] in
/-- A Kronecker product of scalar matrices is a scalar matrix. -/
theorem kron_algebraMap {m m' : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin m') (Fin m') ℂ) :
    i.kron (A.map (algebraMap ℂ R)) (B.map (algebraMap ℂ S)) =
      (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)).map (algebraMap ℂ D) := by
  ext a b
  simp [kron, kroneckerMap_apply, map_mul]

/-- The tensor product `ρ ⊗ σ` of two representations by matrices. -/
def prodRep {m n : ℕ} (ρ : G →* Matrix (Fin m) (Fin m) ℂ) (σ : G →* Matrix (Fin n) (Fin n) ℂ) :
    G →* Matrix (Fin (m * n)) (Fin (m * n)) ℂ where
  toFun g := reindex finProdFinEquiv finProdFinEquiv (ρ g ⊗ₖ σ g)
  map_one' := by simp
  map_mul' g h := by simp [mul_kronecker_mul]

/-- The product of two equivariant idempotents: the Kronecker product of the matrices, with the
tensor product of the representations. -/
def prod (P : EquivariantIdempotent α) (Q : EquivariantIdempotent β) :
    EquivariantIdempotent δ where
  rank := P.rank * Q.rank
  rep := prodRep P.rep Q.rep
  continuous_rep := by
    refine continuous_matrix fun a b => ?_
    simp only [prodRep, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply, submatrix_apply,
      kroneckerMap_apply]
    exact ((continuous_apply_apply _ _).comp P.continuous_rep).mul
      ((continuous_apply_apply _ _).comp Q.continuous_rep)
  matrix := i.kron P.matrix Q.matrix
  isIdempotentElem := by
    change i.kron P.matrix Q.matrix * i.kron P.matrix Q.matrix = _
    rw [i.kron_mul, P.isIdempotentElem.eq, Q.isIdempotentElem.eq]
  equivariant g := by
    change (reindex _ _ (P.rep g ⊗ₖ Q.rep g)).map _ * _ = _ * (reindex _ _ _).map _
    rw [← i.kron_algebraMap, i.map_kron, i.kron_mul, i.kron_mul, P.equivariant, Q.equivariant]

/-- Equivalent idempotents have equivalent products. -/
theorem prod_equivalent {P P' : EquivariantIdempotent α} {Q Q' : EquivariantIdempotent β}
    (hP : P.Equivalent P') (hQ : Q.Equivalent Q') : (i.prod P Q).Equivalent (i.prod P' Q') := by
  obtain ⟨u, v, hvu, huv, hu, hv⟩ := hP
  obtain ⟨u', v', hvu', huv', hu', hv'⟩ := hQ
  refine ⟨i.kron u u', i.kron v v', ?_, ?_, fun g => ?_, fun g => ?_⟩
  · exact (i.kron_mul v v' u u').trans (congrArg₂ i.kron hvu hvu')
  · exact (i.kron_mul u u' v v').trans (congrArg₂ i.kron huv huv')
  · change (prodRep P'.rep Q'.rep g).map (algebraMap ℂ D) * (i.kron u u').map (δ g) =
      i.kron u u' * (prodRep P.rep Q.rep g).map (algebraMap ℂ D)
    simp only [prodRep, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← i.kron_algebraMap, ← i.kron_algebraMap, i.map_kron, i.kron_mul, i.kron_mul, hu, hu']
  · change (prodRep P.rep Q.rep g).map (algebraMap ℂ D) * (i.kron v v').map (δ g) =
      i.kron v v' * (prodRep P'.rep Q'.rep g).map (algebraMap ℂ D)
    simp only [prodRep, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← i.kron_algebraMap, ← i.kron_algebraMap, i.map_kron, i.kron_mul, i.kron_mul, hv, hv']

/-- The renumbering that distributes a product of index sets over a sum in the first factor. -/
def distribLeft (a b c : ℕ) : Fin ((a + b) * c) ≃ Fin (a * c + b * c) :=
  finProdFinEquiv.symm.trans ((finSumFinEquiv.symm.prodCongr (Equiv.refl _)).trans
    ((Equiv.sumProdDistrib _ _ _).trans
      ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)))

/-- The renumbering that distributes a product of index sets over a sum in the second factor. -/
def distribRight (c a b : ℕ) : Fin (c * (a + b)) ≃ Fin (c * a + c * b) :=
  finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr finSumFinEquiv.symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans
      ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)))

/-- Renumbering by `distribLeft` makes a Kronecker product with a block diagonal left factor
block diagonal. -/
theorem reindex_kronecker_fromBlocks_left {A : Type*} [MulZeroClass A] {a b c : ℕ}
    (M : Matrix (Fin a) (Fin a) A) (M' : Matrix (Fin b) (Fin b) A) (N : Matrix (Fin c) (Fin c) A) :
    reindex (distribLeft a b c) (distribLeft a b c) (reindex finProdFinEquiv finProdFinEquiv
        ((reindex finSumFinEquiv finSumFinEquiv (fromBlocks M 0 0 M')) ⊗ₖ N)) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks
        (reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N)) 0 0
        (reindex finProdFinEquiv finProdFinEquiv (M' ⊗ₖ N))) := by
  ext x y
  obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective x <;>
  obtain ⟨y | y, rfl⟩ := finSumFinEquiv.surjective y <;>
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := finProdFinEquiv.surjective x <;>
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := finProdFinEquiv.surjective y <;>
  simp only [distribLeft, reindex_apply, submatrix_apply, Equiv.symm_trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply,
    Equiv.symm_symm, id_eq, kroneckerMap_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul]

/-- Renumbering by `distribRight` makes a Kronecker product with a block diagonal right factor
block diagonal. -/
theorem reindex_kronecker_fromBlocks_right {A : Type*} [MulZeroClass A] {a b c : ℕ}
    (N : Matrix (Fin c) (Fin c) A) (M : Matrix (Fin a) (Fin a) A) (M' : Matrix (Fin b) (Fin b) A) :
    reindex (distribRight c a b) (distribRight c a b) (reindex finProdFinEquiv finProdFinEquiv
        (N ⊗ₖ reindex finSumFinEquiv finSumFinEquiv (fromBlocks M 0 0 M'))) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks
        (reindex finProdFinEquiv finProdFinEquiv (N ⊗ₖ M)) 0 0
        (reindex finProdFinEquiv finProdFinEquiv (N ⊗ₖ M'))) := by
  ext x y
  obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective x <;>
  obtain ⟨y | y, rfl⟩ := finSumFinEquiv.surjective y <;>
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := finProdFinEquiv.surjective x <;>
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := finProdFinEquiv.surjective y <;>
  simp only [distribRight, reindex_apply, submatrix_apply, Equiv.symm_trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.prodSumDistrib_symm_apply_left, Equiv.prodSumDistrib_symm_apply_right,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply,
    Equiv.symm_symm, id_eq, kroneckerMap_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero]

/-- The product distributes over direct sums in the first factor. -/
theorem prod_sum_left (P P' : EquivariantIdempotent α) (Q : EquivariantIdempotent β) :
    (i.prod (P.sum P') Q).Equivalent ((i.prod P Q).sum (i.prod P' Q)) :=
  EquivariantIdempotent.equivalent_of_reindex (distribLeft P.rank P'.rank Q.rank)
    ((reindex_kronecker_fromBlocks_left (P.matrix.map i.left) (P'.matrix.map i.left)
      (Q.matrix.map i.right)).symm.trans (by
        simp [prod, kron, EquivariantIdempotent.sum, ← submatrix_map, fromBlocks_map]
        rfl))
    fun g => (reindex_kronecker_fromBlocks_left (P.rep g) (P'.rep g) (Q.rep g)).symm

/-- The product distributes over direct sums in the second factor. -/
theorem prod_sum_right (P : EquivariantIdempotent α) (Q Q' : EquivariantIdempotent β) :
    (i.prod P (Q.sum Q')).Equivalent ((i.prod P Q).sum (i.prod P Q')) :=
  EquivariantIdempotent.equivalent_of_reindex (distribRight P.rank Q.rank Q'.rank)
    ((reindex_kronecker_fromBlocks_right (P.matrix.map i.left) (Q.matrix.map i.right)
      (Q'.matrix.map i.right)).symm.trans (by
        simp [prod, kron, EquivariantIdempotent.sum, ← submatrix_map, fromBlocks_map]
        rfl))
    fun g => (reindex_kronecker_fromBlocks_right (P.rep g) (Q.rep g) (Q'.rep g)).symm

/-- An equivariant idempotent is equivalent to itself. -/
theorem equivalent_self {R : Type*} [Semiring R] [Algebra ℂ R] {α : G →* (R →ₐ[ℂ] R)}
    (P : EquivariantIdempotent α) : P.Equivalent P :=
  EquivariantIdempotent.equivalent_of_reindex (Equiv.refl _) rfl fun _ => rfl

end CommutingMaps

namespace equivariantK0

open CommutingMaps

/-- The **product** `K_0^G(R) × K_0^G(S) → K_0^G(D)` of two equivariant algebra maps to `D` with
commuting images: on classes, the class of the Kronecker product of the images of the idempotent
matrices, with the tensor product of the representations.

See more: standard textbooks
Convention: the product is that of modules, `eR^m` and `fS^n` giving `(e ⊗ f) D^(mn)`, the pairs of indices numbered by `finProdFinEquiv`. -/
def cross (i : CommutingMaps α β δ) :
    equivariantK0 α →+ equivariantK0 β →+ equivariantK0 δ :=
  lift (fun P => lift (fun Q => of (i.prod P Q))
      (fun _ _ h => of_eq_of_equivalent (i.prod_equivalent (equivalent_self P) h))
      (fun Q Q' => by rw [← of_sum]; exact of_eq_of_equivalent (i.prod_sum_right P Q Q')))
    (fun P P' h => by
      refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun Q => ?_)
      exact of_eq_of_equivalent (i.prod_equivalent h (equivalent_self Q)))
    (fun P P' => by
      refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun Q => ?_)
      exact (of_eq_of_equivalent (i.prod_sum_left P P' Q)).trans (of_sum _ _))

end equivariantK0

end KTheory
