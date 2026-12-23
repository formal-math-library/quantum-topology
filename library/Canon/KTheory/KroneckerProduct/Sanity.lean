/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.KroneckerProduct
import Canon.Lemmas.KTheory.Banach.Tensor
import Canon.Lemmas.KTheory.EquivariantTrace
import Canon.Lemmas.FurtherNotions.TwistedPairing.CrossAssoc

/-!
# Tests for `Canon.KTheory.KroneckerProduct`

The product is the one of `KTheory.k0Product`; it is symmetric and associative, the class of the
free module of rank one is a unit, and in the representation ring the characters multiply.  For the
tensor product of the algebras it is the external product, from which all others come.  The values
are those of the representation ring of the group of order two.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace KTheory.KroneckerProductSanity

open equivariantK0 (cross lift_of of_eq_of_equivalent character)

variable {G R S D : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R] [Semiring S]
  [Algebra ℂ S] [Semiring D] [Algebra ℂ D] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}
  {δ : G →* (D →ₐ[ℂ] D)} (i : CommutingMaps α β δ)

/-- An index of a rank times one is a pair with second entry `0`. -/
theorem finProdFinEquiv_symm_finCongr {m : ℕ} (a : Fin m) :
    finProdFinEquiv.symm ((finCongr (mul_one m)).symm a) = (a, (0 : Fin 1)) :=
  Prod.ext (Fin.ext (Nat.div_one a.1)) (Subsingleton.elim _ _)

omit [TopologicalSpace G] in
/-- The two maps are a commuting pair. -/
theorem isCommutingPair : IsCommutingPair α β δ i.left i.right :=
  ⟨i.commute, i.left_comm, i.right_comm⟩

/-- The value on classes. -/
theorem cross_of_of (P : EquivariantIdempotent α) (Q : EquivariantIdempotent β) :
    cross i (equivariantK0.of P) (equivariantK0.of Q) = equivariantK0.of (i.prod P Q) := by
  refine (DFunLike.congr_fun (lift_of _ _ _ P) (equivariantK0.of Q)).trans ?_
  exact lift_of _ _ _ Q

/-- The product is `KTheory.k0Product` of the commuting pair. -/
theorem cross_eq_k0Product (x : equivariantK0 α) (y : equivariantK0 β) :
    cross i x y = k0Product (isCommutingPair i) x y := by
  revert y
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := cross i x)
    (ψ := k0Product (isCommutingPair i) x) fun Q => ?_)
  revert x
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := (cross i).flip (equivariantK0.of Q))
    (ψ := (k0Product (isCommutingPair i)).flip (equivariantK0.of Q)) fun P => ?_)
  simp only [AddMonoidHom.flip_apply, cross_of_of, k0Product_of, tensorClass]
  rw [← idemClass_matrix]
  refine idemClass_congr _ _ _ _ _ _ ?_
  exact (idemEquiv_submatrix finProdFinEquiv.symm
    (isIdempotentElem_tensorMatrix (isCommutingPair i) P.isIdempotentElem Q.isIdempotentElem)
    (Intertwines.tensor (isCommutingPair i) P.equivariant Q.equivariant)).symm

/-- Exchanging the two maps exchanges the factors. -/
theorem cross_comm (x : equivariantK0 α) (y : equivariantK0 β) :
    cross (⟨i.right, i.left, i.right_comm, i.left_comm, fun s r => (i.commute r s).symm⟩ :
      CommutingMaps β α δ) y x = cross i x y := by
  rw [cross_eq_k0Product, cross_eq_k0Product, k0Product_comm]

/-- The product is associative: three algebras map to a fourth with commuting images, the first two
through `S` and the last two through `T`. -/
theorem cross_assoc {A B C S T : Type*} [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B]
    [Semiring C] [Algebra ℂ C] [Semiring S] [Algebra ℂ S] [Semiring T] [Algebra ℂ T]
    {σA : G →* (A →ₐ[ℂ] A)} {σB : G →* (B →ₐ[ℂ] B)} {σC : G →* (C →ₐ[ℂ] C)}
    {σS : G →* (S →ₐ[ℂ] S)} {σT : G →* (T →ₐ[ℂ] T)} (i : CommutingMaps σA σB σS)
    (j : CommutingMaps σS σC δ) (k : CommutingMaps σB σC σT) (l : CommutingMaps σA σT δ)
    (ha : ∀ a, j.left (i.left a) = l.left a) (hb : ∀ b, j.left (i.right b) = l.right (k.left b))
    (hc : ∀ c, l.right (k.right c) = j.right c) (x : equivariantK0 σA) (y : equivariantK0 σB)
    (z : equivariantK0 σC) : cross j (cross i x y) z = cross l x (cross k y z) :=
  FurtherNotions.TwistedPairing.cross_assoc i j k l ha hb hc x y z

/-- The class of the free module of rank one is a unit. -/
theorem cross_one (x : equivariantK0 α) :
    cross i x (equivariantK0.of (EquivariantIdempotent.ofRep β (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
      continuous_const)) = equivariantK0.map i.left i.left_comm x := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := (cross i).flip (equivariantK0.of
    (EquivariantIdempotent.ofRep β (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const)))
    (ψ := equivariantK0.map i.left i.left_comm) fun P => ?_) x
  simp only [AddMonoidHom.flip_apply, cross_of_of, equivariantK0.map, lift_of]
  refine of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex
    (finCongr (mul_one P.rank)) ?_ fun g => ?_)
  · refine Matrix.ext fun (a : Fin P.rank) (b : Fin P.rank) => ?_
    change i.left (P.matrix a b) = ((P.matrix.map i.left) ⊗ₖ
      (((1 : Matrix (Fin 1) (Fin 1) S)).map i.right))
      (finProdFinEquiv.symm ((finCongr (mul_one P.rank)).symm a))
      (finProdFinEquiv.symm ((finCongr (mul_one P.rank)).symm b))
    rw [finProdFinEquiv_symm_finCongr, finProdFinEquiv_symm_finCongr]
    simp
  · refine Matrix.ext fun (a : Fin P.rank) (b : Fin P.rank) => ?_
    change P.rep g a b = (P.rep g ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (finProdFinEquiv.symm ((finCongr (mul_one P.rank)).symm a))
      (finProdFinEquiv.symm ((finCongr (mul_one P.rank)).symm b))
    rw [finProdFinEquiv_symm_finCongr, finProdFinEquiv_symm_finCongr]
    simp

/-- Value. In the representation ring, the case of `ℂ` with the trivial action, characters
multiply. -/
theorem character_cross (i : CommutingMaps (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (1 : G →* (ℂ →ₐ[ℂ] ℂ))
    (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (g : G) (x y : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    character g (cross i x y) = character g x * character g y := by
  revert x
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (character g).comp ((cross i).flip y))
    (ψ := (AddMonoidHom.mulRight (character g y)).comp (character g)) fun P => ?_)
  revert y
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (character g).comp (cross i (equivariantK0.of P)))
    (ψ := (AddMonoidHom.mulLeft (character g (equivariantK0.of P))).comp (character g))
    fun Q => ?_)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, cross_of_of,
    equivariantK0.character_of]
  change Matrix.trace (reindex finProdFinEquiv finProdFinEquiv (P.rep g ⊗ₖ Q.rep g) *
    reindex finProdFinEquiv finProdFinEquiv (P.matrix.map i.left ⊗ₖ Q.matrix.map i.right)) = _
  rw [Subsingleton.elim i.left (AlgHom.id ℂ ℂ), Subsingleton.elim i.right (AlgHom.id ℂ ℂ),
    reindex_apply, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, ← trace_kronecker]
  exact Equiv.sum_comp finProdFinEquiv.symm
    fun p => ((P.rep g * P.matrix) ⊗ₖ (Q.rep g * Q.matrix)) p p

/-- The product of `ℂ` with itself, for the trivial action. -/
def scalarMaps : CommutingMaps (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (1 : G →* (ℂ →ₐ[ℂ] ℂ))
    (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
  ⟨AlgHom.id ℂ ℂ, AlgHom.id ℂ ℂ, fun _ _ => rfl, fun _ _ => rfl, fun r s => Commute.all r s⟩

/-- Value. The square of the trivial representation is not zero. -/
theorem cross_one_one_ne_zero :
    cross (scalarMaps (G := G))
      (equivariantK0.of (EquivariantIdempotent.ofRep (n := 1) 1 1 continuous_const))
      (equivariantK0.of (EquivariantIdempotent.ofRep (n := 1) 1 1 continuous_const)) ≠ 0 := by
  intro h
  have h' := congrArg (character (1 : G)) h
  rw [character_cross, map_zero, mul_self_eq_zero] at h'
  have h1 := (equivariantK0.character_of_ofRep (G := G) 1 1 continuous_const).symm.trans h'
  simp at h1

omit [TopologicalSpace G] in
/-- Example. The scalars and the identity of the `2 × 2` matrices commute, though the matrices do
not commute among themselves. -/
theorem exists_commutingMaps_scalar :
    ∃ i : CommutingMaps (1 : G →* (ℂ →ₐ[ℂ] ℂ))
      (1 : G →* (Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) 1,
      i.right = AlgHom.id ℂ _ :=
  ⟨⟨Algebra.ofId ℂ _, AlgHom.id ℂ _, fun _ _ => rfl, fun _ _ => rfl,
    fun r s => Algebra.commutes r s⟩, rfl⟩

omit [TopologicalSpace G] in
/-- Non-example. The identity of the `2 × 2` matrices does not commute with itself. -/
theorem not_exists_commutingMaps_id :
    ¬ ∃ i : CommutingMaps (1 : G →* (Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
      1 1, i.left = AlgHom.id ℂ _ ∧ i.right = AlgHom.id ℂ _ := by
  rintro ⟨i, hl, hr⟩
  have h := i.commute (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  rw [hl, hr] at h
  have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h.eq
  simp at h'

section Tensor

open TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

omit [TopologicalSpace G]

/-- The action on both factors of a tensor product. -/
def tensorAction (α : G →* (R →ₐ[ℂ] R)) (β : G →* (S →ₐ[ℂ] S)) :
    G →* (R ⊗[ℂ] S →ₐ[ℂ] R ⊗[ℂ] S) where
  toFun g := Algebra.TensorProduct.map (α g) (β g)
  map_one' := by rw [map_one, map_one]; exact Algebra.TensorProduct.map_id
  map_mul' g h := by rw [map_mul, map_mul]; exact Algebra.TensorProduct.map_comp _ _ _ _

/-- The maps of two algebras to their tensor product. -/
def tensorMaps (α : G →* (R →ₐ[ℂ] R)) (β : G →* (S →ₐ[ℂ] S)) :
    CommutingMaps α β (tensorAction α β) where
  left := includeLeft
  right := includeRight
  left_comm g r := by simp [tensorAction]
  right_comm g s := by simp [tensorAction]
  commute r s := by simp [Commute, SemiconjBy]

variable [TopologicalSpace G]

/-- Value: the external product. The tensor product of an `R`-module and an `S`-module, with the
action on both factors, is a module over `R ⊗ S`. -/
theorem exists_cross_tensorMaps (P : EquivariantIdempotent α) (Q : EquivariantIdempotent β) :
    ∃ (T : EquivariantIdempotent (tensorAction α β)) (e : Fin P.rank × Fin Q.rank ≃ Fin T.rank),
      cross (tensorMaps α β) (equivariantK0.of P) (equivariantK0.of Q) = equivariantK0.of T ∧
      (∀ a b, T.matrix (e a) (e b) = P.matrix a.1 b.1 ⊗ₜ Q.matrix a.2 b.2) ∧
      ∀ g a b, T.rep g (e a) (e b) = P.rep g a.1 b.1 * Q.rep g a.2 b.2 := by
  refine ⟨(tensorMaps α β).prod P Q, finProdFinEquiv, cross_of_of _ P Q, fun a b => ?_,
    fun g a b => ?_⟩
  · refine (congrArg₂ (kroneckerMap (· * ·) (P.matrix.map (tensorMaps α β).left)
      (Q.matrix.map (tensorMaps α β).right)) (finProdFinEquiv.symm_apply_apply a)
      (finProdFinEquiv.symm_apply_apply b)).trans ?_
    simp [tensorMaps]
  · exact congrArg₂ ((P.rep g ⊗ₖ Q.rep g) · ·) (finProdFinEquiv.symm_apply_apply a)
      (finProdFinEquiv.symm_apply_apply b)

/-- Every product is the external one, followed by the map `R ⊗ S → D`. -/
theorem cross_eq_map_tensorMaps (x : equivariantK0 α) (y : equivariantK0 β) :
    cross i x y = equivariantK0.map (Algebra.TensorProduct.lift i.left i.right i.commute)
      (fun g z => by
        refine DFunLike.congr_fun (f := (Algebra.TensorProduct.lift i.left i.right i.commute).comp
          (tensorAction α β g)) (g := (δ g).comp
          (Algebra.TensorProduct.lift i.left i.right i.commute)) ?_ z
        ext r
        · simp [tensorAction, i.left_comm]
        · simp [tensorAction, i.right_comm]) (cross (tensorMaps α β) x y) := by
  revert y
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := cross i x) (ψ := (equivariantK0.map _
    _).comp (cross (tensorMaps α β) x)) fun Q => ?_)
  revert x
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := (cross i).flip (equivariantK0.of Q))
    (ψ := (equivariantK0.map _ _).comp ((cross (tensorMaps α β)).flip (equivariantK0.of Q)))
    fun P => ?_)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, cross_of_of, equivariantK0.map,
    lift_of]
  refine of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex (Equiv.refl _) ?_
    fun g => rfl)
  refine Matrix.ext fun a b => ?_
  refine (map_mul (Algebra.TensorProduct.lift i.left i.right i.commute) _ _).trans ?_
  exact congrArg₂ (· * ·) (by simp [tensorMaps]; rfl) (by simp [tensorMaps]; rfl)

end Tensor

/-- The class of a representation of the group of order two. -/
def repClass {n : ℕ} (ρ : ℤˣ →* Matrix (Fin n) (Fin n) ℂ) :
    equivariantK0 (1 : ℤˣ →* (ℂ →ₐ[ℂ] ℂ)) :=
  equivariantK0.of (.ofRep 1 ρ continuous_of_discreteTopology)

/-- The product of two representations is their tensor product. -/
theorem cross_repClass {m n : ℕ} (ρ : ℤˣ →* Matrix (Fin m) (Fin m) ℂ)
    (σ : ℤˣ →* Matrix (Fin n) (Fin n) ℂ) :
    cross scalarMaps (repClass ρ) (repClass σ) = repClass (CommutingMaps.prodRep ρ σ) := by
  refine (cross_of_of _ _ _).trans (of_eq_of_equivalent
    (EquivariantIdempotent.equivalent_of_reindex (Equiv.refl _) ?_ fun g => rfl))
  change 1 = reindex finProdFinEquiv finProdFinEquiv (((1 : Matrix (Fin m) (Fin m) ℂ).map id) ⊗ₖ
    ((1 : Matrix (Fin n) (Fin n) ℂ).map id))
  rw [Matrix.map_id, Matrix.map_id, one_kronecker_one, reindex_apply, submatrix_one_equiv]

/-- The sign representation. -/
def signRep : ℤˣ →* Matrix (Fin 1) (Fin 1) ℂ :=
  ((scalar (Fin 1)).comp (Int.castRingHom ℂ)).toMonoidHom.comp (Units.coeHom ℤ)

/-- Value. The sign representation is not trivial, but its square is. -/
theorem cross_signRep : cross scalarMaps (repClass signRep) (repClass signRep) =
    repClass (n := 1) 1 ∧ repClass signRep ≠ repClass (n := 1) 1 := by
  constructor
  · refine (cross_repClass _ _).trans (congrArg (repClass (n := 1)) (MonoidHom.ext fun g => ?_))
    refine Matrix.ext fun a b => ?_
    rw [Subsingleton.elim (α := Fin 1) a 0, Subsingleton.elim (α := Fin 1) b 0]
    change signRep g 0 0 * signRep g 0 0 = _
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp [signRep]
  · intro h
    have h' := congrArg (character (-1 : ℤˣ)) h
    rw [repClass, repClass, equivariantK0.character_of_ofRep,
      equivariantK0.character_of_ofRep] at h'
    norm_num [signRep] at h'

/-- The permutation matrices of size two. -/
def swapMatrix : ℤˣ →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun u := if u = 1 then 1 else !![0, 1; 1, 0]
  map_one' := if_pos rfl
  map_mul' := by decide

/-- The regular representation. -/
def swapRep : ℤˣ →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp swapMatrix

/-- The pairs of two elements, numbered along the two orbits. -/
def orbitEquiv : Fin (2 * 2) ≃ Fin (2 + 2) where
  toFun := ![0, 2, 3, 1]
  invFun := ![0, 3, 1, 2]
  left_inv := by decide
  right_inv := by decide

/-- Along the orbits the products of the permutation matrices are block diagonal. -/
theorem fromBlocks_swapMatrix : ∀ u : ℤˣ,
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks (swapMatrix u) 0 0 (swapMatrix u)) =
      reindex orbitEquiv orbitEquiv
        (reindex finProdFinEquiv finProdFinEquiv (swapMatrix u ⊗ₖ swapMatrix u)) := by
  decide

/-- Value. The square of the regular representation is twice the regular representation. -/
theorem cross_swapRep : cross scalarMaps (repClass swapRep) (repClass swapRep) =
    repClass swapRep + repClass swapRep := by
  refine (cross_repClass _ _).trans ((of_eq_of_equivalent ?_).trans (equivariantK0.of_sum _ _))
  refine EquivariantIdempotent.equivalent_of_reindex orbitEquiv ?_ fun g => ?_
  · exact (congrArg (reindex finSumFinEquiv finSumFinEquiv) (fromBlocks_one (l := Fin 2)
      (m := Fin 2))).trans ((submatrix_one_equiv _).trans (submatrix_one_equiv _).symm)
  · have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (fromBlocks_swapMatrix g)
    simp only [reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero _)] at h
    exact h.trans (Matrix.ext fun a b => Int.cast_mul _ _)

end KTheory.KroneckerProductSanity

end
