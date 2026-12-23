/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Monomial

/-!
# Tangent vectors of a group as matrices

A representation of a split reductive group takes tangent vectors at the unit to matrices. The
adjoint action is conjugation, and root vectors raise weights by their root.

## Main definitions

* `HopfAlgebra.WeightRep.tangentMat`: the matrix of a tangent vector.

## Main results

* `HopfAlgebra.WeightRep.tangentMat_tangentAdjoint`: the adjoint action is conjugation.
* `HopfAlgebra.WeightRep.exists_tangentMat_eq_commutator`: the matrices of tangent vectors are
  closed under commutators.
* `HopfAlgebra.WeightRep.exists_sum_rootTangent_eq`: the part of a tangent vector that moves a
  coweight is a combination of root vectors.
-/

noncomputable section

open TrivSqZeroExt

universe u

/-- The coefficient of `ε` of a product of matrices over the dual numbers. -/
theorem Matrix.map_snd_mul {R m : Type*} [CommRing R] [Fintype m]
    (A B : Matrix m m (DualNumber R)) :
    (A * B).map snd = A.map fst * B.map snd + A.map snd * B.map fst := by
  ext i j
  simp [Matrix.mul_apply, snd_sum, Finset.sum_add_distrib, mul_comm]

/-- The value at `ε = 0` of a product of matrices over the dual numbers. -/
theorem Matrix.map_fst_mul {R m : Type*} [CommRing R] [Fintype m]
    (A B : Matrix m m (DualNumber R)) :
    (A * B).map fst = A.map fst * B.map fst := by
  ext i j
  simp [Matrix.mul_apply, fst_sum]

namespace HopfAlgebra

/-- A linear map of the values takes tangent vectors to tangent vectors. -/
theorem comp_mem_tangentSpace {k H R S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₗ[k] S)
    (v : tangentSpace k H R) : φ ∘ₗ (v : H →ₗ[k] R) ∈ tangentSpace k H S := fun a b ↦ by
  have h := congrArg φ (v.2 a b)
  rwa [map_add, ← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def, map_smul, map_smul,
    Algebra.smul_def, Algebra.smul_def, Algebra.commutes (Coalgebra.counit b)] at h

namespace WeightRep

section

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)
  {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The matrix of a tangent vector in a representation. -/
def tangentMat : tangentSpace k H R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun v := Matrix.of fun i j ↦ (v : H →ₗ[k] R) (V.c i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The entries of the matrix of a tangent vector. -/
theorem tangentMat_apply (v : tangentSpace k H R) (i j : Fin n) :
    V.tangentMat v i j = (v : H →ₗ[k] R) (V.c i j) := rfl

/-- The matrix of a tangent vector is natural. -/
theorem tangentMat_baseChange (φ : R →ₐ[k] S) (v : tangentSpace k H R) :
    V.tangentMat (tangentBaseChange φ v) = (V.tangentMat v).map φ := rfl

/-- The matrix of the point of a tangent vector, at `ε = 0`. -/
theorem map_fst_mat_tangentPoint (v : tangentSpace k H R) :
    (V.mat (tangentPoint v)).map fst = 1 := by
  ext i j
  refine (fst_tangentAlgHom v (V.c i j)).trans ?_
  rw [V.isComatrix.2, Matrix.one_apply]
  split_ifs <;> simp

/-- The matrix of the point of a tangent vector, at `ε`. -/
theorem map_snd_mat_tangentPoint (v : tangentSpace k H R) :
    (V.mat (tangentPoint v)).map snd = V.tangentMat v := by
  ext i j
  exact snd_tangentAlgHom v (V.c i j)

/-- The adjoint action is conjugation of matrices. -/
theorem tangentMat_tangentAdjoint (g : Points k H R) (v : tangentSpace k H R) :
    V.tangentMat (tangentAdjoint g v) = V.mat g * V.tangentMat v * V.mat g⁻¹ := by
  have h (g : Points k H R) : (V.mat (pointsMap k H (inlAlgHom k R) g)).map fst = V.mat g ∧
      (V.mat (pointsMap k H (inlAlgHom k R) g)).map snd = 0 := ⟨rfl, rfl⟩
  rw [← map_snd_mat_tangentPoint, tangentPoint_tangentAdjoint, mat_mul, mat_mul, ← map_inv,
    Matrix.map_snd_mul, Matrix.map_snd_mul, (h _).1, (h _).2, (h _).1, (h _).2,
    map_snd_mat_tangentPoint, mul_zero, zero_add, zero_mul, add_zero]

/-- The commutator of the matrices of two tangent vectors is the matrix of a tangent vector. -/
theorem exists_tangentMat_eq_commutator (v w : tangentSpace k H R) :
    ∃ u, V.tangentMat u = V.tangentMat v * V.tangentMat w - V.tangentMat w * V.tangentMat v := by
  refine ⟨⟨_, comp_mem_tangentSpace ((TrivSqZeroExt.sndHom R R).restrictScalars k)
    (tangentAdjoint (tangentPoint v) (tangentBaseChange (inlAlgHom k R) w))⟩, ?_⟩
  have h := congrArg (fun A ↦ A.map snd)
    (V.tangentMat_tangentAdjoint (tangentPoint v) (tangentBaseChange (inlAlgHom k R) w))
  refine h.trans ?_
  have h1 := congrArg (fun A ↦ A.map fst) (V.mat_mul_inv (tangentPoint v))
  have h2 := congrArg (fun A ↦ A.map snd) (V.mat_mul_inv (tangentPoint v))
  simp only [Matrix.map_fst_mul, Matrix.map_snd_mul, map_fst_mat_tangentPoint,
    map_snd_mat_tangentPoint, one_mul] at h1 h2 ⊢
  have h3 : (V.tangentMat (tangentBaseChange (inlAlgHom k R) w)).map fst = V.tangentMat w := rfl
  have h4 : (V.tangentMat (tangentBaseChange (inlAlgHom k R) w)).map snd = 0 := rfl
  rw [Matrix.map_one _ fst_zero fst_one] at h1
  rw [h1, mul_one, show (1 : Matrix (Fin n) (Fin n) (DualNumber R)).map snd = 0 by
    ext i j; simp [Matrix.one_apply, apply_ite snd]] at h2
  rw [h3, h4, h1, mul_one, zero_add, eq_neg_of_add_eq_zero_left h2, mul_neg, neg_add_eq_sub]

/-- A tangent vector is determined by its matrix. -/
theorem tangentMat_injective : Function.Injective (V.tangentMat (R := R)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (LinearMap.ext fun a ↦ ?_)
  have hc : ∀ i j, (v : H →ₗ[k] R) (V.c i j) = 0 := fun i j ↦ congrFun (congrFun hv i) j
  have ha : a ∈ Algebra.adjoin k ((Set.range fun p : Fin n × Fin n => V.c p.1 p.2) ∪
      Set.range fun p : Fin n × Fin n => HopfAlgebra.antipode k (V.c p.1 p.2)) := by
    rw [V.adjoin_eq_top]
    trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · exact hc i j
    · have h := congrArg (v : H →ₗ[k] R) (V.isComatrix.sum_mul_antipode i j)
      simp only [map_sum, v.2 _ _, hc, V.isComatrix.2, zero_mul, add_zero] at h
      rw [Finset.sum_eq_single i (fun x _ hx ↦ by rw [if_neg hx.symm, map_zero, zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), if_pos rfl, map_one, one_mul] at h
      refine h.trans ?_
      split_ifs
      · exact tangentSpace_apply_one v
      · exact map_zero _
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, tangentSpace_apply_one]
  | add a b _ _ ha hb => rw [map_add, ha, hb, map_add]
  | mul a b _ _ ha hb => rw [v.2 a b, ha, hb]; simp

end

section Roots

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  {R : Type u} [CommRing R] [Algebra k R]

/-- The matrix of a tangent vector of the torus. -/
theorem tangentMat_torusTangent (s : X →+ R) :
    V.tangentMat (torusTangent D.torus s) = Matrix.diagonal fun i ↦ s (V.χ i) := by
  rw [← map_snd_mat_tangentPoint, tangentPoint_torusTangent]
  refine (congrArg (fun A ↦ A.map snd) (V.mat_tor (dualCharacter s))).trans ?_
  rw [Matrix.diagonal_map snd_zero]
  simp

/-- The entries of a root vector raise the weight by the root. -/
theorem sub_eq_root_of_tangentMat_ne_zero [NeZero (2 : k)] {i : ι} {p q : Fin n}
    (h : V.tangentMat ((D.isRootHom i).rootTangent R) p q ≠ 0) :
    V.χ p - V.χ q = D.P.root i := by
  obtain ⟨P, hP, hw, -⟩ := V.exists_mat_x i p q
  rw [← map_snd_mat_tangentPoint, IsRootHom.tangentPoint_rootTangent] at h
  have h1 := hP (DualNumber R) DualNumber.eps
  have h2 := Polynomial.aeval_add_of_sq_eq_zero P 0 (DualNumber.eps : DualNumber R)
    (by rw [pow_two, DualNumber.eps_mul_eps])
  rw [zero_add] at h2
  have h3 : P.coeff 1 ≠ 0 := fun h0 ↦ h (by
    rw [Matrix.map_apply]
    refine (congrArg snd (h1.trans h2)).trans ?_
    rw [← Polynomial.coeff_zero_eq_aeval_zero', ← Polynomial.coeff_zero_eq_aeval_zero',
      Polynomial.coeff_derivative, zero_add, h0]
    simp [TrivSqZeroExt.algebraMap_eq_inl'])
  simpa using hw 1 h3

/-- A tangent vector is the sum of one of the torus and of root vectors. -/
theorem exists_eq_torusTangent_add_sum (u : tangentSpace k H R) [Fintype ι] :
    ∃ (s : X →+ R) (a : ι → R),
      u = torusTangent D.torus s + ∑ i, a i • (D.isRootHom i).rootTangent R := by
  obtain ⟨⟨s, a⟩, rfl⟩ := (bigCellTangent_bijective (R := R) D.isRootHom D.lneg_nodup D.lpos_nodup
    D.mem_lneg_iff D.cell).2 u
  exact ⟨s, a, bigCellTangent_apply _ s a⟩

variable [NeZero (2 : k)]

/-- The part of a tangent vector that moves a coweight `l` is a combination of root vectors. -/
theorem exists_sum_rootTangent_eq [Fintype ι] (l : Y) (u : tangentSpace k H R) :
    ∃ a : ι → R, (∀ i, D.P.root' i l = 0 → a i = 0) ∧
      ∀ p q, V.tangentMat (∑ i, a i • (D.isRootHom i).rootTangent R) p q =
        if V.exps l p = V.exps l q then 0 else V.tangentMat u p q := by
  classical
  obtain ⟨s, a, rfl⟩ := exists_eq_torusTangent_add_sum (D := D) u
  have hE (i : ι) (p q : Fin n) (h : D.P.root' i l ≠ V.exps l p - V.exps l q) :
      V.tangentMat ((D.isRootHom i).rootTangent R) p q = 0 := by
    by_contra h0
    refine h ?_
    rw [exps, exps, ← LinearMap.sub_apply, ← map_sub, V.sub_eq_root_of_tangentMat_ne_zero h0]
  refine ⟨fun i ↦ if D.P.root' i l = 0 then 0 else a i, fun i hi ↦ if_pos hi, fun p q ↦ ?_⟩
  simp only [map_add, map_sum, map_smul, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    tangentMat_torusTangent, smul_eq_mul]
  split_ifs with hpq
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi
    · exact zero_mul _
    · rw [hE i p q (by rwa [hpq, sub_self]), mul_zero]
  · rw [Matrix.diagonal_apply_ne _ (fun h ↦ hpq (by rw [h])), zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [hE i p q (fun h ↦ hpq (sub_eq_zero.1 (h.symm.trans hi))), mul_zero, mul_zero]
    · rfl

end Roots

end WeightRep

end HopfAlgebra
