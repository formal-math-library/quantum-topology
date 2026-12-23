/-
Matrices of changes of dual bases of the residual fields.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Matrices of changes of dual bases

A change of the dual bases of the residual fields has one matrix for each of the two kinds of
coordinates. Matrices of successive changes are multiplied, and the two are contragredient.

* `BVBFV.ResidualBases.matrix`: the matrices.
* `BVBFV.ResidualBases.sheared`: dual bases that differ from given ones by a shear.
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' gf'' : GaugeFixing P}

/-- The matrix of a change of dual bases: `χ_j = ∑ A_{jk} χ'_k` and `χ^j = ∑ B_{jk} χ'^k`. -/
def ResidualBases.matrix (c : ResidualBases gf) (c' : ResidualBases gf') (inA : Bool)
    (p : Fin (n + 2)) (j : Fin (c.rank p)) (k : Fin (c'.rank p)) : ℝ :=
  bif inA then (c'.basisA p).repr (c.basisA p j) k else (c'.basisB p).repr (c.basisB p j) k

variable {c : ResidualBases gf} {c' : ResidualBases gf'} {c'' : ResidualBases gf''}

/-- The matrices of successive changes are multiplied. -/
theorem ResidualBases.sum_matrix_mul_matrix (inA : Bool) (p : Fin (n + 2)) (j : Fin (c.rank p))
    (m : Fin (c''.rank p)) :
    ∑ k, c.matrix c' inA p j k * c'.matrix c'' inA p k m = c.matrix c'' inA p j m := by
  cases inA
  · have h := congrArg (fun x => (c''.basisB p).repr x m) ((c'.basisB p).sum_repr (c.basisB p j))
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at h
    exact h
  · have h := congrArg (fun x => (c''.basisA p).repr x m) ((c'.basisA p).sum_repr (c.basisA p j))
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at h
    exact h

/-- The two matrices of a change are contragredient. -/
theorem ResidualBases.matrix_false (p : Fin (n + 2)) (j : Fin (c.rank p)) (m : Fin (c'.rank p)) :
    c.matrix c' false p j m = c'.matrix c true p m j := by
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing p (n + 1 - p)
  have hc : ∀ i j, Φ (c.basisB p i) (c.basisA p j) = if i = j then 1 else 0 := fun i j => by
    rw [← c.duality, ← hΦ, gf.classA_repA, gf.classB_repB]
  have hc' : ∀ i j, Φ (c'.basisB p i) (c'.basisA p j) = if i = j then 1 else 0 := fun i j => by
    rw [← c'.duality, ← hΦ, gf'.classA_repA, gf'.classB_repB]
  have h1 := congrArg (fun x => Φ x (c'.basisA p m)) ((c'.basisB p).sum_repr (c.basisB p j))
  have h2 := congrArg (fun x => Φ (c.basisB p j) x) ((c.basisA p).sum_repr (c'.basisA p m))
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hc, hc', smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h1 h2
  exact h1.trans h2.symm

/-- The canonical element of the duality does not depend on the bases. -/
theorem ResidualBases.sum_matrix_mul_matrix_true (p : Fin (n + 2)) (k m : Fin (c'.rank p)) :
    ∑ j, c.matrix c' false p j k * c.matrix c' true p j m = if k = m then 1 else 0 := by
  simp only [matrix_false, sum_matrix_mul_matrix]
  simp [matrix, Finsupp.single_apply]

/-- The dual bases with a given first basis. -/
def ResidualBases.ofBasisA (c : ResidualBases gf)
    (e : ∀ p, Basis (Fin (c.rank p)) ℝ (P.cohomologyA p)) : ResidualBases gf where
  rank := c.rank
  basisA := e
  basisB p := (e p).dualBasis.map ((c.basisB p).equiv (c.basisA p).dualBasis (Equiv.refl _)).symm
  duality p i j := by
    obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing p (n + 1 - p)
    have h : Φ = ((c.basisB p).equiv (c.basisA p).dualBasis (Equiv.refl _)).toLinearMap :=
      (c.basisB p).ext fun a => (c.basisA p).ext fun b => by
        rw [← gf.classB_repB _ (c.basisB p a), ← gf.classA_repA _ (c.basisA p b), hΦ, c.duality,
          gf.classB_repB, gf.classA_repA, LinearEquiv.coe_coe, Basis.equiv_apply,
          Basis.dualBasis_apply_self]
        simp [eq_comm]
    rw [← hΦ, gf.classA_repA, gf.classB_repB, h, Basis.map_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, Basis.dualBasis_apply_self]
    simp [eq_comm]

/-- The dual bases in which `t` times the `j`-th vector is added to the `i`-th. -/
def ResidualBases.sheared (c : ResidualBases gf) {p : Fin (n + 2)} {i j : Fin (c.rank p)}
    (h : i ≠ j) (t : ℝ) : ResidualBases gf :=
  c.ofBasisA (Function.update c.basisA p ((c.basisA p).map (LinearEquiv.transvection
    (f := (c.basisA p).coord i) (v := t • c.basisA p j) (by simp [h.symm]))))

variable {p : Fin (n + 2)} {i j : Fin (c.rank p)} (h : i ≠ j) (t : ℝ)

/-- The first basis after a shear. -/
theorem ResidualBases.basisA_sheared (a : Fin (c.rank p)) :
    (c.sheared h t).basisA p a = c.basisA p a + if a = i then t • c.basisA p j else 0 := by
  have e : (c.sheared h t).basisA p = (c.basisA p).map (LinearEquiv.transvection
      (f := (c.basisA p).coord i) (v := t • c.basisA p j) (by simp [h.symm])) :=
    Function.update_self ..
  refine (congrArg (fun b : Basis (Fin (c.rank p)) ℝ (P.cohomologyA p) => b a) e).trans ?_
  rw [Basis.map_apply, LinearEquiv.transvection.apply, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, ite_smul, one_smul, zero_smul]

/-- The matrix of a shear for the second kind of coordinates. -/
theorem ResidualBases.matrix_sheared_false (a b : Fin (c.rank p)) :
    c.matrix (c.sheared h t) false p a b =
      (if a = b then 1 else 0) + if b = i ∧ a = j then t else 0 := by
  refine (matrix_false (c' := c.sheared h t) p a b).trans ?_
  refine (congrArg (fun x => (c.basisA p).repr x a) (basisA_sheared h t b)).trans ?_
  rcases eq_or_ne b i with rfl | hb
  · simp [Finsupp.single_apply, eq_comm]
  · simp [hb, Finsupp.single_apply, eq_comm]

/-- The matrix of a shear for the first kind of coordinates. -/
theorem ResidualBases.matrix_sheared_true (a b : Fin (c.rank p)) :
    c.matrix (c.sheared h t) true p a b =
      (if a = b then 1 else 0) - if a = i ∧ b = j then t else 0 := by
  obtain ⟨B, hB⟩ : ∃ B : Basis (Fin (c.rank p)) ℝ (P.cohomologyA p),
      B = (c.sheared h t).basisA p := ⟨_, rfl⟩
  have hB' : ∀ a, B a = c.basisA p a + if a = i then t • c.basisA p j else 0 := fun a =>
    (congrArg (fun b => b a) hB).trans (basisA_sheared h t a)
  have e : c.basisA p a = B a - if a = i then t • B j else 0 := by
    rw [hB', hB', if_neg h.symm, add_zero, add_sub_cancel_right]
  refine (congrArg (fun B : Basis (Fin (c.rank p)) ℝ (P.cohomologyA p) =>
    B.repr (c.basisA p a) b) hB.symm).trans ?_
  rw [e]
  rcases eq_or_ne a i with rfl | ha
  · simp [Finsupp.single_apply, eq_comm]
  · simp [ha, Finsupp.single_apply]

end BVBFV
