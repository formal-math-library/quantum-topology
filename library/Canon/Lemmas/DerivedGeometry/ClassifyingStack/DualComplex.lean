/-
The dual of a finite-dimensional complex of comodules.
-/
import Canon.DerivedGeometry.Representation.Complex
import Canon.Lemmas.Comodule.Dual
import Mathlib.Algebra.DirectSum.Module

/-!
# Dual complexes of comodules

A complex of comodules of finite total dimension has a basis of homogeneous vectors, so it is
given by their degrees, a matrix of coefficients and the matrix of the differential.  Over a Hopf
algebra the transposed matrices, with the antipode on the coefficients and the Koszul sign on the
differential, give the dual complex: the evaluation kills the boundaries and is invariant.

## Main definitions and results

* `DerivedGeometry.ComoduleComplex.IsMatrixData`: degrees, coefficients, differential.
* `DerivedGeometry.ComoduleComplex.exists_isMatrixData`: every finite complex has such data.
* `DerivedGeometry.ComoduleComplex.IsMatrixData.dual`: the dual data.
* `DerivedGeometry.ComoduleComplex.ofMatrixData`: the complex of the data.
* `DerivedGeometry.ComoduleComplex.dualDiff_add_boundary`: the evaluation is a cycle.
-/

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H]

section Bialgebra

variable [Bialgebra k H] {d : ℕ}

/-- Degrees `e`, a matrix of coefficients `c` and a matrix `D` of a differential are those of a
complex of comodules in a basis of homogeneous vectors: the coefficients keep degrees, the
differential lowers them by one, has square zero and commutes with the coefficients. -/
structure IsMatrixData (e : Fin d → ℤ) (c : Fin d → Fin d → H) (D : Matrix (Fin d) (Fin d) k) :
    Prop where
  /-- The matrix of coefficients. -/
  comatrix : FDComod.IsComatrix (k := k) c
  /-- The coefficients keep degrees. -/
  coeff_degree : ∀ i j, c i j ≠ 0 → e i = e j
  /-- The differential lowers degrees by one. -/
  diff_degree : ∀ i j, D i j ≠ 0 → e i = e j - 1
  /-- The differential has square zero. -/
  diff_sq : D * D = 0
  /-- The differential commutes with the coefficients. -/
  diff_comm : ∀ l j, ∑ i, D i j • c l i = ∑ i, D l i • c i j

/-- The families supported in one degree. -/
def familyDegree (k : Type u) [Field k] (e : Fin d → ℤ) (n : ℤ) : Submodule k (Fin d → k) :=
  ⨅ (i : Fin d) (_ : e i ≠ n), LinearMap.ker (LinearMap.proj (R := k) i)

/-- Membership of a degree. -/
theorem mem_familyDegree {e : Fin d → ℤ} {n : ℤ} {x : Fin d → k} :
    x ∈ familyDegree k e n ↔ ∀ i, e i ≠ n → x i = 0 := by
  simp [familyDegree, Submodule.mem_iInf]

/-- A coordinate vector is in its degree. -/
theorem single_mem_familyDegree (e : Fin d → ℤ) (i : Fin d) :
    Pi.single i (1 : k) ∈ familyDegree k e (e i) :=
  mem_familyDegree.2 fun j hj => Pi.single_eq_of_ne (fun h => hj (congrArg e h)) _

/-- The degrees decompose the space of families. -/
theorem isInternal_familyDegree (e : Fin d → ℤ) : DirectSum.IsInternal (familyDegree k e) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => funext fun i => ?_
    by_cases hi : e i = n
    · have h : (⨆ (m : ℤ) (_ : m ≠ n), familyDegree k e m) ≤
          LinearMap.ker (LinearMap.proj (R := k) i) :=
        iSup₂_le fun m hm y hy => mem_familyDegree.1 hy i (hi ▸ hm.symm)
      exact h hx'
    · exact mem_familyDegree.1 hx i hi
  · refine eq_top_iff.2 fun x _ => ?_
    rw [← (Pi.basisFun k (Fin d)).sum_repr x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem (e i) ?_)
    rw [Pi.basisFun_apply]
    exact single_mem_familyDegree e i

variable {e : Fin d → ℤ} {c : Fin d → Fin d → H} {D : Matrix (Fin d) (Fin d) k}

/-- The differential on coordinate vectors. -/
theorem toLin'_single (D : Matrix (Fin d) (Fin d) k) (j : Fin d) :
    D.toLin' (Pi.single j 1) = ∑ i, D i j • Pi.single i (1 : k) := by
  funext l
  simp [Matrix.toLin'_apply, Pi.single_apply]

/-- The complex of matrix data. -/
def ofMatrixData (h : IsMatrixData e c D) : ComoduleComplex k H where
  toComod := (FDComod.ofMatrix c h.comatrix).toComod
  deg := familyDegree k e
  isInternal := isInternal_familyDegree e
  coact_mem {n x} hx := by
    change FDComod.matrixCoact c x ∈ _
    rw [← (Pi.basisFun k (Fin d)).sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : e j = n
    · rw [map_smul, Pi.basisFun_apply, FDComod.matrixCoact_single]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
      by_cases hc : c i j = 0
      · simp [hc]
      · exact ⟨(⟨_, (h.coeff_degree i j hc).trans hj ▸ single_mem_familyDegree e i⟩ :
          familyDegree k e n) ⊗ₜ[k] c i j, rfl⟩
    · simp [Pi.basisFun_repr, mem_familyDegree.1 hx j hj]
  d := Comod.ofHom (M := (FDComod.ofMatrix c h.comatrix).toComod)
    (N := (FDComod.ofMatrix c h.comatrix).toComod) D.toLin' (by
      refine (Pi.basisFun k (Fin d)).ext fun j => ?_
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, toLin'_single, map_sum, map_smul,
        FDComod.matrixCoact_single, LinearMap.rTensor_tmul, TensorProduct.sum_tmul,
        Finset.smul_sum, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by
        rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_sum, h.diff_comm l j])
  d_mem {n x} hx := mem_familyDegree.2 fun i hi => by
    change D.toLin' x i = 0
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero (f := fun j => D i j * x j) fun j _ => ?_
    by_cases hD : D i j = 0
    · simp [hD]
    · rw [mem_familyDegree.1 hx j fun hj => hi ((h.diff_degree i j hD).trans (by rw [hj])), mul_zero]
  d_d := Comod.hom_ext (by
    change D.toLin' ∘ₗ D.toLin' = 0
    rw [← Matrix.toLin'_mul, h.diff_sq, map_zero])

/-- Every complex of comodules of finite total dimension has matrix data. -/
theorem exists_isMatrixData (M : ComoduleComplex k H) [Module.Finite k M.toComod.carrier] :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) k M.toComod.carrier) (e : Fin d → ℤ)
      (c : Fin d → Fin d → H) (D : Matrix (Fin d) (Fin d) k),
      IsMatrixData e c D ∧ (∀ i, b i ∈ M.deg (e i)) ∧
      (∀ j, M.toComod.coact (b j) = ∑ i, b i ⊗ₜ[k] c i j) ∧
        ∀ j, M.diff (b j) = ∑ i, D i j • b i := by
  classical
  let b₀ := M.isInternal.collectedBasis fun n => Module.Free.chooseBasis k (M.deg n)
  have : Fintype (Σ n, Module.Free.ChooseBasisIndex k (M.deg n)) :=
    FiniteDimensional.fintypeBasisIndex b₀
  let σ := Fintype.equivFin (Σ n, Module.Free.ChooseBasisIndex k (M.deg n))
  let b := b₀.reindex σ
  let e := fun i => (σ.symm i).1
  have hb : ∀ i, b i ∈ M.deg (e i) := fun i => by
    simp only [b, Module.Basis.reindex_apply]
    exact M.isInternal.collectedBasis_mem _ _
  have hrepr : ∀ {n : ℤ} {x}, x ∈ M.deg n → ∀ i, e i ≠ n → b.repr x i = 0 := by
    intro n x hx i hi
    simp only [b, Module.Basis.repr_reindex_apply]
    exact M.isInternal.collectedBasis_repr_of_mem_ne _ (Ne.symm hi) hx
  let F : FDComod k H := { M.toComod with }
  have hc := FDComod.isComatrix_coeff F b
  have hD : ∀ j, M.diff (b j) = ∑ i, b.repr (M.diff (b j)) i • b i := fun j => (b.sum_repr _).symm
  refine ⟨_, b, e, FDComod.coeff F b, Matrix.of fun i j => b.repr (M.diff (b j)) i,
    { comatrix := hc, coeff_degree := fun i j h => ?_, diff_degree := fun i j h => ?_,
      diff_sq := ?_, diff_comm := fun l j => ?_ },
    hb, FDComod.coact_basis F b, hD⟩
  · by_contra hne
    obtain ⟨t, ht⟩ := M.coact_mem (hb j)
    refine h ?_
    change TensorProduct.lid k H ((b.coord i).rTensor H (M.toComod.coact (b j))) = 0
    have hz : b.coord i ∘ₗ (M.deg (e j)).subtype = 0 :=
      LinearMap.ext fun u => hrepr u.2 i hne
    rw [← ht, ← LinearMap.rTensor_comp_apply, hz, LinearMap.rTensor_zero, LinearMap.zero_apply,
      map_zero]
  · by_contra hne
    exact h (hrepr (M.d_mem (hb j)) i hne)
  · ext i j
    have h := congrArg (b.coord i) (M.diff_diff (b j))
    rw [map_zero, hD j] at h
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] at h
    rw [Matrix.zero_apply, Matrix.mul_apply, ← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · have h := congrArg (fun t => TensorProduct.lid k H ((b.coord l).rTensor H t))
      (Comod.Hom.comm_apply M.d (b j))
    have hd : ∀ i, M.toComod.coact (b i) = ∑ l, b l ⊗ₜ[k] FDComod.coeff F b l i :=
      fun i => FDComod.coact_basis F b i
    simp only [show Comod.Hom.toLinearMap M.d = M.diff from rfl] at h
    rw [hD j] at h
    simp only [map_sum, map_smul, hd, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    simp only [Matrix.of_apply]
    exact h

end Bialgebra

variable [HopfAlgebra k H] {d : ℕ} {e : Fin d → ℤ} {c : Fin d → Fin d → H}
  {D : Matrix (Fin d) (Fin d) k}

/-- The matrix of the dual differential. -/
def dualDiff (e : Fin d → ℤ) (D : Matrix (Fin d) (Fin d) k) : Matrix (Fin d) (Fin d) k :=
  Matrix.of fun j i => -((((e i).negOnePow : ℤ) : k) * D i j)

/-- The dual data: opposite degrees, the antipode on the transposed coefficients, and the
transposed differential with the Koszul sign. -/
theorem IsMatrixData.dual (h : IsMatrixData e c D) :
    IsMatrixData (fun i => -e i) (fun i j => HopfAlgebra.antipode k (c j i)) (dualDiff e D) where
  comatrix := h.comatrix.transpose_antipode
  coeff_degree i j hc := by
    have : c j i ≠ 0 := fun h0 => hc (by rw [h0, map_zero])
    rw [h.coeff_degree j i this]
  diff_degree i j hD := by
    have : D j i ≠ 0 := fun h0 => hD (by simp [dualDiff, h0])
    have := h.diff_degree j i this
    omega
  diff_sq := by
    ext j l
    rw [Matrix.zero_apply, Matrix.mul_apply]
    have hz : ∀ i, dualDiff e D j i * dualDiff e D i l =
        (((e i).negOnePow : ℤ) : k) * (((e l).negOnePow : ℤ) : k) * (D l i * D i j) := fun i => by
      simp only [dualDiff, Matrix.of_apply]; ring
    simp only [hz]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (show ∑ i, -(1 : k) * (D l i * D i j) = 0 by
        rw [← Finset.mul_sum, ← Matrix.mul_apply, h.diff_sq, Matrix.zero_apply, mul_zero])
    by_cases hD : D l i = 0
    · simp [hD]
    · rw [h.diff_degree l i hD, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
        show e i + (e i - 1) = 2 * (e i - 1) + 1 by ring, Int.negOnePow_succ,
        Int.negOnePow_two_mul]
      simp
  diff_comm l j := by
    have := congrArg (HopfAlgebra.antipode k) (h.diff_comm j l)
    simp only [map_sum, map_smul] at this
    calc ∑ i, dualDiff e D i j • HopfAlgebra.antipode k (c i l)
        = -((((e j).negOnePow : ℤ) : k) • ∑ i, D j i • HopfAlgebra.antipode k (c i l)) := by
          simp [dualDiff, Finset.smul_sum, smul_smul, neg_smul]
      _ = -((((e j).negOnePow : ℤ) : k) • ∑ i, D i l • HopfAlgebra.antipode k (c j i)) := by
          rw [this]
      _ = ∑ i, dualDiff e D l i • HopfAlgebra.antipode k (c j i) := by
          rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dualDiff, Matrix.of_apply, neg_smul, smul_smul]
          by_cases hc : c j i = 0
          · simp [hc]
          · rw [h.coeff_degree j i hc]

/-- **The evaluation is a cycle**: pairing the dual differential with a vector cancels, with the
Koszul sign, pairing with the differential. -/
theorem dualDiff_add_boundary (i j : Fin d) :
    dualDiff e D j i + (((-e i).negOnePow : ℤ) : k) * D i j = 0 := by
  simp [dualDiff, Int.negOnePow_neg]

end DerivedGeometry.ComoduleComplex
