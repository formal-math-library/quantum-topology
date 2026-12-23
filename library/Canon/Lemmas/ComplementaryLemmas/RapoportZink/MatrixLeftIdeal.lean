import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Left ideals of a matrix algebra

A left ideal of the algebra of `n × n` matrices over a field consists of the matrices whose rows lie
in one subspace. If its codimension is `n`, the subspace is a hyperplane, and the left ideal is the
annihilator of a vector, which is unique up to a factor. So these left ideals form the projective
space of lines in `kⁿ`.

## Main results

* `ComplementaryLemmas.exists_mem_iff_mulVec_eq_zero`
* `ComplementaryLemmas.exists_eq_smul_of_mulVec_eq_zero_iff`
-/

open Matrix Module

namespace ComplementaryLemmas

variable {k : Type*} [Field k] {n : ℕ}

/-- The subspace in which the rows of the matrices of a left ideal lie. -/
def rowSpace (N : Submodule k (Matrix (Fin n) (Fin n) k)) : Submodule k (Fin n → k) where
  carrier := {r | ∀ u, vecMulVec u r ∈ N}
  add_mem' hr hs u := by
    rw [vecMulVec_add]
    exact N.add_mem (hr u) (hs u)
  zero_mem' u := by
    rw [vecMulVec_zero]
    exact N.zero_mem
  smul_mem' c r hr u := by
    rw [vecMulVec_smul]
    exact N.smul_mem c (hr u)

variable {N : Submodule k (Matrix (Fin n) (Fin n) k)}

/-- A left ideal consists of the matrices whose rows lie in its row space. -/
theorem mem_iff_forall_mem_rowSpace (hN : ∀ A x, x ∈ N → A * x ∈ N)
    (x : Matrix (Fin n) (Fin n) k) : x ∈ N ↔ ∀ i, x i ∈ rowSpace N := by
  refine ⟨fun hx i u => ?_, fun hx => ?_⟩
  · have h := hN (vecMulVec u (Pi.single i 1)) x hx
    rwa [vecMulVec_mul, single_one_vecMul] at h
  · have h : x = ∑ i, vecMulVec (Pi.single i 1) (x i) := by
      ext a b
      simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
    rw [h]
    exact N.sum_mem fun i _ => hx i _

/-- The row space of a left ideal of codimension `n` is a hyperplane. -/
theorem finrank_quotient_rowSpace (hn : 0 < n) (hN : ∀ A x, x ∈ N → A * x ∈ N)
    (h : finrank k (Matrix (Fin n) (Fin n) k ⧸ N) = n) :
    finrank k ((Fin n → k) ⧸ rowSpace N) = 1 := by
  have hpi : (Submodule.pi Set.univ fun _ : Fin n => rowSpace N).map
      (ofLinearEquiv k).toLinearMap = N := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext x
    refine Iff.trans ?_ (mem_iff_forall_mem_rowSpace hN x).symm
    exact ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩
  have e := (Submodule.Quotient.equiv _ N (ofLinearEquiv k) hpi).finrank_eq
  rw [h, (Submodule.quotientPi fun _ : Fin n => rowSpace N).finrank_eq, finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e
  exact Nat.eq_of_mul_eq_mul_left hn (e.trans (mul_one n).symm)

/-- **A left ideal of codimension `n`** in the algebra of `n × n` matrices is the annihilator of a
vector that is not zero. -/
theorem exists_mem_iff_mulVec_eq_zero (hn : 0 < n) (hN : ∀ A x, x ∈ N → A * x ∈ N)
    (h : finrank k (Matrix (Fin n) (Fin n) k ⧸ N) = n) :
    ∃ v : Fin n → k, v ≠ 0 ∧ ∀ x, x ∈ N ↔ x *ᵥ v = 0 := by
  have h1 := finrank_quotient_rowSpace hn hN h
  let e : ((Fin n → k) ⧸ rowSpace N) ≃ₗ[k] k :=
    LinearEquiv.ofFinrankEq _ _ (h1.trans (finrank_self k).symm)
  let f : (Fin n → k) →ₗ[k] k := e.toLinearMap ∘ₗ (rowSpace N).mkQ
  have hf (r : Fin n → k) : r ⬝ᵥ (fun j => f (Pi.single j 1)) = f r := by
    conv_rhs => rw [pi_eq_sum_univ' r]
    simp [dotProduct]
  have hr (r : Fin n → k) : r ∈ rowSpace N ↔ f r = 0 := by
    simp [f]
  refine ⟨fun j => f (Pi.single j 1), fun hv => ?_, fun x => ?_⟩
  · have hf0 (r : Fin n → k) : f r = 0 := by rw [← hf, hv, dotProduct_zero]
    have : Subsingleton ((Fin n → k) ⧸ rowSpace N) :=
      Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun r _ => (hr r).2 (hf0 r))
    exact absurd (finrank_zero_of_subsingleton.symm.trans h1) zero_ne_one
  · rw [mem_iff_forall_mem_rowSpace hN, funext_iff]
    exact forall_congr' fun i => (hr (x i)).trans (by rw [← hf]; rfl)

/-- The vector is unique up to a factor. -/
theorem exists_eq_smul_of_mulVec_eq_zero_iff {v w : Fin n → k} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ x : Matrix (Fin n) (Fin n) k, x *ᵥ v = 0 ↔ x *ᵥ w = 0) : ∃ c : kˣ, w = c • v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hvi : v i ≠ 0 := hi
  have key (j : Fin n) : v i * w j = v j * w i := by
    have hx := (h (vecMulVec (Pi.single i 1) (v i • Pi.single j 1 - v j • Pi.single i 1))).1 (by
      rw [vecMulVec_mulVec]
      simp [sub_dotProduct, mul_comm])
    have := congrFun hx i
    rw [vecMulVec_mulVec] at this
    simpa [sub_dotProduct, sub_eq_zero] using this
  have hw' (j : Fin n) : w j = w i / v i * v j := by
    rw [div_mul_eq_mul_div, eq_div_iff hvi, mul_comm, key, mul_comm]
  have hwi : w i ≠ 0 := fun h0 => hw (funext fun j => by rw [hw' j, h0, zero_div, zero_mul]; rfl)
  exact ⟨Units.mk0 _ (div_ne_zero hwi hvi), funext hw'⟩

end ComplementaryLemmas
