import Canon.Lemmas.Hopf.GaugeData.Basic
import Canon.Lemmas.Hopf.RepBraiding
import Mathlib.Algebra.Algebra.Operations

/-!
# Reordering products of matrix entries with an R-matrix

Let `X` and `Y` be matrices with entries in an algebra and let `R^{IJ}` be the matrix of a universal
R-matrix in two representations of their sizes.  The products of an entry of `X` and an entry of
`Y` are linear combinations of the entries of `X₁ R^{IJ} Y₂`, because the partial transpose of
`R^{IJ}` is invertible.  So a relation for `X₁ R^{IJ} Y₂` reorders the products of the entries.

## Main results

* `AGS.GraphPresentation.mul_mem_of_forall_mem`: the products of the entries of `X` and `Y` are
  linear combinations of the entries of `X₁ R^{IJ} Y₂`.
* `AGS.GraphPresentation.prod_ofFn_span_range`: a product of spans is the span of the ordered
  products.
* `AGS.GraphPresentation.prod_ofFn_eq_top`: the ordered product of subspaces that generate an
  algebra and can be reordered is the algebra.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra
open scoped Kronecker

namespace AGS.GraphPresentation

section Solve

variable {k V ι : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Fintype ι] [DecidableEq ι]

/-- If all linear combinations of vectors with the columns of an invertible matrix as coefficients
lie in a submodule, then so do the vectors. -/
theorem mem_of_sum_smul_mem {Q : Matrix ι ι k} (hQ : IsUnit Q) {E : Submodule k V} {u : ι → V}
    (h : ∀ b, ∑ a, Q a b • u a ∈ E) (c : ι) : u c ∈ E := by
  obtain ⟨Q', hQ'⟩ := hQ.exists_right_inv
  have h1 : u c = ∑ b, Q' b c • ∑ a, Q a b • u a := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ a, ∑ b, (Q' b c * Q a b) • u a = (1 : Matrix ι ι k) a c • u a := fun a => by
      rw [← Finset.sum_smul, ← hQ', Matrix.mul_apply]
      simp_rw [mul_comm (Q a _)]
    simp [this, Matrix.one_apply]
  rw [h1]
  exact E.sum_mem fun b _ => E.smul_mem _ (h b)

end Solve

section Entries

variable {m p H A : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Ring A]
  [Algebra ℂ A] {X : Matrix m m A} {Y : Matrix p p A} {E : Submodule ℂ A}

/-- The entries of `X₁ N Y₂` for a matrix `N` of numbers. -/
theorem left_mul_map_mul_right_apply (N : Matrix (m × p) (m × p) ℂ) (i j : m) (k l : p) :
    ((X ⊗ₖ (1 : Matrix p p A)) * N.map (algebraMap ℂ A) * ((1 : Matrix m m A) ⊗ₖ Y)) (i, k) (j, l) =
      ∑ a : m × p, N (a.1, k) (j, a.2) • (X i a.1 * Y a.2 l) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := m)) (t := Finset.univ (α := p))]
  simp [Algebra.smul_def, Algebra.commutes, mul_assoc]

/-- The entries of `Y₂ N X₁` are linear combinations of the products of an entry of `Y` and an entry
of `X`. -/
theorem right_mul_map_mul_left_mem (h : ∀ i j k l, Y k l * X i j ∈ E)
    (N : Matrix (m × p) (m × p) ℂ) (a b : m × p) :
    (((1 : Matrix m m A) ⊗ₖ Y) * N.map (algebraMap ℂ A) * (X ⊗ₖ (1 : Matrix p p A))) a b ∈ E := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_mul]
  refine E.sum_mem fun c _ => E.sum_mem fun d _ => ?_
  split_ifs
  · refine E.sum_mem fun x _ => E.sum_mem fun y _ => ?_
    split_ifs
    · rw [← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
      exact E.smul_mem _ (h _ _ _ _)
    · exact E.zero_mem
  · exact E.zero_mem

/-- Products with matrices of numbers have their entries in the same submodules. -/
theorem map_mul_mul_map_mem {ι κ : Type*} [Fintype ι] {M : Matrix ι ι A} (h : ∀ a b, M a b ∈ E)
    (N : Matrix κ ι ℂ) (N' : Matrix ι κ ℂ) (a b : κ) :
    (N.map (algebraMap ℂ A) * M * N'.map (algebraMap ℂ A)) a b ∈ E := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  refine E.sum_mem fun c _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def]
  refine E.smul_mem _ (E.sum_mem fun d _ => ?_)
  rw [← Algebra.smul_def]
  exact E.smul_mem _ (h _ _)

variable [Ring H] [HopfAlgebra ℂ H] (σ : H →ₐ[ℂ] Matrix m m ℂ) (ρ : H →ₐ[ℂ] Matrix p p ℂ)

/-- The partial transpose of the matrix of `(id ⊗ S) T` is the matrix of `T` in the first
representation and the contragredient of the second. -/
theorem tensorMatrix_contragredient (T : H ⊗[ℂ] H) (x y : m × p) :
    tensorMatrix σ (contragredient ρ) T x y =
      tensorMatrix σ ρ ((HopfAlgebra.antipode ℂ).lTensor H T) (x.1, y.2) (y.1, x.2) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Matrix.add_apply, ha, hb]
  | tmul a b => simp [tensorMatrix_tmul, contragredient_apply]

variable {σ ρ} {R : H ⊗[ℂ] H}

/-- The products of an entry of `X` and an entry of `Y` are linear combinations of the entries of
`X₁ R Y₂`. -/
theorem mul_mem_of_forall_mem (hR : IsUniversalRMatrix ℂ R) (h : ∀ a b,
    ((X ⊗ₖ (1 : Matrix p p A)) * (tensorMatrix σ ρ R).map (algebraMap ℂ A) *
      ((1 : Matrix m m A) ⊗ₖ Y)) a b ∈ E) (i j : m) (k l : p) : X i j * Y k l ∈ E := by
  have hS : (HopfAlgebra.antipode ℂ).lTensor H (Ring.inverse R) = R := by
    rw [hR.inverse_eq_antipode_rTensor, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      hR.map_antipode]
  refine mem_of_sum_smul_mem (hR.isUnit.ringInverse.map (tensorMatrix σ (contragredient ρ)))
    (u := fun a : m × p => X i a.1 * Y a.2 l) (fun b => ?_) (j, k)
  have := h (i, b.2) (b.1, l)
  rw [left_mul_map_mul_right_apply] at this
  simpa only [tensorMatrix_contragredient, hS] using this

end Entries

section Ordered

variable {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- A factor that can be moved to the left past every element of a list can be moved past the
product. -/
theorem prod_mul_le_mul_prod {a : M} : ∀ {L : List M}, (∀ b ∈ L, b * a ≤ a * b) →
    L.prod * a ≤ a * L.prod
  | [], _ => by simp
  | b :: L, h => by
    rw [List.prod_cons]
    calc b * L.prod * a = b * (L.prod * a) := mul_assoc _ _ _
      _ ≤ b * (a * L.prod) :=
        mul_le_mul_right (prod_mul_le_mul_prod fun c hc => h c (List.mem_cons_of_mem b hc)) b
      _ = b * a * L.prod := (mul_assoc _ _ _).symm
      _ ≤ a * b * L.prod := mul_le_mul_left (h b List.mem_cons_self) _
      _ = _ := mul_assoc _ _ _

/-- An ordered product of factors that are closed under multiplication and can be reordered is
closed under multiplication. -/
theorem prod_mul_prod_le : ∀ {L : List M}, (∀ a ∈ L, a * a ≤ a) →
    L.Pairwise (fun a b => b * a ≤ a * b) → L.prod * L.prod ≤ L.prod
  | [], _, _ => by simp
  | a :: L, h, hp => by
    rw [List.prod_cons]
    have hp := List.pairwise_cons.1 hp
    calc a * L.prod * (a * L.prod) = a * (L.prod * a) * L.prod := by simp only [mul_assoc]
      _ ≤ a * (a * L.prod) * L.prod :=
        mul_le_mul_left (mul_le_mul_right (prod_mul_le_mul_prod hp.1) a) _
      _ = a * a * (L.prod * L.prod) := by simp only [mul_assoc]
      _ ≤ a * L.prod := mul_le_mul' (h a List.mem_cons_self)
        (prod_mul_prod_le (fun b hb => h b (List.mem_cons_of_mem a hb)) hp.2)

end Ordered

section Monomials

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- The product of the spans of finitely many families is the span of the ordered products. -/
theorem prod_ofFn_span_range : ∀ {n : ℕ} {ι : Fin n → Type*} (f : ∀ i, ι i → A),
    (List.ofFn fun i => Submodule.span k (Set.range (f i))).prod =
      Submodule.span k (Set.range fun q : ∀ i, ι i => (List.ofFn fun i => f i (q i)).prod)
  | 0, ι, f => by simp [Submodule.one_eq_span, Set.range_const]
  | n + 1, ι, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_span_range fun i => f i.succ,
      Submodule.span_mul_span]
    congr 1
    ext a
    simp only [Set.mem_mul, Set.mem_range, exists_exists_eq_and, List.ofFn_succ, List.prod_cons]
    constructor
    · rintro ⟨x, q, rfl⟩
      exact ⟨Fin.cons x q, by simp⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q 0, fun i => q i.succ, rfl⟩

/-- If submodules that contain the unit and are closed under multiplication generate an algebra and
the products of any two of them can be reordered, then their ordered product is the algebra. -/
theorem prod_ofFn_eq_top {n : ℕ} {E : Fin n → Submodule k A} (h1 : ∀ i, 1 ≤ E i)
    (hm : ∀ i, E i * E i ≤ E i) (hx : ∀ i j, i < j → E j * E i ≤ E i * E j)
    (ht : Algebra.adjoin k (⋃ i, (E i : Set A)) = ⊤) : (List.ofFn E).prod = ⊤ := by
  have hp : (List.ofFn E).prod * (List.ofFn E).prod ≤ (List.ofFn E).prod :=
    prod_mul_prod_le (by simpa [List.mem_ofFn] using hm)
      (List.pairwise_ofFn.2 fun i j h => hx i j h)
  have hle : ∀ {L : List (Submodule k A)}, (∀ a ∈ L, 1 ≤ a) → ∀ a ∈ L, a ≤ L.prod := by
    intro L
    induction L with
    | nil => simp
    | cons b L ih =>
      intro h a ha
      have hL : ∀ a ∈ L, 1 ≤ a := fun a ha => h a (List.mem_cons_of_mem b ha)
      rw [List.prod_cons]
      rcases List.mem_cons.1 ha with rfl | ha
      · exact le_mul_of_one_le_right' (List.one_le_prod_of_one_le hL)
      · exact (ih hL a ha).trans (le_mul_of_one_le_left' (h b List.mem_cons_self))
  have hE : ∀ a ∈ List.ofFn E, 1 ≤ a := by simpa [List.mem_ofFn] using h1
  let S : Subalgebra k A := (List.ofFn E).prod.toSubalgebra
    (Submodule.one_le.1 (List.one_le_prod_of_one_le hE)) fun x y hx hy =>
      hp (Submodule.mul_mem_mul hx hy)
  have hS : (⊤ : Subalgebra k A) ≤ S := ht ▸ Algebra.adjoin_le (Set.iUnion_subset fun i =>
    hle hE (E i) (by simp [List.mem_ofFn]))
  exact eq_top_iff.2 fun x _ => hS (Algebra.mem_top (x := x))

end Monomials

end AGS.GraphPresentation
