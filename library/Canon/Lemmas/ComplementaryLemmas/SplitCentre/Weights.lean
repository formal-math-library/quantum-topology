/-
The weights of a cocharacter into invertible matrices.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Idempotents

/-!
# The weights of a cocharacter

A homomorphism from the units of an algebra to invertible matrices over it, natural in the algebra,
splits the space into weight spaces.

* `exists_weights`: it is `a ↦ ∑ aⁱ Pᵢ` for complete orthogonal idempotents `Pᵢ` over the base ring.
* `commute_weight`: what commutes with its values commutes with every `Pᵢ`.
-/

universe u

open LaurentPolynomial Matrix

namespace ComplementaryLemmas.SplitCentre

variable {k : Type u} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

/-- A homomorphism from the units to invertible matrices, natural in the algebra, is given
by finitely many matrices of coefficients. -/
theorem exists_coefficients (c : ∀ (A : Type u) [CommRing A] [Algebra k A], Aˣ →* GL n A)
    (hc : ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
      (a : Aˣ), GeneralLinearGroup.map (φ : A →+* B) (c A a) = c B (Units.map (φ : A →* B) a)) :
    ∃ (s : Finset ℤ) (P : s → Matrix n n k), ∀ (A : Type u) [CommRing A] [Algebra k A] (a : Aˣ),
      (c A a : Matrix n n A) = ∑ i : s, ((a ^ (i : ℤ) : Aˣ) : A) • (P i).map (algebraMap k A) := by
  let t : (k[T;T⁻¹])ˣ := unitOfInvertible (T 1)
  refine ⟨Finset.univ.biUnion fun x : n × n => (c _ t x.1 x.2).coeff.support,
    fun i => of fun x y => (c _ t x y).coeff i, fun A _ _ a => ?_⟩
  let φ : k[T;T⁻¹] →ₐ[k] A :=
    AddMonoidAlgebra.lift k A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ a))
  have hφ : Units.map (φ : k[T;T⁻¹] →* A) t = a := Units.ext <|
    (AddMonoidAlgebra.lift_single _ _ _).trans (by simp)
  ext x y
  conv_lhs => rw [← hφ, ← hc]
  change φ (c _ t x y) = _
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
    (fun x : n × n => (c _ t x.1 x.2).coeff.support) (Finset.mem_univ (x, y))) _ (by simp),
    Matrix.sum_apply, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Algebra.smul_def, mul_comm]

/-- **The weights of a cocharacter.** A homomorphism from the units to invertible matrices that is
natural in the `k`-algebra is `a ↦ ∑ aⁱ Pᵢ` for finitely many orthogonal idempotents `Pᵢ` over `k`
with sum one. -/
theorem exists_weights (c : ∀ (A : Type u) [CommRing A] [Algebra k A], Aˣ →* GL n A)
    (hc : ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
      (a : Aˣ), GeneralLinearGroup.map (φ : A →+* B) (c A a) = c B (Units.map (φ : A →* B) a)) :
    ∃ (s : Finset ℤ) (P : s → Matrix n n k), CompleteOrthogonalIdempotents P ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] (a : Aˣ), (c A a : Matrix n n A) =
        ∑ i : s, ((a ^ (i : ℤ) : Aˣ) : A) • (P i).map (algebraMap k A) := by
  obtain ⟨s, P, h⟩ := exists_coefficients c hc
  refine ⟨s, P, ⟨OrthogonalIdempotents.iff_mul_eq.2 fun i j => ?_, ?_⟩, h⟩
  · let z : Multiplicative (ℤ × ℤ) →* (AddMonoidAlgebra k (ℤ × ℤ))ˣ :=
      (Units.map (AddMonoidAlgebra.of k (ℤ × ℤ))).comp toUnits.toMonoidHom
    have hz (p : ℤ × ℤ) : (z (.ofAdd p) : AddMonoidAlgebra k (ℤ × ℤ)) = .single p 1 := rfl
    have e : (c _ (z (.ofAdd (1, 1))) : Matrix n n (AddMonoidAlgebra k (ℤ × ℤ))) =
        (c _ (z (.ofAdd (1, 0))) : Matrix n n (AddMonoidAlgebra k (ℤ × ℤ))) *
          (c _ (z (.ofAdd (0, 1))) : Matrix n n (AddMonoidAlgebra k (ℤ × ℤ))) := by
      rw [← Units.val_mul, ← map_mul, ← map_mul, ← ofAdd_add]
      rfl
    simp only [h, ← map_zpow, ← ofAdd_zsmul, hz, Finset.sum_mul_sum, smul_mul_smul_comm,
      AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_one,
      mul_zero, add_zero, zero_add, ← Matrix.map_mul] at e
    ext x y
    have e' := congrArg (fun m : Matrix n n (AddMonoidAlgebra k (ℤ × ℤ)) =>
      (m x y).coeff ((i : ℤ), (j : ℤ))) e
    have hr : ∑ a : s, ∑ b : s, (if a = i ∧ b = j then (P a * P b) x y else 0) =
        (P i * P j) x y := by
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j] <;> simp +contextual
    have hl : ∑ a : s, (if a = i ∧ a = j then P a x y else 0) = (if i = j then P i else 0) x y := by
      split_ifs with hij
      · subst hij
        simp
      · refine Finset.sum_eq_zero fun a _ => if_neg ?_
        rintro ⟨rfl, rfl⟩
        exact hij rfl
    rw [← hr, ← hl]
    simpa [Matrix.sum_apply, Finsupp.single_apply] using e'.symm
  · have e := h k 1
    rw [map_one, Units.val_one] at e
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp

/-- A matrix that commutes with the values of a cocharacter commutes with its weight projections. -/
theorem commute_weight {A : Type*} [CommRing A] {s : Finset ℤ} {P : s → Matrix n n A}
    {g : Matrix n n A} (h : Commute (∑ i : s, (T i : A[T;T⁻¹]) • (P i).map C) (g.map C)) (i : s) :
    Commute (P i) g := by
  ext x y
  have e := congrArg (fun m : Matrix n n A[T;T⁻¹] => (m x y).coeff i) h.eq
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Matrix.map_mul] at e
  have key (Q : s → Matrix n n A) :
      ((∑ j : s, (T j : A[T;T⁻¹]) • (Q j).map C) x y).coeff i = Q i x y := by
    have h1 (j : s) : (((T j : A[T;T⁻¹]) • (Q j).map C) x y).coeff i =
        if j = i then Q j x y else 0 := by
      rw [Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm, ← single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp
    rw [Matrix.sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  exact (key _).symm.trans (e.trans (key _))

end ComplementaryLemmas.SplitCentre
