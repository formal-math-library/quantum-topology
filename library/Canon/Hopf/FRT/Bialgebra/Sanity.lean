/-
Tests for the bialgebra A(R).
-/
import Canon.Hopf.FRT.Algebra.Sanity
import Canon.Hopf.FRT.Bialgebra
import Mathlib.RingTheory.Bialgebra.GroupLike

/-!
# Tests for the bialgebra structure of `FRTBialgebra`

The comultiplication and counit have the values of the matrix product and the identity matrix on
the generators and are the only homomorphisms with these values; on one generator it is
grouplike, and on four free generators the comultiplication is not cocommutative. For the standard
matrix it is the bialgebra of quantum matrices, in which the quantum determinant of size two is
grouplike.
-/

namespace FRTBialgebra.BialgebraSanity

open scoped TensorProduct
open Bialgebra.FRT

variable {k : Type} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
  (R : Matrix (ι × ι) (ι × ι) k)

/-- The comultiplication on a generator. -/
theorem comul_gen_value (i j : ι) :
    Coalgebra.comul (R := k) (gen R i j) = ∑ l, gen R i l ⊗ₜ[k] gen R l j :=
  comul_gen R i j

/-- The counit on a generator. -/
theorem counit_gen_value (i j : ι) :
    Coalgebra.counit (R := k) (gen R i j) = if i = j then 1 else 0 :=
  counit_gen R i j

/-- The comultiplication on the generators of four-by-four matrices over the rationals. -/
theorem comul_gen_value_two : ∀ (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) (i j : Fin 2),
    Coalgebra.comul (R := ℚ) (gen R i j) = ∑ l, gen R i l ⊗ₜ[ℚ] gen R l j :=
  comul_gen_value

/-- The comultiplication is the only homomorphism with its values on the generators. -/
theorem comul_unique (f : FRTBialgebra R →ₐ[k] FRTBialgebra R ⊗[k] FRTBialgebra R)
    (h : ∀ i j, f (gen R i j) = ∑ l, gen R i l ⊗ₜ[k] gen R l j) :
    f = Bialgebra.comulAlgHom k (FRTBialgebra R) :=
  hom_ext fun i j => by rw [h, Bialgebra.comulAlgHom_apply, comul_gen]

/-- The counit is the only homomorphism with its values on the generators. -/
theorem counit_unique (f : FRTBialgebra R →ₐ[k] k)
    (h : ∀ i j, f (gen R i j) = if i = j then 1 else 0) :
    f = Bialgebra.counitAlgHom k (FRTBialgebra R) :=
  hom_ext fun i j => by rw [h, Bialgebra.counitAlgHom_apply, counit_gen]

/-- With a single index the generator is grouplike. -/
theorem isGroupLikeElem_gen (R : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) k) :
    IsGroupLikeElem k (gen R 0 0) :=
  ⟨by rw [counit_gen]; simp, by rw [comul_gen]; simp⟩

/-- On four free generators the comultiplication is not cocommutative. -/
theorem not_cocommutative :
    ∃ x : FRTBialgebra (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ),
      TensorProduct.comm ℚ _ _ (Coalgebra.comul x) ≠ Coalgebra.comul x := by
  refine ⟨gen (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) 0 1, fun h => ?_⟩
  have hX : ∀ X : Matrix (Fin 2) (Fin 2) ℚ,
      IsRTT (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) X := fun X i j m l => by simp
  let f := lift (R := (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ))
    (Matrix.of fun i j => if (i, j) = (0, 0) then (1 : ℚ) else 0) (hX _)
  let g := lift (R := (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ))
    (Matrix.of fun i j => if (i, j) = (0, 1) then (1 : ℚ) else 0) (hX _)
  rw [comul_gen] at h
  have := congrArg (fun t => Algebra.TensorProduct.lmul' ℚ (Algebra.TensorProduct.map f g t)) h
  simp [Fin.sum_univ_two, f, g, lift_gen] at this

section QuantumMatrix

open AlgebraSanity

/-- For the standard matrix the bialgebra is that of quantum matrices: generators with the four
families of relations, the coproduct of matrix multiplication and the counit of the identity. -/
theorem quantumMatrix_bialgebra {n : ℕ} (q : kˣ) :
    let t := gen (standardR (n := n) q)
    ((∀ i a b, a < b → t i b * t i a = (q : k) • (t i a * t i b)) ∧
      (∀ i j a, i < j → t j a * t i a = (q : k) • (t i a * t j a)) ∧
      (∀ i j a b, i < j → a < b → t i b * t j a = t j a * t i b) ∧
      (∀ i j a b, i < j → a < b →
        t j b * t i a - t i a * t j b = ((q : k) - ↑q⁻¹) • (t i b * t j a))) ∧
    (∀ i j, Coalgebra.comul (R := k) (t i j) = ∑ l, t i l ⊗ₜ[k] t l j) ∧
      ∀ i j, Coalgebra.counit (R := k) (t i j) = if i = j then 1 else 0 :=
  ⟨(isRTT_standardR_iff q _).1 (isRTT_gen _), comul_gen _, counit_gen _⟩

/-- In an algebra with the relations of a quantum two-by-two matrix the product of two such
matrices has the tensor square of the determinant as its determinant. -/
theorem tmul_quantumDet {A : Type} [Ring A] [Algebra k A] (q : kˣ) {a b c d : A}
    (hb : (↑q⁻¹ : k) • (b * a) = a * b) (hc : (↑q⁻¹ : k) • (d * c) = c * d)
    (hd : d * a = a * d + ((q : k) - ↑q⁻¹) • (b * c)) (hbc : c * b = b * c) :
    (a ⊗ₜ[k] a + b ⊗ₜ[k] c) * (c ⊗ₜ[k] b + d ⊗ₜ[k] d) -
        (↑q⁻¹ : k) • ((a ⊗ₜ[k] b + b ⊗ₜ[k] d) * (c ⊗ₜ[k] a + d ⊗ₜ[k] c)) =
      (a * d - (↑q⁻¹ : k) • (b * c)) ⊗ₜ[k] (a * d - (↑q⁻¹ : k) • (b * c)) := by
  have hq : (↑q⁻¹ : k) * (q : k) = 1 := by simp
  have h : c * b - (↑q⁻¹ : k) • (d * a) = -((↑q⁻¹ : k) • (a * d - (↑q⁻¹ : k) • (b * c))) := by
    rw [hd, hbc, smul_add, smul_smul, mul_sub, hq]; module
  calc _ = (a * c) ⊗ₜ[k] (a * b - (↑q⁻¹ : k) • (b * a))
        + (a * d) ⊗ₜ[k] (a * d - (↑q⁻¹ : k) • (b * c))
        + (b * c) ⊗ₜ[k] (c * b - (↑q⁻¹ : k) • (d * a))
        + (b * d) ⊗ₜ[k] (c * d - (↑q⁻¹ : k) • (d * c)) := by
        simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub,
          TensorProduct.tmul_smul]
        module
    _ = _ := by
        rw [hb, hc, h, sub_self, sub_self, TensorProduct.tmul_zero, TensorProduct.tmul_zero,
          add_zero, zero_add, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_neg, TensorProduct.tmul_smul]
        abel

/-- The quantum determinant of size two is grouplike. -/
theorem isGroupLikeElem_quantumDet (q : kˣ) :
    let t := gen (standardR (n := 2) q)
    IsGroupLikeElem k (t 0 0 * t 1 1 - (↑q⁻¹ : k) • (t 0 1 * t 1 0)) := by
  intro t
  obtain ⟨hrow, -, -, hdiag⟩ := (isRTT_standardR_iff q t).1 (isRTT_gen _)
  have hq : (↑q⁻¹ : k) * (q : k) = 1 := by simp
  have hb : (↑q⁻¹ : k) • (t 0 1 * t 0 0) = t 0 0 * t 0 1 := by
    rw [hrow 0 0 1 Fin.zero_lt_one, smul_smul, hq, one_smul]
  have hc : (↑q⁻¹ : k) • (t 1 1 * t 1 0) = t 1 0 * t 1 1 := by
    rw [hrow 1 0 1 Fin.zero_lt_one, smul_smul, hq, one_smul]
  have hd : t 1 1 * t 0 0 = t 0 0 * t 1 1 + ((q : k) - ↑q⁻¹) • (t 0 1 * t 1 0) := by
    rw [← hdiag 0 1 0 1 Fin.zero_lt_one Fin.zero_lt_one]; abel
  have hbc : t 1 0 * t 0 1 = t 0 1 * t 1 0 :=
    (((isRTT_standardR_iff q t).1 (isRTT_gen _)).2.2.1 0 1 0 1 Fin.zero_lt_one
      Fin.zero_lt_one).symm
  refine ⟨by simp [t, counit_gen], ?_⟩
  rw [map_sub, map_smul, Bialgebra.comul_mul, Bialgebra.comul_mul]
  simp only [t, comul_gen, Fin.sum_univ_two]
  exact tmul_quantumDet q hb hc hd hbc

end QuantumMatrix

end FRTBialgebra.BialgebraSanity
