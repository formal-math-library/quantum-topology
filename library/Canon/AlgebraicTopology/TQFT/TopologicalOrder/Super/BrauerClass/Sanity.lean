import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.BrauerClass

universe u v

namespace BrauerClassSanity

open CliffordAlgebra TenfoldWay

/-- Orders whose dimension is a square `n²` (such as `Mat_{p|q}(k)`, of dimension `(p + q)²`)
have `dimTwoAdicParity = 0`. -/
theorem dimTwoAdicParity_of_finrank_eq_sq {k : Type u} [Field k]
    (A : FermionicTopologicalOrder.{u, v} k) {n : ℕ}
    (h : Module.finrank k A.carrier = n ^ 2) : A.dimTwoAdicParity = 0 := by
  rw [FermionicTopologicalOrder.dimTwoAdicParity, h, padicValNat.pow (p := 2) n 2, Nat.cast_mul]
  rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]

/-- The dimension of `[k]` is `1`, a square: its `dimTwoAdicParity` is `0`, through the general
square-dimension check. -/
theorem dimTwoAdicParity_unitOrder_of_sq :
    (FermionicTopologicalOrder.unitOrder.{0, 0} ℂ).dimTwoAdicParity = 0 :=
  dimTwoAdicParity_of_finrank_eq_sq _ (n := 1)
    ((ULift.moduleEquiv (R := ℂ) (M := ℂ) : ULift.{0} ℂ ≃ₗ[ℂ] ℂ).finrank_eq.trans
      (by rw [Module.finrank_self, one_pow]))

/-- Non-example (mis-reading ⸤fermionic generator⸥ as even): `Cliff(1)` with the purely even
grading does not have trivial supercentre, the generator `x` being central and not a scalar. -/
theorem not_hasTrivialSupercenter_pureEvenGrading_cliffOne :
    ¬ Algebra.HasTrivialSupercenter (pureEvenGrading ℂ (CliffordAlgebra cliffOneForm)) := by
  rintro ⟨-, h⟩
  have hc : Algebra.IsSupercentral (pureEvenGrading ℂ (CliffordAlgebra cliffOneForm)) 0 (ι cliffOneForm 1) := by
    refine ⟨by simp [pureEvenGrading], fun j a _ => ?_⟩
    rw [ZMod.val_zero, zero_mul, pow_zero, one_smul]
    obtain ⟨c, d, rfl⟩ := CliffOne.exists_eq_smul_one_add_smul_ι a
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  obtain ⟨c, hc'⟩ := h 0 _ hc
  have := CliffOne.eq_zero_of_smul_one_add_smul_ι_eq_zero (a := -c) (b := 1) (by
    rw [neg_smul, ← Algebra.algebraMap_eq_smul_one, hc', one_smul, neg_add_cancel])
  exact one_ne_zero this.2

section SuperOppositeChecks

open Algebra Algebra.SuperOpposite

/-- The odd generator `x` of `Cliff(1)` is its own odd component. -/
theorem proj_one_ι :
    GradedAlgebra.proj (evenOdd cliffOneForm) 1 (ι cliffOneForm 1) = ι cliffOneForm 1 := by
  rw [proj_of_mem _ (ι_mem_evenOdd_one _ 1), if_pos rfl]

/-- In `Cliff(1)ˢᵒᵖ` the odd generator squares to `+1` (in `Cliff(1)` and in its ordinary
opposite it squares to `−1`): `x ∘ x = −x x`. -/
theorem superMul_ι_ι :
    superMul (evenOdd cliffOneForm) (ι cliffOneForm 1) (ι cliffOneForm 1) = 1 := by
  rw [superMul, proj_one_ι, CliffOne.ι_one_mul_self_eq_neg_one, two_nsmul]
  abel

/-- In `Cliff(1)` itself `x x = −1 ≠ 1`: the super-opposite product is not the product. -/
theorem ι_mul_ι_ne_one : ι cliffOneForm 1 * ι cliffOneForm 1 ≠ 1 := by
  rw [CliffOne.ι_one_mul_self_eq_neg_one]
  intro h
  have := CliffOne.eq_zero_of_smul_one_add_smul_ι_eq_zero (a := 2) (b := 0) (by
    rw [zero_smul, add_zero, two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel 1)
  exact two_ne_zero this.1

/-- The same square computed with the ring structure of `Cliff(1)ˢᵒᵖ`. -/
theorem superOpposite_gen_mul_gen :
    (@id (SuperOpposite (evenOdd cliffOneForm)) (ι cliffOneForm 1)) *
      (@id (SuperOpposite (evenOdd cliffOneForm)) (ι cliffOneForm 1)) = 1 :=
  superMul_ι_ι

/-- Scalars of the algebra `Cliff(1)ˢᵒᵖ` come out of products: `(i x) ∘ (i x) = i² = −1`. -/
theorem superOpposite_I_smul_gen_mul :
    (Complex.I • @id (SuperOpposite (evenOdd cliffOneForm)) (ι cliffOneForm 1)) *
      (Complex.I • @id (SuperOpposite (evenOdd cliffOneForm)) (ι cliffOneForm 1)) = -1 := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, superOpposite_gen_mul_gen,
    neg_one_smul]

/-- The grading of `Cliff(1)ˢᵒᵖ`: the odd component of `1 + x` is `x`. -/
theorem superOpposite_proj_one_add_gen :
    GradedAlgebra.proj (grading (evenOdd cliffOneForm)) 1
      (1 + @id (SuperOpposite (evenOdd cliffOneForm)) (ι cliffOneForm 1)) =
      @id (SuperOpposite (evenOdd cliffOneForm)) (ι cliffOneForm 1) := by
  have h1 : (1 : SuperOpposite (evenOdd cliffOneForm)) ∈ grading (evenOdd cliffOneForm) 0 :=
    SetLike.GradedOne.one_mem
  have hx : @id (SuperOpposite (evenOdd cliffOneForm)) (ι cliffOneForm 1) ∈
      grading (evenOdd cliffOneForm) 1 := ι_mem_evenOdd_one _ 1
  rw [map_add, proj_of_mem _ h1, proj_of_mem _ hx, if_neg (by decide), if_pos rfl, zero_add]

/-- The grading of `Cliff(1)ˢᵒᵖ` is multiplicative: `x ∘ x` is even. -/
theorem superOpposite_gen_mul_gen_mem :
    (@id (SuperOpposite (evenOdd cliffOneForm)) (ι cliffOneForm 1)) *
      (@id (SuperOpposite (evenOdd cliffOneForm)) (ι cliffOneForm 1)) ∈
      grading (evenOdd cliffOneForm) 0 := by
  have hx : @id (SuperOpposite (evenOdd cliffOneForm)) (ι cliffOneForm 1) ∈
      grading (evenOdd cliffOneForm) 1 := ι_mem_evenOdd_one _ 1
  have h := SetLike.GradedMul.mul_mem hx hx
  rwa [show (1 : ZMod 2) + 1 = 0 from rfl] at h

/-- For a purely even algebra the super-opposite product is the opposite product `b a`. -/
theorem superMul_pureEvenGrading {B : Type} [Ring B] [Algebra ℂ B] (a b : B) :
    superMul (pureEvenGrading ℂ B) a b = b * a := by
  have hb : b ∈ pureEvenGrading ℂ B 0 := by simp [pureEvenGrading]
  have ha : a ∈ pureEvenGrading ℂ B 0 := by simp [pureEvenGrading]
  rw [superMul, proj_of_mem _ hb, proj_of_mem _ ha, if_neg (by decide), zero_mul, smul_zero,
    sub_zero]

/-- On purely even `2 × 2` matrices: `E₀₁ ∘ E₁₀ = E₁₀ E₀₁ = E₁₁`, not `E₀₁ E₁₀ = E₀₀`. -/
theorem superMul_single_single :
    superMul (pureEvenGrading ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (Matrix.single 0 1 1)
      (Matrix.single 1 0 1) = Matrix.single 1 1 1 := by
  rw [superMul_pureEvenGrading, Matrix.single_mul_single_same, mul_one]

end SuperOppositeChecks

end BrauerClassSanity
