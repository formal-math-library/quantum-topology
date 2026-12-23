import Canon.RingTheory.HopfAlgebra.Dieudonne.Connected
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Polynomial.Basis

noncomputable section

open Module TensorProduct Coalgebra Finset

namespace HT.Witnesses.RingTheory.HopfAlgebra.Dieudonne.Connected

/-- `ℚ[x]` with `x` primitive: the coordinate Hopf algebra of `𝔾ₐ` over `ℚ`. -/
abbrev Ga : Type := SymmetricAlgebra ℚ ℚ

/-- The primitive generator `x` of `ℚ[x]`. -/
def gen : Ga := SymmetricAlgebra.ι ℚ ℚ 1

theorem comul_gen : comul (R := ℚ) gen = gen ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] gen :=
  SymmetricAlgebra.comul_ι (R := ℚ) (M := ℚ) 1

theorem counit_gen : counit (R := ℚ) gen = 0 := SymmetricAlgebra.counit_ι (R := ℚ) (M := ℚ) 1

/-- `ℚ[x] ≃ ℚ[X]`. -/
def polyEquiv : Ga ≃ₐ[ℚ] Polynomial ℚ :=
  (SymmetricAlgebra.equivMvPolynomial (Basis.singleton Unit ℚ)).trans
    (MvPolynomial.uniqueAlgEquiv ℚ Unit)

theorem polyEquiv_symm_X : polyEquiv.symm Polynomial.X = gen := by
  refine (AlgEquiv.symm_apply_eq _).mpr ?_
  have h : gen = SymmetricAlgebra.ι ℚ ℚ (Basis.singleton Unit ℚ ()) := by
    rw [Basis.singleton_apply]; rfl
  rw [h, polyEquiv, AlgEquiv.trans_apply, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  simp

/-- The monomial basis `xⁿ` of `ℚ[x]`. -/
def powBasis : Basis ℕ ℚ Ga :=
  (Polynomial.basisMonomials ℚ).map polyEquiv.symm.toLinearEquiv

theorem powBasis_apply (n : ℕ) : powBasis n = gen ^ n := by
  rw [powBasis, Basis.map_apply, Polynomial.coe_basisMonomials]
  simp only [← Polynomial.X_pow_eq_monomial, AlgEquiv.toLinearEquiv_apply, map_pow,
    polyEquiv_symm_X]

theorem comul_gen_pow (n : ℕ) : comul (R := ℚ) (gen ^ n) =
    ∑ m ∈ antidiagonal n, n.choose m.1 • ((gen ^ m.1) ⊗ₜ[ℚ] (gen ^ m.2)) := by
  rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, comul_gen,
    (Commute.all _ _).add_pow']
  simp [Algebra.TensorProduct.tmul_pow]

theorem counit_gen_pow (n : ℕ) : counit (R := ℚ) (gen ^ n) = 0 ^ n := by
  rw [← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply, counit_gen]

/-- The value `μ(xᵃ ⊗ xᵇ) = δ_{ab} a! xᵃ` of the multiplication of `𝔾ₐ` on monomials. -/
def muVal (a b : ℕ) : Ga := if a = b then a.factorial • gen ^ a else 0

/-- The linear map `μ : ℚ[x] ⊗ ℚ[x] → ℚ[x]`, `xᵃ ⊗ xᵇ ↦ δ_{ab} a! xᵃ`. -/
def muLin : Ga ⊗[ℚ] Ga →ₗ[ℚ] Ga :=
  (powBasis.tensorProduct powBasis).constr ℚ fun ab => muVal ab.1 ab.2

theorem muLin_tmul (a b : ℕ) : muLin ((gen ^ a) ⊗ₜ[ℚ] (gen ^ b)) = muVal a b := by
  rw [← powBasis_apply, ← powBasis_apply, ← Basis.tensorProduct_apply, muLin, Basis.constr_basis]

theorem muVal_mul_muVal (i j k l : ℕ) : muVal i k * muVal j l =
    if (i, j) = (k, l) then (i.factorial * j.factorial) • gen ^ (i + j) else 0 := by
  by_cases h : (i, j) = (k, l)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    simp only [muVal, ↓reduceIte, nsmul_eq_mul, Nat.cast_mul, pow_add]
    ring
  · rw [if_neg h]
    rcases not_and_or.mp (mt Prod.ext_iff.mpr h) with h' | h' <;> simp [muVal, h']

theorem muVal_tmul_muVal (i j k l : ℕ) : muVal i k ⊗ₜ[ℚ] muVal j l =
    if (i, j) = (k, l) then (i.factorial * j.factorial) • ((gen ^ i) ⊗ₜ[ℚ] (gen ^ j)) else 0 := by
  by_cases h : (i, j) = (k, l)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    simp only [muVal, ↓reduceIte]
    rw [tmul_smul, ← smul_tmul', smul_smul, mul_comm]
  · rw [if_neg h]
    rcases not_and_or.mp (mt Prod.ext_iff.mpr h) with h' | h' <;> simp [muVal, h']

theorem choose_mul_factorials {a : ℕ} {m : ℕ × ℕ} (hm : m ∈ antidiagonal a) :
    a.choose m.1 * (m.1.factorial * m.2.factorial) = a.factorial := by
  obtain ⟨i, j⟩ := m
  rw [mem_antidiagonal] at hm
  subst hm
  rw [← mul_assoc, Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial]

theorem counit_muVal (a b : ℕ) : counit (R := ℚ) (muVal a b) =
    counit (R := ℚ) ((gen ^ a) ⊗ₜ[ℚ] (gen ^ b)) := by
  rw [TensorProduct.counit_tmul, counit_gen_pow, counit_gen_pow]
  by_cases h : a = b
  · subst h; cases a <;> simp [muVal, counit_gen]
  · rw [muVal, if_neg h, map_zero]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [zero_pow (Ne.symm h)]
    · simp [zero_pow ha.ne']

theorem map_muLin_tmul (c d : ℕ) (m n : ℕ × ℕ) : TensorProduct.map muLin muLin
    (AlgebraTensorModule.tensorTensorTensorComm ℚ ℚ ℚ ℚ Ga Ga Ga Ga
      ((c • ((gen ^ m.1) ⊗ₜ[ℚ] (gen ^ m.2))) ⊗ₜ[ℚ] (d • ((gen ^ n.1) ⊗ₜ[ℚ] (gen ^ n.2))))) =
    (c * d) • (muVal m.1 n.1 ⊗ₜ[ℚ] muVal m.2 n.2) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ c, ← Nat.cast_smul_eq_nsmul ℚ d, smul_tmul_smul, map_smul,
    map_smul, AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, muLin_tmul,
    muLin_tmul, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul]

theorem comul_muVal (a b : ℕ) : comul (R := ℚ) (muVal a b) =
    TensorProduct.map muLin muLin (comul (R := ℚ) ((gen ^ a) ⊗ₜ[ℚ] (gen ^ b))) := by
  rw [TensorProduct.comul_tmul, comul_gen_pow, comul_gen_pow, sum_tmul]
  simp only [tmul_sum, map_sum, map_muLin_tmul, muVal_tmul_muVal, Prod.mk.eta, smul_ite,
    smul_zero]
  by_cases h : a = b
  · subst h
    simp only [sum_ite_eq, muVal, ↓reduceIte, map_nsmul, comul_gen_pow, smul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [if_pos hm, smul_smul, smul_smul, ← choose_mul_factorials hm]
    congr 1
    ring
  · rw [muVal, if_neg h, map_zero]
    refine (sum_eq_zero fun m hm => sum_eq_zero fun n hn => ?_).symm
    rw [if_neg]
    rintro rfl
    exact h ((mem_antidiagonal.mp hm).symm.trans (mem_antidiagonal.mp hn))

/-- `μ : ℚ[x] ⊗ ℚ[x] → ℚ[x]` is a coalgebra map. -/
def muCoalgHom : Ga ⊗[ℚ] Ga →ₗc[ℚ] Ga where
  toLinearMap := muLin
  counit_comp := (powBasis.tensorProduct powBasis).ext fun ab => by
    rw [Basis.tensorProduct_apply, powBasis_apply, powBasis_apply, LinearMap.comp_apply,
      muLin_tmul]
    exact counit_muVal _ _
  map_comp_comul := (powBasis.tensorProduct powBasis).ext fun ab => by
    rw [Basis.tensorProduct_apply, powBasis_apply, powBasis_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, muLin_tmul]
    exact (comul_muVal _ _).symm

theorem muLin_one_tmul : muLin ∘ₗ TensorProduct.mk ℚ Ga Ga 1 =
    Algebra.linearMap ℚ Ga ∘ₗ counit := powBasis.ext fun b => by
  rw [powBasis_apply, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    ← pow_zero gen, muLin_tmul, counit_gen_pow]
  cases b <;> simp [muVal]

theorem muLin_tmul_one : muLin ∘ₗ (TensorProduct.mk ℚ Ga Ga).flip 1 =
    Algebra.linearMap ℚ Ga ∘ₗ counit := powBasis.ext fun b => by
  rw [powBasis_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, ← pow_zero gen, muLin_tmul, counit_gen_pow]
  cases b <;> simp [muVal]

theorem mul'_map_tmul_right (c i j : ℕ) (n : ℕ × ℕ) : LinearMap.mul' ℚ Ga
    (TensorProduct.map muLin muLin (TensorProduct.tensorTensorTensorComm ℚ Ga Ga Ga Ga
      (((gen ^ i) ⊗ₜ[ℚ] (gen ^ j)) ⊗ₜ[ℚ] (c • ((gen ^ n.1) ⊗ₜ[ℚ] (gen ^ n.2)))))) =
    c • (muVal i n.1 * muVal j n.2) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ c, tmul_smul, map_smul, map_smul, map_smul,
    TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
    muLin_tmul, muLin_tmul, Nat.cast_smul_eq_nsmul]

theorem mul'_map_tmul_left (c i j : ℕ) (m : ℕ × ℕ) : LinearMap.mul' ℚ Ga
    (TensorProduct.map muLin muLin (TensorProduct.tensorTensorTensorComm ℚ Ga Ga Ga Ga
      ((c • ((gen ^ m.1) ⊗ₜ[ℚ] (gen ^ m.2))) ⊗ₜ[ℚ] ((gen ^ i) ⊗ₜ[ℚ] (gen ^ j))))) =
    c • (muVal m.1 i * muVal m.2 j) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ c, ← smul_tmul', map_smul, map_smul, map_smul,
    TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
    muLin_tmul, muLin_tmul, Nat.cast_smul_eq_nsmul]

theorem muLin_mul_tmul : muLin ∘ₗ LinearMap.rTensor Ga (LinearMap.mul' ℚ Ga) =
    LinearMap.mul' ℚ Ga ∘ₗ TensorProduct.map muLin muLin ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ Ga Ga Ga Ga).toLinearMap ∘ₗ
        LinearMap.lTensor (Ga ⊗[ℚ] Ga) (comul (R := ℚ)) :=
  ((powBasis.tensorProduct powBasis).tensorProduct powBasis).ext fun ⟨⟨i, j⟩, b⟩ => by
    simp only [Basis.tensorProduct_apply, powBasis_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, ← pow_add,
      muLin_tmul, comul_gen_pow, tmul_sum, map_sum, LinearEquiv.coe_coe, mul'_map_tmul_right,
      muVal_mul_muVal, Prod.mk.eta, smul_ite, smul_zero, sum_ite_eq, mem_antidiagonal]
    by_cases h : i + j = b
    · rw [if_pos h, muVal, if_pos h, smul_smul,
        choose_mul_factorials (a := b) (m := (i, j)) (mem_antidiagonal.mpr h), h]
    · rw [if_neg h, muVal, if_neg h]

theorem muLin_tmul_mul : muLin ∘ₗ LinearMap.lTensor Ga (LinearMap.mul' ℚ Ga) =
    LinearMap.mul' ℚ Ga ∘ₗ TensorProduct.map muLin muLin ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ Ga Ga Ga Ga).toLinearMap ∘ₗ
        LinearMap.rTensor (Ga ⊗[ℚ] Ga) (comul (R := ℚ)) :=
  (powBasis.tensorProduct (powBasis.tensorProduct powBasis)).ext fun ⟨a, ⟨i, j⟩⟩ => by
    simp only [Basis.tensorProduct_apply, powBasis_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, ← pow_add,
      muLin_tmul, comul_gen_pow, sum_tmul, map_sum, LinearEquiv.coe_coe, mul'_map_tmul_left,
      muVal_mul_muVal, Prod.mk.eta, smul_ite, smul_zero, sum_ite_eq', mem_antidiagonal]
    by_cases h : i + j = a
    · rw [if_pos h, muVal, if_pos h.symm, smul_smul,
        choose_mul_factorials (a := a) (m := (i, j)) (mem_antidiagonal.mpr h), h]
    · rw [if_neg h, muVal, if_neg (Ne.symm h)]

/-- The multiplication `𝔾ₐ × 𝔾ₐ → 𝔾ₐ` as a bilinear map of Hopf algebras
`μ : ℚ[x] ⊗ ℚ[x] → ℚ[x]`, `μ(xᵃ ⊗ xᵇ) = δ_{ab} a! xᵃ` (so `μ(x ⊗ x) = x`), on the connected Hopf
algebra `ℚ[x]` of the additive group (`x` primitive); dually, multiplication of the formal
additive group.
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
def gaMulBilinearHom : Bialgebra.BilinearHom ℚ Ga Ga Ga where
  toCoalgHom := muCoalgHom
  map_one_tmul y := LinearMap.congr_fun muLin_one_tmul y
  map_tmul_one x := LinearMap.congr_fun muLin_tmul_one x
  map_mul_tmul x x' y := LinearMap.congr_fun muLin_mul_tmul ((x ⊗ₜ x') ⊗ₜ y)
  map_tmul_mul x y y' := LinearMap.congr_fun muLin_tmul_mul (x ⊗ₜ (y ⊗ₜ y'))

/-- `μ(x ⊗ x) = x`: the bilinear map is not the trivial one `x ⊗ y ↦ ε(x) ε(y)`. -/
theorem gaMulBilinearHom_gen_gen :
    gaMulBilinearHom.toCoalgHom (gen ⊗ₜ[ℚ] gen) = gen := by
  have h := muLin_tmul 1 1
  simp only [pow_one] at h
  exact h.trans (by simp [muVal])

end HT.Witnesses.RingTheory.HopfAlgebra.Dieudonne.Connected
