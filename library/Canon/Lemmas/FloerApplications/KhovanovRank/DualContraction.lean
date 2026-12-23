/-
Homotopy equivalences from square roots of an infinitesimal.
-/
import Canon.Lemmas.Dowlin.PairFactorisation
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# Contraction by an infinitesimal

In characteristic two let a matrix over the dual numbers square to `ε`, with constant part upper
triangular for a splitting of the indices in two.  The infinitesimal part contracts the constant
part, so the two diagonal blocks of the constant part are homotopy equivalent
(`FarFloer.KhovanovRank.exists_homotopyEquivalence_of_mul_self_eq_eps`).

## Main declarations

* `LinearMap.HomotopyEquivalence.trans`: composition of homotopy equivalences.
* `FarFloer.KhovanovRank.exists_homotopyEquivalence_of_mul_self_eq_eps`.
-/

open Matrix TrivSqZeroExt

namespace LinearMap.HomotopyEquivalence

variable {R M M' M'' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M''] {D : M →ₗ[R] M} {D' : M' →ₗ[R] M'}
  {D'' : M'' →ₗ[R] M''}

/-- The composite of two homotopy equivalences. -/
def trans (e : HomotopyEquivalence D D') (e' : HomotopyEquivalence D' D'') :
    HomotopyEquivalence D D'' where
  toMap := e'.toMap ∘ₗ e.toMap
  invMap := e.invMap ∘ₗ e'.invMap
  homotopy := e.homotopy + e.invMap ∘ₗ e'.homotopy ∘ₗ e.toMap
  homotopy' := e'.homotopy' + e'.toMap ∘ₗ e.homotopy' ∘ₗ e'.invMap
  toMap_comm v := by simp [e'.toMap_comm, e.toMap_comm]
  invMap_comm v := by simp [e.invMap_comm, e'.invMap_comm]
  invMap_toMap v := by
    simp only [comp_apply, add_apply, e'.invMap_toMap, map_add, e.invMap_toMap, e.invMap_comm,
      ← e.toMap_comm]
    abel
  toMap_invMap v := by
    simp only [comp_apply, add_apply, e.toMap_invMap, map_add, e'.toMap_invMap, e'.toMap_comm,
      ← e'.invMap_comm]
    abel

/-- The identity. -/
def refl (D : M →ₗ[R] M) : HomotopyEquivalence D D where
  toMap := LinearMap.id
  invMap := LinearMap.id
  homotopy := 0
  homotopy' := 0
  toMap_comm _ := rfl
  invMap_comm _ := rfl
  invMap_toMap v := by simp
  toMap_invMap v := by simp

end LinearMap.HomotopyEquivalence

namespace FarFloer.KhovanovRank

variable {R : Type*} [CommRing R] [CharP R 2] {T P Q : Type*} [Fintype T] [Fintype P] [Fintype Q]
  [DecidableEq T] [DecidableEq P] [DecidableEq Q]

/-- **Contraction by an infinitesimal.**  If `D * D = ε` and no entry of the constant part of `D`
goes from the second summand to the first, the two diagonal blocks of the constant part are
homotopy equivalent. -/
theorem exists_homotopyEquivalence_of_mul_self_eq_eps (D : Matrix T T (DualNumber R))
    (e : P ⊕ Q ≃ T) (hD : D * D = (DualNumber.eps : DualNumber R) • 1)
    (hlow : ∀ q p, (D (e (Sum.inr q)) (e (Sum.inl p))).fst = 0) :
    Nonempty (LinearMap.HomotopyEquivalence
      (Matrix.vecMulLinear ((D.map fst).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)))
      (Matrix.vecMulLinear ((D.map fst).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)))) := by
  set E : Matrix (P ⊕ Q) (P ⊕ Q) (DualNumber R) := D.submatrix e e with hE
  have hE2 : E * E = (DualNumber.eps : DualNumber R) • 1 := by
    rw [hE, submatrix_mul_equiv, hD]
    simp only [Matrix.smul_one_eq_diagonal, submatrix_diagonal_equiv, Function.comp_def]
  set E₀ : Matrix (P ⊕ Q) (P ⊕ Q) R := E.map fst with hE₀
  set E₁ : Matrix (P ⊕ Q) (P ⊕ Q) R := E.map snd
  have h₀ : E₀ * E₀ = 0 := by
    ext a b
    have h := congrArg (fun M : Matrix (P ⊕ Q) (P ⊕ Q) (DualNumber R) => (M a b).fst) hE2
    simpa [Matrix.mul_apply, E₀, fst_sum, DualNumber.fst_eps] using h
  have h₁ : E₀ * E₁ + E₁ * E₀ = 1 := by
    ext a b
    have h := congrArg (fun M : Matrix (P ⊕ Q) (P ⊕ Q) (DualNumber R) => (M a b).snd) hE2
    simp only [Matrix.mul_apply, snd_sum, DualNumber.snd_mul, Finset.sum_add_distrib] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine h.trans ?_
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  set A := E₀.toBlocks₁₁ with hA
  set B := E₀.toBlocks₁₂
  set C := E₀.toBlocks₂₂ with hC
  set P₁ := E₁.toBlocks₁₁
  set R₁ := E₁.toBlocks₂₁
  set B₁ := E₁.toBlocks₁₂
  set S₁ := E₁.toBlocks₂₂
  have hz : E₀.toBlocks₂₁ = 0 := Matrix.ext fun q p => hlow q p
  have e₀ : E₀ = fromBlocks A B 0 C := by rw [← hz, fromBlocks_toBlocks]
  have e₁ : E₁ = fromBlocks P₁ B₁ R₁ S₁ := (fromBlocks_toBlocks _).symm
  rw [e₀, e₁, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one,
    fromBlocks_inj] at h₁
  rw [e₀, fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at h₀
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h₀ h₁
  obtain ⟨k₁, -, k₃, k₄⟩ := h₁
  obtain ⟨-, l₂, -, -⟩ := h₀
  have hAB : A * B = B * C := by
    exact (eq_neg_of_add_eq_zero_left l₂).trans (Matrix.ext fun _ _ => CharTwo.neg_eq _)
  have hCR : C * R₁ = R₁ * A := by
    exact (eq_neg_of_add_eq_zero_left k₃).trans (Matrix.ext fun _ _ => CharTwo.neg_eq _)
  have hBR : B * R₁ = 1 + (P₁ * A + A * P₁) := by
    rw [← k₁]
    ext a b
    simp only [Matrix.add_apply]
    linear_combination (-(P₁ * A) a b - (A * P₁) a b) * CharTwo.two_eq_zero (R := R)
  have hRB : R₁ * B = 1 + (S₁ * C + C * S₁) := by
    rw [← k₄]
    ext a b
    simp only [Matrix.add_apply]
    linear_combination (-(S₁ * C) a b - (C * S₁) a b) * CharTwo.two_eq_zero (R := R)
  refine ⟨?_⟩
  show LinearMap.HomotopyEquivalence A.vecMulLinear C.vecMulLinear
  exact
    { toMap := B.vecMulLinear
      invMap := R₁.vecMulLinear
      homotopy := P₁.vecMulLinear
      homotopy' := S₁.vecMulLinear
      toMap_comm := fun v => by simp [Matrix.vecMul_vecMul, hAB]
      invMap_comm := fun v => by simp [Matrix.vecMul_vecMul, hCR]
      invMap_toMap := fun v => by
        simp [Matrix.vecMul_vecMul, hBR, Matrix.vecMul_add, Matrix.vecMul_one]
      toMap_invMap := fun v => by
        simp [Matrix.vecMul_vecMul, hRB, Matrix.vecMul_add, Matrix.vecMul_one] }

end FarFloer.KhovanovRank
