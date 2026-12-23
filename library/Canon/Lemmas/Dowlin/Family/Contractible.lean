/-
Contractible families, and homotopy equivalences from contractible cones.
-/
import Canon.Lemmas.Dowlin.Family.Iterate
import Canon.Lemmas.Dowlin.Family.Operations
import Canon.Lemmas.Dowlin.PairFactorisation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Contractible families

A family is contractible if each of its matrices anticommutes with some matrix up to the
identity.  The operations on families keep this property, with no condition on the homotopy; a
family morphism with contractible cone gives, when no block is left, a homotopy equivalence
(`Dowlin.homotopyEquivalenceOfContractible`).

## Main declarations

* `Dowlin.Family.IsContractible`, and its preservation by the operations.
* `Dowlin.homotopyEquivalenceOfContractible`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

/-- A homotopy up to a square-zero error `N` becomes one on the nose: the error commutes with an
element of central square. -/
theorem exists_homotopy_of_sq_zero {A : Type*} [Ring A] {M H N w : A} (hM : M * M = w)
    (hw : ∀ a, Commute w a) (hH : M * H + H * M = 1 + N) (hN : N * N = 0) :
    ∃ h, M * h + h * M = 1 := by
  have hu : M * (1 + N) = (1 + N) * M := by
    rw [← hH, mul_add, add_mul, ← mul_assoc, mul_assoc H M M, hM, (hw H).eq, add_comm, ← mul_assoc]
  rw [mul_add, add_mul, mul_one, one_mul, add_right_inj] at hu
  refine ⟨H * (1 - N), ?_⟩
  have hc : (1 - N) * M = M * (1 - N) := by rw [sub_mul, mul_sub, hu, one_mul, mul_one]
  calc M * (H * (1 - N)) + H * (1 - N) * M = (M * H + H * M) * (1 - N) := by
        rw [mul_assoc H, hc]; noncomm_ring
    _ = 1 := by rw [hH]; noncomm_ring; simp [hN]

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : Family R m ι} (κ : R)

/-- Every matrix of the family anticommutes with some matrix up to the identity. -/
def IsContractible (F : Family R m ι) : Prop :=
  ∀ c, ∃ h, F.mat c * h + h * F.mat c = 1

/-- The values of a contractible family are contractible. -/
theorem IsContractible.exists_evalMat (hF : F.IsContractible) (j : Fin m) (c : Fin m → Bool)
    (b : Bool) : ∃ h, F.evalMat κ j c b * h + h * F.evalMat κ j c b = 1 := by
  obtain ⟨h, hh⟩ := hF (update c j b)
  refine ⟨h.map (substVar j (C (κ * F.slope j (!b)))), ?_⟩
  have := congrArg (fun A : Matrix ι ι (MvPolynomial (Fin m) R) =>
    A.map (substVar j (C (κ * F.slope j (!b))))) hh
  simpa only [Matrix.map_add _ (map_add _), Matrix.map_mul,
    Matrix.map_one _ (map_zero _) (map_one _), evalMat] using this

/-- A renamed contractible family is contractible. -/
theorem IsContractible.reindex (hF : F.IsContractible) {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') : (F.reindex e).IsContractible := fun c => by
  obtain ⟨h, hh⟩ := hF c
  refine ⟨h.submatrix e.symm e.symm, ?_⟩
  show (F.mat c).submatrix e.symm e.symm * _ + _ * (F.mat c).submatrix e.symm e.symm = 1
  rw [submatrix_mul_equiv, submatrix_mul_equiv, ← submatrix_one_equiv (e := e.symm), ← hh]
  rfl

/-- The negative of a contractible family is contractible. -/
theorem IsContractible.negFamily (hF : F.IsContractible) : F.negFamily.IsContractible :=
  fun c => by
    obtain ⟨h, hh⟩ := hF c
    exact ⟨-h, by simpa [Family.negFamily] using hh⟩

/-- A contractible family with the signs of its basis changed is contractible. -/
theorem IsContractible.twist (hF : F.IsContractible) (u : ι → R) (hu : ∀ x, u x * u x = 1) :
    (F.twist u hu).IsContractible := fun c => by
  obtain ⟨h, hh⟩ := hF c
  set D : Matrix ι ι (MvPolynomial (Fin m) R) := diagonal fun x => C (u x) with hD
  have hd : D * D = 1 := by simp [hD, ← C_mul, hu]
  refine ⟨D * h * D, ?_⟩
  calc D * F.mat c * D * (D * h * D) + D * h * D * (D * F.mat c * D)
      = D * F.mat c * (D * D) * h * D + D * h * (D * D) * F.mat c * D := by noncomm_ring
    _ = D * (F.mat c * h + h * F.mat c) * D := by rw [hd]; noncomm_ring
    _ = 1 := by rw [hh, mul_one, hd]

/-- The value at a choice of a contractible family is contractible. -/
theorem IsContractible.evalAt (hF : F.IsContractible) (j : Fin m) (b : Bool) :
    (F.evalAt κ j b).IsContractible := fun c => hF.exists_evalMat κ j c b

/-- The extension of a contractible family by a pair is contractible. -/
theorem IsContractible.pair (hF : F.IsContractible) (f g : R) :
    (F.pair f g).IsContractible := fun c => by
  obtain ⟨h, hh⟩ := hF c
  refine ⟨fromBlocks h 0 0 (-h), ?_⟩
  rw [Family.pair]
  simp only [fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one, mul_zero, zero_mul, add_zero,
    zero_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, neg_neg, smul_neg,
    smul_zero, neg_zero, add_zero, zero_add, neg_add_cancel, add_neg_cancel, hh]

/-- The cone at a block of a contractible family is contractible. -/
theorem IsContractible.cone (hF : F.IsContractible) (j : Fin m) :
    (F.cone κ j).IsContractible := fun c => by
  obtain ⟨hf, hhf⟩ := hF.exists_evalMat κ j c false
  obtain ⟨ht, hht⟩ := hF.exists_evalMat κ j c true
  refine exists_homotopy_of_sq_zero ((F.cone κ j).sq c) (fun A => (Commute.one_left A).smul_left _)
    (H := fromBlocks (-hf) 0 0 ht)
    (N := fromBlocks 0 (F.edgeMap κ j c * ht - hf * F.edgeMap κ j c) 0 0) ?_ ?_
  · simp only [Family.cone, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one, mul_zero,
      zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg, hhf, hht, sub_eq_add_neg, neg_zero]
  · simp [fromBlocks_multiply, ← fromBlocks_zero]

end Family

section Equivalence

variable {R : Type*} [CommRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ]
  [DecidableEq τ]

/-- **A chain map with contractible cone is a homotopy equivalence**, rows indexed by the
source. -/
noncomputable def homotopyEquivalenceOfContractible (A : Matrix σ σ R) (Φ : Matrix σ τ R)
    (B : Matrix τ τ R) (hΦ : A * Φ = Φ * B) (h : Matrix (σ ⊕ τ) (σ ⊕ τ) R)
    (hh : fromBlocks A Φ 0 (-B) * h + h * fromBlocks A Φ 0 (-B) = 1) :
    LinearMap.HomotopyEquivalence (Matrix.vecMulLinear A) (Matrix.vecMulLinear B) := by
  have hb : fromBlocks A Φ 0 (-B) * fromBlocks h.toBlocks₁₁ h.toBlocks₁₂ h.toBlocks₂₁ h.toBlocks₂₂ +
      fromBlocks h.toBlocks₁₁ h.toBlocks₁₂ h.toBlocks₂₁ h.toBlocks₂₂ * fromBlocks A Φ 0 (-B) =
        1 := by
    rw [fromBlocks_toBlocks]
    exact hh
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one,
    fromBlocks_inj] at hb
  obtain ⟨h₁₁, -, h₂₁, h₂₂⟩ := hb
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.neg_mul,
    Matrix.mul_neg] at h₁₁ h₂₁ h₂₂
  exact
    { toMap := Φ.vecMulLinear
      invMap := h.toBlocks₂₁.vecMulLinear
      homotopy := (-h.toBlocks₁₁).vecMulLinear
      homotopy' := h.toBlocks₂₂.vecMulLinear
      toMap_comm := fun v => by simp [vecMul_vecMul, hΦ]
      invMap_comm := fun v => by
        simp [vecMul_vecMul, show h.toBlocks₂₁ * A = B * h.toBlocks₂₁ by
          linear_combination (norm := noncomm_ring) h₂₁]
      invMap_toMap := fun v => by
        simp only [vecMulLinear_apply, vecMul_vecMul, ← vecMul_add]
        conv_rhs => arg 1; rw [← vecMul_one v]
        rw [← vecMul_add, ← h₁₁]
        congr 1
        noncomm_ring
      toMap_invMap := fun v => by
        simp only [vecMulLinear_apply, vecMul_vecMul, ← vecMul_add]
        conv_rhs => arg 1; rw [← vecMul_one v]
        rw [← vecMul_add, ← h₂₂]
        congr 1
        abel }

end Equivalence

end Dowlin
