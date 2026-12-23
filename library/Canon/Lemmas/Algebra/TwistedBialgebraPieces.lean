import Canon.Algebra.TwistedBialgebra
import Canon.Lemmas.Algebra.DualNumberGrading

/-!
# The homogeneous components of a twisted bialgebra, and dual numbers in one degree

A graded algebra `B` with a linear map `Δ : B → B ⊗ B` gives a unit, products and coproducts
between its pieces (`TwistedBialgebra.pieceOne`, `TwistedBialgebra.pieceMul`,
`TwistedBialgebra.pieceComul`). For examples, the dual numbers with all their elements in degree
zero give such data too, without respecting the grading by the powers of `ε`
(`DualNumber.flatMul`, `DualNumber.flatComul`, `DualNumber.flatEquiv`).
-/

noncomputable section

open scoped TensorProduct DirectSum DualNumber

namespace TwistedBialgebra

variable {R : Type*} [CommRing R] {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- The projection to a piece. -/
def pieceProj (n : Γ) : B →ₗ[R] ℬ n :=
  DirectSum.component R Γ (fun i => ℬ i) n ∘ₗ (DirectSum.decomposeLinearEquiv ℬ).toLinearMap

/-- The unit in degree zero. -/
def pieceOne : ℬ 0 :=
  ⟨1, SetLike.GradedOne.one_mem⟩

/-- The product of two pieces. -/
def pieceMul (m n : Γ) : ℬ m →ₗ[R] ℬ n →ₗ[R] ℬ (m + n) :=
  LinearMap.mk₂ R (fun x y => ⟨(x : B) * y, SetLike.GradedMul.mul_mem x.2 y.2⟩)
    (fun x x' y => Subtype.ext (add_mul (x : B) x' y))
    (fun c x y => Subtype.ext (smul_mul_assoc c (x : B) y))
    (fun x y y' => Subtype.ext (mul_add (x : B) y y'))
    (fun c x y => Subtype.ext (mul_smul_comm c (x : B) y))

/-- The component of `Δ` in two degrees, on the piece of their sum. -/
def pieceComul (Δ : B →ₗ[R] B ⊗[R] B) (m n : Γ) : ℬ (m + n) →ₗ[R] ℬ m ⊗[R] ℬ n :=
  TensorProduct.map (pieceProj ℬ m) (pieceProj ℬ n) ∘ₗ Δ ∘ₗ (ℬ (m + n)).subtype

end TwistedBialgebra

namespace DualNumber

/-- All dual numbers in degree zero, nothing in the others. -/
def flat (n : ℕ) : Submodule ℚ ℚ[ε] :=
  if n = 0 then ⊤ else ⊥

/-- Membership in the pieces of `DualNumber.flat`. -/
theorem mem_flat {n : ℕ} {x : ℚ[ε]} : x ∈ flat n ↔ (n ≠ 0 → x = 0) := by
  unfold flat
  split_ifs with h <;> simp [h]

/-- Elements of positive degree are zero. -/
theorem eq_zero_flat {n : ℕ} (hn : n ≠ 0) (x : flat n) : x = 0 :=
  Subtype.ext (mem_flat.1 x.2 hn)

/-- The unit. -/
def flatOne : flat 0 :=
  ⟨1, mem_flat.2 fun h => absurd rfl h⟩

/-- The product. -/
def flatMul (m n : ℕ) : flat m →ₗ[ℚ] flat n →ₗ[ℚ] flat (m + n) :=
  LinearMap.mk₂ ℚ (fun x y => ⟨(x : ℚ[ε]) * y, mem_flat.2 fun h => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [mem_flat.1 y.2 (by simpa using h), mul_zero]
      · rw [mem_flat.1 x.2 hm.ne', zero_mul]⟩)
    (fun x x' y => Subtype.ext (add_mul (x : ℚ[ε]) x' y))
    (fun c x y => Subtype.ext (smul_mul_assoc c (x : ℚ[ε]) y))
    (fun x y y' => Subtype.ext (mul_add (x : ℚ[ε]) y y'))
    (fun c x y => Subtype.ext (mul_smul_comm c (x : ℚ[ε]) y))

/-- Everything goes to degree zero. -/
def flatProj (n : ℕ) : ℚ[ε] →ₗ[ℚ] flat n where
  toFun x := if h : n = 0 then ⟨x, mem_flat.2 fun h' => absurd h h'⟩ else 0
  map_add' x y := by split_ifs <;> first | rfl | simp
  map_smul' c x := by split_ifs <;> first | rfl | simp

/-- The coproduct. -/
def flatComul (m n : ℕ) : flat (m + n) →ₗ[ℚ] flat m ⊗[ℚ] flat n :=
  TensorProduct.map (flatProj m) (flatProj n) ∘ₗ primitiveComul ℚ ∘ₗ (flat (m + n)).subtype

/-- The dual numbers are their degree zero piece. -/
def flatEquiv : (⨁ n, flat n) ≃ₗ[ℚ] ℚ[ε] :=
  LinearEquiv.ofLinearMap (DirectSum.toModule ℚ ℕ _ fun n => (flat n).subtype)
    (DirectSum.lof ℚ ℕ (fun n => flat n) 0 ∘ₗ flatProj 0)
    (LinearMap.ext fun x => by simp [flatProj])
    (DirectSum.linearMap_ext ℚ fun n => LinearMap.ext fun x => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [flatProj]
      · rw [eq_zero_flat hn.ne' x]
        simp)

/-- The inverse of the identification, in degree `n`. -/
theorem component_flatEquiv_symm (n : ℕ) :
    DirectSum.component ℚ ℕ (fun i => flat i) n ∘ₗ flatEquiv.symm.toLinearMap = flatProj n := by
  refine LinearMap.ext fun x => ?_
  change DirectSum.component ℚ ℕ (fun i => flat i) n
    (DirectSum.lof ℚ ℕ (fun i => flat i) 0 (flatProj 0 x)) = flatProj n x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [DirectSum.component.lof_self]
  · rw [DirectSum.component.of, dif_neg hn.ne]
    simp [flatProj, hn.ne']

end DualNumber

end
