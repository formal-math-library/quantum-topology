import Canon.Algebra.Lie.AdInvariantForm
import Canon.LieSuper.Form
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

namespace LinearMap.BilinForm

universe u v

section

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The second form of the definition: `⟨⁅x, z⁆, y⟩ = ⟨x, ⁅z, y⁆⟩` for all `x`, `y`, `z`. -/
theorem isAdInvariant_iff_lie_right (B : LinearMap.BilinForm R L) :
    B.IsAdInvariant ↔ ∀ x y z : L, B ⁅x, z⁆ y = B x ⁅z, y⁆ := by
  refine forall₃_congr fun x y z => ?_
  rw [← lie_skew z x, map_neg, LinearMap.neg_apply, neg_add_eq_zero, eq_comm]

/-- Ad-invariance is Mathlib's invariance of a form on a Lie module, for the adjoint module. -/
theorem isAdInvariant_iff_lieInvariant (B : LinearMap.BilinForm R L) :
    B.IsAdInvariant ↔ B.lieInvariant L := by
  constructor
  · intro h z x y
    exact eq_neg_of_add_eq_zero_left (h x y z)
  · intro h x y z
    rw [h z x y, neg_add_cancel]

/-- Link with the invariant forms of Lie superalgebras: a Lie superalgebra structure on `L` whose
bracket is the Lie bracket has the ad-invariant forms as its invariant forms. -/
theorem isInvariantForm_iff_isAdInvariant (g : LieSuperalgebraB R L)
    (hg : ∀ x y : L, g.bracket x y = ⁅x, y⁆) (B : LinearMap.BilinForm R L) :
    g.IsInvariantForm B ↔ B.IsAdInvariant := by
  rw [isAdInvariant_iff_lie_right]
  constructor
  · intro h x y z
    have := h x z y
    rwa [hg, hg] at this
  · intro h x y z
    rw [hg, hg]
    exact h x z y

/-- The Killing form `⟨x, y⟩ = Tr (ad x ∘ ad y)` is ad-invariant. -/
theorem isAdInvariant_killingForm : (killingForm R L).IsAdInvariant :=
  (isAdInvariant_iff_lieInvariant _).2 (LieModule.traceForm_lieInvariant R L L)

/-- The zero form is ad-invariant. -/
theorem isAdInvariant_zero : (0 : LinearMap.BilinForm R L).IsAdInvariant := fun x y z => by
  simp only [LinearMap.zero_apply, add_zero]

/-- The sum of two ad-invariant forms is ad-invariant. -/
theorem IsAdInvariant.add {B C : LinearMap.BilinForm R L} (hB : B.IsAdInvariant)
    (hC : C.IsAdInvariant) : (B + C).IsAdInvariant := fun x y z => by
  have h1 := hB x y z
  have h2 := hC x y z
  simp only [LinearMap.add_apply]
  rw [add_add_add_comm, h1, h2, add_zero]

/-- A scalar multiple of an ad-invariant form is ad-invariant. -/
theorem IsAdInvariant.smul {B : LinearMap.BilinForm R L} (hB : B.IsAdInvariant) (c : R) :
    (c • B).IsAdInvariant := fun x y z => by
  simp only [LinearMap.smul_apply, ← smul_add, hB x y z, smul_zero]

/-- On an abelian Lie algebra every bilinear form is ad-invariant. -/
theorem isAdInvariant_of_isLieAbelian [IsLieAbelian L] (B : LinearMap.BilinForm R L) :
    B.IsAdInvariant := fun x y z => by
  rw [trivial_lie_zero, trivial_lie_zero, map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- For an ad-invariant form, `⟨⁅x, y⁆, z⟩ = ⟨x, ⁅y, z⁆⟩`. -/
theorem IsAdInvariant.apply_lie_left {B : LinearMap.BilinForm R L} (hB : B.IsAdInvariant)
    (x y z : L) : B ⁅x, y⁆ z = B x ⁅y, z⁆ :=
  (isAdInvariant_iff_lie_right B).1 hB x z y

/-- The elements orthogonal to everything, for an ad-invariant form, are stable under brackets. -/
theorem IsAdInvariant.lie_mem_radical {B : LinearMap.BilinForm R L} (hB : B.IsAdInvariant)
    {x : L} (hx : ∀ y, B x y = 0) (z y : L) : B ⁅z, x⁆ y = 0 := by
  have h := hB x y z
  rwa [hx, add_zero] at h

end

section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The trace form `⟨X, Y⟩ = Tr (X Y)` on square matrices, as a bilinear form. -/
def matrixTraceForm (n : ℕ) : LinearMap.BilinForm ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  LinearMap.mk₂ ℚ (fun X Y => Matrix.trace (X * Y))
    (fun X X' Y => by rw [add_mul, Matrix.trace_add])
    (fun c X Y => by rw [Matrix.smul_mul, Matrix.trace_smul])
    (fun X Y Y' => by rw [mul_add, Matrix.trace_add])
    (fun c X Y => by rw [Matrix.mul_smul, Matrix.trace_smul])

/-- The transposed trace form `⟨X, Y⟩ = Tr (X Yᵀ)` on square matrices: the sum of the products of
the entries. -/
def matrixDotForm (n : ℕ) : LinearMap.BilinForm ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  LinearMap.mk₂ ℚ (fun X Y => Matrix.trace (X * Y.transpose))
    (fun X X' Y => by rw [add_mul, Matrix.trace_add])
    (fun c X Y => by rw [Matrix.smul_mul, Matrix.trace_smul])
    (fun X Y Y' => by rw [Matrix.transpose_add, mul_add, Matrix.trace_add])
    (fun c X Y => by rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul])

/-- The trace form of the matrix Lie algebra `𝔤𝔩ₙ(ℚ)` is ad-invariant. -/
theorem isAdInvariant_matrixTraceForm (n : ℕ) : (matrixTraceForm n).IsAdInvariant := fun X Y Z => by
  change Matrix.trace ((Z * X - X * Z) * Y) + Matrix.trace (X * (Z * Y - Y * Z)) = 0
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc Z X Y,
    Matrix.trace_mul_comm Z (X * Y), Matrix.mul_assoc X Y Z, Matrix.mul_assoc X Z Y]
  ring

/-- The entrywise dot product on `𝔤𝔩₂(ℚ)` is not ad-invariant: with `Z = E₁₁`, `X = Y = E₁₂` the
defining sum is `1`. -/
theorem not_isAdInvariant_matrixDotForm : ¬ (matrixDotForm 2).IsAdInvariant := by
  intro h
  have key := h !![0, 1; 0, 0] !![0, 1; 0, 0] !![1, 0; 0, 0]
  change Matrix.trace ((!![1, 0; 0, 0] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, 0] :
      Matrix (Fin 2) (Fin 2) ℚ) * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).transpose) +
    Matrix.trace ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) *
      (!![1, 0; 0, 0] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, 0] :
        Matrix (Fin 2) (Fin 2) ℚ).transpose) = 0 at key
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at key
  norm_num at key

end

end LinearMap.BilinForm
