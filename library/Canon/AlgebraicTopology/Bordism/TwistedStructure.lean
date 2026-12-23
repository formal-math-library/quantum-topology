import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Stable
import Mathlib.LinearAlgebra.Matrix.Kronecker

universe u v w

open ContinuousMap Topology Matrix Kronecker

noncomputable section

namespace TwistedProduct

/-- Pairs `(x₁, x₂) ∈ A₁ × A₂` with the twisted group law `(x₁+y₁, x₂+y₂+μ x₁ y₁)` of (10.10).
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §10, (10.9)-(10.10).
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
@[ext]
structure Classes {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] (μ : A₁ →+ A₁ →+ A₂) where
  /-- The degree-one class `x₁`. -/
  fst : A₁
  /-- The degree-two class `x₂`. -/
  snd : A₂

variable {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] (μ : A₁ →+ A₁ →+ A₂)

/-- The twisted group law; the inverse is `(-x₁, -x₂ + μ x₁ x₁)`. Any biadditive `μ` gives a group.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §10, (10.9)-(10.10).
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
instance : Group (Classes μ) where
  mul x y := ⟨x.fst + y.fst, x.snd + y.snd + μ x.fst y.fst⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.fst, -x.snd + μ x.fst x.fst⟩
  mul_assoc x y z := by
    refine Classes.ext (add_assoc _ _ _) ?_
    change x.snd + y.snd + μ x.fst y.fst + z.snd + μ (x.fst + y.fst) z.fst =
      x.snd + (y.snd + z.snd + μ y.fst z.fst) + μ x.fst (y.fst + z.fst)
    simp only [map_add, AddMonoidHom.add_apply]; abel
  one_mul x := Classes.ext (zero_add _) (by
    change 0 + x.snd + μ 0 x.fst = x.snd
    simp only [zero_add, map_zero, AddMonoidHom.zero_apply, add_zero])
  mul_one x := Classes.ext (add_zero _) (by
    change x.snd + 0 + μ x.fst 0 = x.snd
    simp only [add_zero, map_zero])
  inv_mul_cancel x := Classes.ext (neg_add_cancel _) (by
    change -x.snd + μ x.fst x.fst + x.snd + μ (-x.fst) x.fst = 0
    simp only [map_neg, AddMonoidHom.neg_apply]; abel)

end TwistedProduct

/-- `Gr_k(ℝ^ι) × Gr_l(ℝ^ι) → Gr_{kl}(ℝ^ι ⊗ ℝ^ι)`, `(P, Q) ↦ P ⊗ Q`, classifying the tensor product
of the tautological bundles; `k = 1`, `l = 3` is `BO(1) × BSO(3) → BO(3)` at a finite stage.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 130, prose.
Catalogue: qt-con-the-equivalence-bo-1-bso-3-bo-3-and-stiefel-whitney-notation. -/
def Matrix.grassmannianKronecker (ι : Type) [Fintype ι] (k l : ℤ) :
    C(grassmannian ι k × grassmannian ι l, grassmannian (ι × ι) (k * l)) where
  toFun x := ⟨x.1.1 ⊗ₖ x.2.1, by
    obtain ⟨⟨hPt, hPi, hPr⟩, ⟨hQt, hQi, hQr⟩⟩ := And.intro x.1.2 x.2.2
    refine ⟨by rw [← kroneckerMap_transpose, hPt, hQt], ?_, ?_⟩
    · exact (mul_kronecker_mul _ _ _ _).symm.trans (by rw [hPi.eq, hQi.eq])
    · rw [trace_kronecker, hPr, hQr, Int.cast_mul]⟩
  continuous_toFun := (continuous_matrix fun i j =>
    ((continuous_subtype_val.comp continuous_fst).matrix_elem _ _).mul
      ((continuous_subtype_val.comp continuous_snd).matrix_elem _ _)).subtype_mk _
