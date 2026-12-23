/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The loop `t` of the multiplicative group

For `G = 𝔾ₘ`, that is `H = k[T, T⁻¹]`, the loop `T ↦ t` is not an arc, because `t` is not a unit of
`k⟦t⟧`.
-/

noncomputable section

universe u

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k] [Nontrivial k]

/-- The loop `T ↦ t` of `𝔾ₘ`. -/
def gmLoop : LoopGroup k (LaurentPolynomial k) k :=
  HopfAlgebra.Points.ofAlgHom k (LaurentPolynomial k) (LaurentPolynomial.toLaurentSeriesAlgHom k)

/-- The loop `t` of `𝔾ₘ` is not an arc. -/
theorem gmLoop_notMem_range :
    gmLoop k ∉ (ArcGroup.toLoopGroup k (LaurentPolynomial k) k).range := by
  rintro ⟨a, ha⟩
  have h := congrArg (fun p : LoopGroup k (LaurentPolynomial k) k =>
    p.val.ofConv (LaurentPolynomial.T 1)) ha
  have hu : IsUnit (a.val.ofConv (LaurentPolynomial.T 1)) :=
    (LaurentPolynomial.isUnit_T 1).map a.val.ofConv
  have hx : HahnSeries.ofPowerSeries ℤ k (a.val.ofConv (LaurentPolynomial.T 1)) =
      HahnSeries.ofPowerSeries ℤ k PowerSeries.X := by
    rw [HahnSeries.ofPowerSeries_X]
    refine h.trans ?_
    show LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1) = _
    refine (AddMonoidAlgebra.lift_single (R := k) _ (1 : ℤ) (1 : k)).trans ?_
    rw [Algebra.smul_def, map_one, one_mul]
    rfl
  rw [HahnSeries.ofPowerSeries_injective hx] at hu
  have h0 := PowerSeries.isUnit_constantCoeff _ hu
  simp at h0

end AlgebraicGeometry
