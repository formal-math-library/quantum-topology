/-
The Euler characteristic of the adjoint bundle of a torsor on a two-chart curve.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant.Reductive
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TwoChart

/-!
# The Euler characteristic of `ad P`

For a connected reductive group `G = Spec H` in characteristic zero and a torsor on a two-chart
curve of genus `g`, the Čech complex of `ad P` has Euler characteristic `dim G (1 - g)`.

## Main results

* `FDComod.IsComatrix.det_transpose_antipode`.
* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_sections_sub_finrank_quotient_adjoint`.
-/

open scoped TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- The contragredient of a representation of determinant one has determinant one. -/
theorem FDComod.IsComatrix.det_transpose_antipode {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (hdet : (Matrix.of c).det = 1) :
    (Matrix.of fun i j ↦ HopfAlgebra.antipode k (c j i)).det = 1 := by
  have h : (Matrix.of fun i j ↦ HopfAlgebra.antipode k (c i j)) * Matrix.of c = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact hc.sum_antipode_mul i j
  rw [← Matrix.det_transpose]
  have h' := congrArg Matrix.det h
  rwa [Matrix.det_mul, hdet, mul_one, Matrix.det_one] at h'

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {C : TwoChartCurve k}

/-- **The Euler characteristic of the adjoint bundle**: `dim H⁰ - dim H¹ = dim G (1 - g)`. -/
theorem finrank_sections_sub_finrank_quotient_adjoint (T : TwoChartTorsor H C k)
    (hG : HopfAlgebra.IsReductive k H) {n : ℕ}
    (e : Module.Basis (Fin n) k (HopfAlgebra.adjointComodule k H)) :
    let c := fun i l ↦
      HopfAlgebra.antipode k (FDComod.coeff (HopfAlgebra.adjointComodule k H) e l i)
    (Module.finrank k (T.sections c 0) : ℤ) -
        Module.finrank k (T.P.rows c ⧸ LinearMap.range (T.cech c 0)) =
      Module.finrank k (HopfAlgebra.PointDerivation k H) * (1 - Module.finrank k
        (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) : ℤ) := by
  intro c
  have hc := FDComod.isComatrix_coeff (HopfAlgebra.adjointComodule k H) e
  rw [show Module.finrank k (HopfAlgebra.PointDerivation k H) = n from
    (Module.finrank_eq_card_basis e).trans (Fintype.card_fin n)]
  exact T.finrank_sections_sub_finrank_quotient hc.transpose_antipode
    (hc.det_transpose_antipode (hG.det_coeff_adjointComodule e))

end ClassicalLanglands.BunG.TwoChartTorsor
