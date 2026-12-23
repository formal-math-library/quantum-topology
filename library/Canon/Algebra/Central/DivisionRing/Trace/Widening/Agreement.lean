import Canon.Algebra.Central.DivisionRing.Trace

open Module TensorProduct

namespace Ring

/-- The printed action against the definition's action: for a ring `A` whose centre
`Z = Subring.center A` is a commutative domain, the swap of tensor factors
`TensorProduct.comm : Frac Z ⊗_Z A ≃ A ⊗_Z Frac Z` intertwines the action of `Frac Z` on the
LEFT factor of `Frac Z ⊗_Z A` (the action of the definition `Ring.rankOverCenter`) with the
action of `Frac Z` on the RIGHT factor of `A ⊗_Z Frac Z` (the action of the printed form, the
`Z̃`-vector space `A ⊗_Z Z̃` with `Z̃ = Frac Z`). The right action is Mathlib's
`Algebra.TensorProduct.rightAlgebra`, `c • (a ⊗ f) = a ⊗ (c * f)`.

See more: Frohman–Kania-Bartoszynska–Lê, Dimension and trace of the Kauffman bracket skein
algebra, §2.5, prose (p. 5). -/
theorem tensorComm_fractionRing_center_smul (A : Type*) [Ring A] [IsDomain (Subring.center A)]
    (c : FractionRing (Subring.center A))
    (x : FractionRing (Subring.center A) ⊗[Subring.center A] A) :
    letI : Algebra (FractionRing (Subring.center A))
        (A ⊗[Subring.center A] FractionRing (Subring.center A)) :=
      Algebra.TensorProduct.rightAlgebra
    TensorProduct.comm (Subring.center A) (FractionRing (Subring.center A)) A (c • x) =
      c • TensorProduct.comm (Subring.center A) (FractionRing (Subring.center A)) A x := by
  let _ : Algebra (FractionRing (Subring.center A))
      (A ⊗[Subring.center A] FractionRing (Subring.center A)) :=
    Algebra.TensorProduct.rightAlgebra
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, Algebra.smul_def, mul_zero]
  | tmul f a =>
    rw [TensorProduct.smul_tmul', TensorProduct.comm_tmul, TensorProduct.comm_tmul,
      smul_eq_mul, Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def, mul_add]

/-- The printed dimension against the definition: for a ring `A` whose centre
`Z = Subring.center A` is a commutative domain, `Ring.rankOverCenter A`, defined as the
`Frac Z`-dimension of `Frac Z ⊗_Z A` (factor order: `Frac Z` first, acting on the left factor),
equals the `Frac Z`-dimension of the printed space `A ⊗_Z Z̃`, `Z̃ = Frac Z` (factor order: `A`
first, `Frac Z` acting on the right factor by Mathlib's `Algebra.TensorProduct.rightAlgebra`).
Both sides are the cardinal `Module.rank`, so an infinite dimension is the same cardinal on both
sides. The equivalence used is the swap of factors `TensorProduct.comm`, which is `Frac Z`-linear
for these two actions (`Ring.tensorComm_fractionRing_center_smul`), by `LinearEquiv.rank_eq`.

See more: Frohman–Kania-Bartoszynska–Lê, Dimension and trace of the Kauffman bracket skein
algebra, §2.5, prose (p. 5). -/
theorem rankOverCenter_eq_rank_tensor_fractionRing_right (A : Type*) [Ring A]
    [IsDomain (Subring.center A)] :
    letI : Algebra (FractionRing (Subring.center A))
        (A ⊗[Subring.center A] FractionRing (Subring.center A)) :=
      Algebra.TensorProduct.rightAlgebra
    rankOverCenter A = Module.rank (FractionRing (Subring.center A))
      (A ⊗[Subring.center A] FractionRing (Subring.center A)) := by
  let _ : Algebra (FractionRing (Subring.center A))
      (A ⊗[Subring.center A] FractionRing (Subring.center A)) :=
    Algebra.TensorProduct.rightAlgebra
  exact LinearEquiv.rank_eq ((TensorProduct.comm (Subring.center A)
    (FractionRing (Subring.center A)) A).toAddEquiv.toLinearEquiv
    (tensorComm_fractionRing_center_smul A))

end Ring
