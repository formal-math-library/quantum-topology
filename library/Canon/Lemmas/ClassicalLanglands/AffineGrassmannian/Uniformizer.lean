/-
The points t^l of the affine Grassmannian for another uniformizer.
-/
import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.RepresentationTheory.GeometricLanglands.Satake.Standard

/-!
# The points `t^l` do not depend on the uniformizer

Another uniformizer of `k((t))` is the product of `t` and an invertible power series `u`, so it
changes the loop `t^l` on the right by the arc `l(u)`.  Hence its class in the affine Grassmannian
stays the same.

## Main results

* `AlgebraicGeometry.AffineGrassmannian.tPowAt_mul`: the value of a cocharacter at a product.
* `HopfAlgebra.BorelTorus.loopQuotientPoint_tPowAt`: the point `t^l` for any uniformizer.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra WithConv

namespace AlgebraicGeometry.AffineGrassmannian

section

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The evaluation of Laurent polynomials at a unit. -/
private def eval {R : Type*} [CommRing R] [Algebra k R] (a : Rˣ) : LaurentPolynomial k →ₐ[k] R :=
  AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom _ a))

private theorem eval_single {R : Type*} [CommRing R] [Algebra k R] (a : Rˣ) (n : ℤ) :
    eval k a (AddMonoidAlgebra.single n 1) = (a ^ n : Rˣ) := by
  rw [eval, AddMonoidAlgebra.lift_single, one_smul]
  rfl

private theorem eval_mul {R : Type*} [CommRing R] [Algebra k R] (a b : Rˣ) :
    toConv (eval k (a * b)) = toConv (eval k a) * toConv (eval k b) := by
  refine WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext (fun n => ?_)
    (Subsingleton.elim _ _))
  refine (eval_single k _ n).trans (Eq.trans ?_ (AlgHom.convMul_apply _ _ _).symm)
  rw [mul_zpow, Units.val_mul, ← eval_single k a, ← eval_single k b]
  simp [-LaurentPolynomial.single_eq_C_mul_T]

/-- The value of a cocharacter at a product of two units. -/
theorem tPowAt_mul (ϖ ϖ' : (LaurentSeries k)ˣ) (lam : H →ₐc[k] LaurentPolynomial k) :
    tPowAt k H (ϖ * ϖ') lam = tPowAt k H ϖ lam * tPowAt k H ϖ' lam := by
  refine Units.ext (WithConv.ofConv_injective ?_)
  refine Eq.trans ?_ (AlgHom.convMul_comp_bialgHom_distrib (toConv (eval k ϖ)) (toConv (eval k ϖ'))
    lam)
  rw [← eval_mul]
  rfl

/-- The value of a cocharacter at an invertible power series is an arc. -/
theorem tPowAt_mem_range (u : (PowerSeries k)ˣ) (lam : H →ₐc[k] LaurentPolynomial k) :
    tPowAt k H (Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k) u) lam ∈
      (ArcGroup.toLoopGroup k H k).range := by
  have key : (LaurentSeries.ofPowerSeriesAlgHom k k).comp (eval (R := PowerSeries k) k u) =
      eval (R := LaurentSeries k) k
        (Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k) u) := by
    refine AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)
    refine (congrArg (LaurentSeries.ofPowerSeriesAlgHom k k)
      (eval_single (R := PowerSeries k) k u n)).trans
      (Eq.trans ?_ (eval_single (R := LaurentSeries k) k _ n).symm)
    rw [← map_zpow]
    rfl
  let f : H →ₐ[k] PowerSeries k :=
    (eval (R := PowerSeries k) k u).comp (lam : H →ₐ[k] LaurentPolynomial k)
  refine ⟨Points.ofAlgHom k H f, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => ?_))⟩
  exact DFunLike.congr_fun key (lam h)

end

end AlgebraicGeometry.AffineGrassmannian

namespace HopfAlgebra.BorelTorus

open AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- **The point `t^l` does not depend on the uniformizer**: for an invertible power series `u` the
value of `l` at `t u` has the same class. -/
theorem loopQuotientPoint_tPowAt (l : X →+ ℤ) (ϖ : (LaurentSeries k)ˣ) (u : (PowerSeries k)ˣ)
    (h : (ϖ : LaurentSeries k) = HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ k u) :
    loopQuotientPoint k H (CommAlgCat.of k k)
      (AffineGrassmannian.tPowAt k H ϖ (P.cocharacterHom l)) = P.grassmannianPoint l := by
  have ht : HahnSeries.single (1 : ℤ) (1 : k) * HahnSeries.single (-1) 1 = 1 := by
    rw [HahnSeries.single_mul_single]
    simp
  let t : (LaurentSeries k)ˣ := ⟨_, _, ht, (mul_comm _ _).trans ht⟩
  obtain rfl : ϖ = t *
      Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k) u := Units.ext h
  have h₁ : AffineGrassmannian.tPowAt k H t (P.cocharacterHom l) = P.loopPoint l := by
    refine congrArg (fun f => Points.ofAlgHom k H (AlgHom.comp (AddMonoidAlgebra.lift k _ ℤ f)
      (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k))) (MonoidHom.ext_mint ?_)
    simp [t]
  refine (loopQuotientPoint_ground_eq_iff.2 ?_).symm
  rw [AffineGrassmannian.tPowAt_mul, h₁, inv_mul_cancel_left]
  exact AffineGrassmannian.tPowAt_mem_range k H u _

end HopfAlgebra.BorelTorus

end
