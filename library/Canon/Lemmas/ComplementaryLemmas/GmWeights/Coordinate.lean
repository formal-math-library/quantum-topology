import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.MultiplicativeGroup

/-!
# The coordinate of the multiplicative group

The powers of the coordinate of the multiplicative group `𝔾ₘ` over a ring are characters: they are
one at the unit and multiplicative.

## Main results

* `ComplementaryLemmas.appTop_one_gmCoordinate`, `ComplementaryLemmas.appTop_mul_gmCoordinate`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

/-- Inverse image of functions along a morphism of affine schemes. -/
theorem appTop_specMap {R R' : CommRingCat.{u}} (f : R ⟶ R') (v : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv v) = (Scheme.ΓSpecIso R').inv (f v) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

variable (k : Type u) [CommRing k]

/-- The power `T ^ n` of the coordinate of the multiplicative group over `k`. -/
def gmCoordinate (n : ℤ) : Γ((multiplicativeGroup k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv (LaurentPolynomial.T n)

/-- The powers of the coordinate are one at the unit. -/
theorem appTop_one_gmCoordinate (n : ℤ) :
    η[multiplicativeGroup k].left.appTop (gmCoordinate k n) = 1 := by
  refine (appTop_specMap (CommRingCat.ofHom
    (Bialgebra.counitAlgHom k (LaurentPolynomial k)).toRingHom) (LaurentPolynomial.T n)).trans ?_
  change (Scheme.ΓSpecIso (CommRingCat.of k)).inv
    (Bialgebra.counitAlgHom k (LaurentPolynomial k) (LaurentPolynomial.T n)) = 1
  rw [Bialgebra.counitAlgHom_apply, LaurentPolynomial.counit_T, map_one]

/-- The powers of the coordinate are multiplicative. -/
theorem appTop_mul_gmCoordinate (n : ℤ) :
    μ[multiplicativeGroup k].left.appTop (gmCoordinate k n) =
      (fst (multiplicativeGroup k) (multiplicativeGroup k)).left.appTop (gmCoordinate k n) *
        (snd (multiplicativeGroup k) (multiplicativeGroup k)).left.appTop (gmCoordinate k n) := by
  let L := LaurentPolynomial k
  let p := pullbackSpecIso k L L
  have key : (p.hom ≫ Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k L).toRingHom)).appTop
      (gmCoordinate k n) =
      (p.hom ≫ Spec.map (CommRingCat.ofHom
        Algebra.TensorProduct.includeLeftRingHom)).appTop (gmCoordinate k n) *
      (p.hom ≫ Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        Algebra.TensorProduct.includeRight))).appTop (gmCoordinate k n) := by
    have h (f : CommRingCat.of L ⟶ CommRingCat.of (L ⊗[k] L)) :
        (p.hom ≫ Spec.map f).appTop (gmCoordinate k n) =
          p.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of (L ⊗[k] L))).inv
            (f (LaurentPolynomial.T n))) :=
      congrArg p.hom.appTop (appTop_specMap f (LaurentPolynomial.T n))
    rw [h, h, h, ← map_mul, ← map_mul]
    congr 2
    change Bialgebra.comulAlgHom k L (LaurentPolynomial.T n) =
      (LaurentPolynomial.T n ⊗ₜ[k] (1 : L)) * ((1 : L) ⊗ₜ[k] LaurentPolynomial.T n)
    rw [Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T,
      Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
  rw [pullbackSpecIso_hom_fst, pullbackSpecIso_hom_snd] at key
  exact key

end ComplementaryLemmas
