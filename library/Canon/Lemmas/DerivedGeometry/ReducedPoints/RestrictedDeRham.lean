import Canon.DerivedGeometry.RestrictedPoints
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# The de Rham prestack restricted to discrete algebras

Over the discrete algebras of a diagram `F` of commutative algebras the functor
`A ↦ (π₀ A)_red` is `B ↦ B_red` up to natural isomorphism, so the restriction of `Y_dR` along
`F` is equivalent over the index to `B ↦ Y (B_red)`.

## Main results

* `DerivedGeometry.Prestack.exists_isEquivalenceOver_restrictedPoints_deRham`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **The restriction of `Y_dR` to discrete algebras.**  For a functor `F` to commutative
algebras, the restriction of `Y_dR` along `F` is equivalent over the index to the restriction of
`Y` along the composite of `F` and the reduced quotient. -/
theorem exists_isEquivalenceOver_restrictedPoints_deRham (Y : Prestack k) {J : Type (u + 1)}
    [Category.{u} J] (F : J ⥤ CommAlgCat.{u} k) :
    ∃ e, IsEquivalenceOver
      (restrictedPoints.base (deRham Y) (nerveMap F ≫ animatedAlgebras.ofAlgebraFunctor k))
      (restrictedPoints.base Y (nerveMap (F ⋙ CommAlgCat.nilradicalReduction k) ≫
        animatedAlgebras.ofAlgebraFunctor k)) e := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Φ, ⟨η⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  let red := CommAlgCat.nilradicalReduction k
  let g₁ : F ⋙ Φ ⋙ red ⟶ F ⋙ red :=
    Functor.whiskerLeft F (Functor.whiskerRight η.hom red)
  have hi : (nerveMap F ≫ animatedAlgebras.ofAlgebraFunctor k) ≫
      animatedAlgebras.reducedPoints k =
        nerveMap (F ⋙ Φ ⋙ red) ≫ animatedAlgebras.ofAlgebraFunctor k := by
    simp only [animatedAlgebras.reducedPoints, animatedAlgebras.reducedPiZero, Category.assoc,
      reassoc_of% hΦ]
    rfl
  refine Exists.imp (fun _ h => h.1)
    (leftFibrations.exists_isEquivalenceOver_of_invertibleTransformation Y.property
    (nerveHomotopy g₁ ≫ animatedAlgebras.ofAlgebraFunctor k)
    ((ι₀_nerveHomotopy_assoc g₁ _).trans hi.symm) (ι₁_nerveHomotopy_assoc g₁ _)
    (((isInvertibleTransformation_nerveHomotopy_iff g₁).2 fun j => inferInstance).image _)
    ((isPullback_fibreProduct (deRham Y).proj _).paste_horiz
      (isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)))
    (isPullback_fibreProduct Y.proj _))

end DerivedGeometry.Prestack
