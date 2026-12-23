import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Cartier duality for algebraic tori

The category of algebraic tori is the opposite of the category of finitely generated abelian
groups. An abelian group `A` stands for the group scheme `Hom(A, 𝔾ₘ)` of homomorphisms from `A`
to the multiplicative group, and a homomorphism `A → B` for the morphism
`Hom(B, 𝔾ₘ) → Hom(A, 𝔾ₘ)` it induces.

## Main definition

* `AlgebraicGeometry.cartierDualTorus R`: the functor from the opposite of the category of
  finitely generated abelian groups to group schemes over `Spec R` sending `A` to
  `Hom(A, 𝔾ₘ)`.
-/

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

/-- **Cartier duality for algebraic tori**, over the base `Spec R`. The category of algebraic
tori is the opposite of the category of finitely generated abelian groups and their
homomorphisms; this functor realises its objects as group schemes. A finitely generated abelian
group `A` goes to the group scheme `Hom(A, 𝔾ₘ)` of homomorphisms from `A` to the multiplicative
group, and a homomorphism `A → B` to the induced morphism `Hom(B, 𝔾ₘ) → Hom(A, 𝔾ₘ)`, in the
opposite direction.

The points of `Hom(A, 𝔾ₘ)` with values in an `R`-algebra `T` are the homomorphisms from `A` to
the units of `T`. For `A = ℤ` it is the multiplicative group; for `A` free of finite rank it is
a product of copies of the multiplicative group, and for `A` finite a product of group schemes
of roots of unity.

See more: fock-goncharov-quantum-dilogarithm p.18
See more: fock-goncharov-quantum-dilogarithm p.18
Convention: the base is `Spec R` for a commutative ring `R`; finitely generated abelian groups are the finitely generated `ℤ`-modules; `Hom(A, 𝔾ₘ)` is the spectrum of the group algebra `R[A]`, its group law dual to the Hopf algebra structure in which the elements of `A` are group-like. -/
noncomputable def cartierDualTorus (R : Type u) [CommRing R] :
    (FGModuleCat.{u} ℤ)ᵒᵖ ⥤ Grp (Over (Spec (CommRingCat.of R))) :=
  Functor.op (C := FGModuleCat.{u} ℤ) (D := CommHopfAlgCat.{u} R)
    { obj A := CommHopfAlgCat.of R (AddMonoidAlgebra R A)
      map f := CommHopfAlgCat.ofHom
        (AddMonoidAlgebra.mapDomainBialgHom R f.hom.hom.toAddMonoidHom)
      map_id _ := by ext1; exact AddMonoidAlgebra.mapDomainBialgHom_id
      map_comp f g := by
        ext1
        exact AddMonoidAlgebra.mapDomainBialgHom_comp g.hom.hom.toAddMonoidHom
          f.hom.hom.toAddMonoidHom } ⋙
    hopfSpec (CommRingCat.of R)

end AlgebraicGeometry
