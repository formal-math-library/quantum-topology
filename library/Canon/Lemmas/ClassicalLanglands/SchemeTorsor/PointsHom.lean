/-
Homomorphisms of affine group schemes.
-/
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points

/-!
# Homomorphisms of affine group schemes

The morphism of affine group schemes of a map of bialgebras is a homomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace HopfAlgebra.BorelTorus

/-- The morphism of group schemes of a map of bialgebras is a homomorphism. -/
theorem isMonHom_algHomEquivSpec {k : Type u} [Field k] {A B : Type u} [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B] (f : A →ₐc[k] B) : IsMonHom (algHomEquivSpec (f : A →ₐ[k] B)) :=
  ((bialgSpec (CommRingCat.of k)).map (CommBialgCat.ofHom f).op).isMonHom_hom

end HopfAlgebra.BorelTorus
