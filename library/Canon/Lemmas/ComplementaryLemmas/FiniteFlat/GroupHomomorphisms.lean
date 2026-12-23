import Canon.AlgebraicGeometry.Spectral.FiniteFlat.Exact
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.GroupSchemes
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.GroupEdges
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveTransformations

/-!
# Maps of spectra over a commutative ring
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry.Spectral ComplementaryLemmas.Spectral
open ComplementaryLemmas.NerveMonoids ComplementaryLemmas.GroupEdges

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

variable (P : Operad.EInfinityPair.{u}) {R : CommRingCat.{u}}
  {G H : Over (AlgebraicGeometry.Spec R)} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
  (hG : projectiveSpectra R G) (hH : projectiveSpectra R H) (f : G ⟶ H) [IsMonHom f]

section Hopf

open AlgebraicGeometry (Spec bialgSpec)

variable {A B : CommRingCat.{u}} [HopfAlgebra R A] [HopfAlgebra R B] (φ : A →ₐc[R] B)

/-- The homomorphism of group schemes of a map of Hopf algebras. -/
def specHom : (Spec B).asOver (Spec R) ⟶ (Spec A).asOver (Spec R) :=
  ((bialgSpec R).map (CommBialgCat.ofHom φ).op).hom

instance : IsMonHom (specHom φ) :=
  inferInstanceAs (IsMonHom ((bialgSpec R).map (CommBialgCat.ofHom φ).op).hom)

/-- The map of schemes of a map of Hopf algebras is its spectrum. -/
theorem specHom_left : (specHom φ).left = Spec.map (CommRingCat.ofHom (φ : A →+* B)) :=
  rfl

end Hopf

end ComplementaryLemmas.FiniteFlat
