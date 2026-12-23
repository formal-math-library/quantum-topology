/-
The squares of sets of finitely supported functions on connected components in a diagram of
preimages.
-/
import Canon.FactorizationHomology.Excision
import Canon.FactorizationHomology.Models.FinsuppTensor
import Canon.Lemmas.FactorizationHomology.Components

/-!
# Finitely supported functions on the components of a diagram of preimages

Let `f` be a real function on a manifold `M`, let `A` be a commutative monoid, and let
`a₁ : X₀ ⟶ X₁` and `a₂ : X₀ ⟶ X₂` be two morphisms of the diagram of preimages of `f`, so that
the preimage of `X₀` lies in the preimages of `X₁` and of `X₂`.  The sets of finitely supported
`A`-valued functions on the connected components of the three preimages and of `M`, with the
maps induced by the inclusions, form a commutative square of sets.  This file names two
properties of that square, for use in tests:

* `FactorizationHomology.IsFinsuppRelTensorAt n f A a₁ a₂`: the set for `M` is the relative
  tensor product of the sets for `X₁` and `X₂` over the commutative monoid for `X₀`;
* `FactorizationHomology.IsFinsuppPushoutAt n f A a₁ a₂`: the square is a pushout of sets.
-/

namespace FactorizationHomology

universe u

open CategoryTheory IsExcisive

variable (n : ℕ) {M : Mfld.{u} n} (f : C(M, ℝ)) (A : Type u) [AddCommMonoid A]
  {X₀ X₁ X₂ : DiscLikeIndex n f}

/-- For two morphisms `a₁ : X₀ ⟶ X₁` and `a₂ : X₀ ⟶ X₂` of the diagram of preimages of `f`: the
set `π₀ M →₀ A` of finitely supported functions on the connected components of `M` is the
relative tensor product of the sets `π₀ (f ⁻¹' X₁) →₀ A` and `π₀ (f ⁻¹' X₂) →₀ A` over the
commutative monoid `π₀ (f ⁻¹' X₀) →₀ A`, through the maps of connected components induced by
the inclusions (`IsFinsuppRelTensor`). -/
def IsFinsuppRelTensorAt (a₁ : X₀ ⟶ X₁) (a₂ : X₀ ⟶ X₂) : Prop :=
  IsFinsuppRelTensor ((Mfld.components n).map ((preimageFunctor n f).map a₁))
    ((Mfld.components n).map ((preimageFunctor n f).map a₂))
    (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app X₁)
    (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app X₂) A

/-- For two morphisms `a₁ : X₀ ⟶ X₁` and `a₂ : X₀ ⟶ X₂` of the diagram of preimages of `f`: the
square of the sets of finitely supported `A`-valued functions on the connected components of
`f ⁻¹' X₀`, `f ⁻¹' X₁`, `f ⁻¹' X₂` and `M`, with the pushforwards along the maps of connected
components induced by the inclusions, is a pushout of sets. -/
def IsFinsuppPushoutAt (a₁ : X₀ ⟶ X₁) (a₂ : X₀ ⟶ X₂) : Prop :=
  IsPushout
    (↾(Finsupp.mapDomain (M := A) ((Mfld.components n).map ((preimageFunctor n f).map a₁))))
    (↾(Finsupp.mapDomain (M := A) ((Mfld.components n).map ((preimageFunctor n f).map a₂))))
    (↾(Finsupp.mapDomain (M := A)
      (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app X₁)))
    (↾(Finsupp.mapDomain (M := A)
      (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app X₂)))

end FactorizationHomology
