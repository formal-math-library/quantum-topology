/-
Unoriented theories with values in a target equivalent to the Morita bicategory.
-/
import Canon.Bridge.Proofs.Bord2.Assembly.Unoriented
import Canon.Bridge.Proofs.SymmetricMonoidal.Postcomposition.Biequivalence

/-!
# Unoriented theories with values in an equivalent target

If a bundled symmetric monoidal bicategory `S` receives from `Canon.Alg2 k` a homomorphism whose
pseudofunctor is an equivalence of bicategories, homomorphisms to `S` from a bicategory equivalent
to the unoriented bordisms of points are classified by stellar Frobenius algebras.

## Main results

* `Canon.Bridge.Unoriented.exists_isEquivalence_frobStar_of_target`: the classification.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ u

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bridge.Unoriented

open SymmetricMonoidalPresentation.Free

attribute [local instance] symMon

/-- Homomorphisms from `B` to a target equivalent to `Canon.Alg2 k` are classified by stellar
Frobenius algebras. -/
theorem exists_isEquivalence_frobStar_of_target {B : SymMonBicat.{w₁, v₁, u₁}}
    {W : Canon.SymmetricMonoidalHomomorphism (BordismPoints PUnit.{1}) B.carrier}
    (hW : W.IsEquivalence) (k : Type u) [CommRing k] {S : SymMonBicat.{w₂, v₂, u₂}}
    {V : Canon.SymmetricMonoidalHomomorphism (Canon.Alg2 k) S.carrier}
    (hV : IsBiequivalence V.toPseudofunctor) :
    ∃ Φ : Bicategory.SymmetricMonoidalHomomorphism B S ⥤ᵖ _root_.Morita.FrobStar k,
      Φ.IsEquivalence :=
  exists_isEquivalence_frobStar hW k
    (biequivalent_homomorphism_of_target Bord2.Unoriented.presentation hV)

end Canon.Bridge.Unoriented
