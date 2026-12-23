/-
Bicategories equivalent to the unoriented bordism bicategory of points.
-/
import Canon.Bridge.Proofs.Bord2.Morita.FrobStar
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.HomBicategory
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.PushModel
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Classification
import Canon.Other.Proofs.Lemmas.TQFT.Extended.UnorientedEquivalence

/-!
# Bicategories equivalent to the unoriented bordisms of points

Let `B` be a bundled symmetric monoidal bicategory with an equivalence from the bicategory of
points, Moore bordisms and classes of unsigned 2-bordisms. Then `B` is presented by the unoriented
presentation, and the homomorphisms from `B` to a target whose homomorphisms out of the presented
bicategory are those to `Canon.Alg2 k` are classified by stellar Frobenius algebras.

## Main results

* `Canon.Bridge.Unoriented.exists_model`: the model in `B`.
* `Canon.Bridge.Unoriented.exists_isEquivalence_frobStar`: the classification.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ u

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bridge.Unoriented

open SymmetricMonoidalPresentation.Free

attribute [local instance] symMon

variable {B : SymMonBicat.{w₁, v₁, u₁}}
  {W : Canon.SymmetricMonoidalHomomorphism (BordismPoints PUnit.{1}) B.carrier}

/-- An equivalence from the unoriented bordisms of points gives a model of the unoriented
presentation in its target whose evaluation is a biequivalence. -/
theorem exists_model (hW : W.IsEquivalence) :
    ∃ I : Bord2.Unoriented.presentation.Model B.carrier,
      IsBiequivalence (evalPseudofunctor I) :=
  exists_model_isBiequivalence (I := Bord2.Unoriented.pointModel)
    Bord2.Unoriented.isEquivalence_evalHomomorphism hW

/-- Homomorphisms from `B` to `S` are classified by stellar Frobenius algebras, if those out of
the presented bicategory to `S` and to `Canon.Alg2 k` form equivalent bicategories. -/
theorem exists_isEquivalence_frobStar (hW : W.IsEquivalence) (k : Type u) [CommRing k]
    {S : SymMonBicat.{w₂, v₂, u₂}}
    (hS : Biequivalent
      (Canon.SymmetricMonoidalHomomorphism Bord2.Unoriented.presentation.Free S.carrier)
      (Canon.SymmetricMonoidalHomomorphism Bord2.Unoriented.presentation.Free (Canon.Alg2 k))) :
    ∃ Φ : Bicategory.SymmetricMonoidalHomomorphism B S ⥤ᵖ _root_.Morita.FrobStar k,
      Φ.IsEquivalence := by
  obtain ⟨I, hI⟩ := exists_model hW
  obtain ⟨G, hG⟩ := hS
  obtain ⟨T, hT⟩ : Biequivalent
      (Canon.SymmetricMonoidalHomomorphism Bord2.Unoriented.presentation.Free (Canon.Alg2 k))
      (StellarFrobenius k) :=
    Biequivalent.symm ⟨_, StellarFrobenius.isBiequivalence_theoryPseudofunctor⟩
  exact ⟨_, isEquivalence_of_isBiequivalence
    ((Hom.isBiequivalence_toHomBicategory B S).comp
      ((isBiequivalence_restrictionPseudofunctor (I := I) S.carrier hI).comp
        (hG.comp (hT.comp (isBiequivalence_toFrobStar k)))))⟩

end Canon.Bridge.Unoriented
