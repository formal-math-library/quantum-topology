import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Evaluation.Existence
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localization
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Model.Composition
import Canon.Bordism.Higher.BordFrGamma
import Canon.Bordism.Higher.FramedPoint

/-!
# The cobordism hypothesis in every model from the theorem for complete Segal spaces

The statement for all models of (∞,n)-categories follows from three facts about complete n-fold
Segal spaces: the framed theorem for every framed bordism category, the existence of such a
category, and the reflection of full dualizability by levelwise weak equivalences.

## Main results

* `CobordismGeneral.Models.cobordism_hypothesis_of_framed_facts`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherBord
open HigherCat HigherCat.SymmMonoidalObject HigherCat.InftyNCat

namespace CobordismGeneral.Models

/-- The assertion in every model follows when every framed bordism category is symmetric monoidal
and complete with a fully dualizable point, evaluation at which is a weak equivalence onto the
fully dualizable objects, framed bordism categories exist and levelwise weak equivalences reflect
full dualizability. -/
theorem cobordism_hypothesis_of_framed_facts (n : ℕ)
    (hex : ∃ (B : SegalGamma ⥤ InftyNCat.{u} n)
      (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶
        B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k)
    (hB : ∀ (B : SegalGamma ⥤ InftyNCat.{u} n)
      (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶
        B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k →
      let b : (B.obj (1 : ℕ)).obj.Obj := ((k.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (ULift.up (PBordFrGamma.point n))
      IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _) ∧
        IsFullyDualizable (B ⋙ ObjectProperty.ι _) b ∧
        ∀ (D₀ : SegalGamma ⥤ InftyNCat.{u} n)
          (hD₀ : IsSymmetricMonoidalComplete (D₀ ⋙ ObjectProperty.ι _)),
          ∃ ψ : (symmMonoidalFun (B ⋙ ObjectProperty.ι _) (D₀ ⋙ ObjectProperty.ι _)).core ⟶
              (fullyDualizableCore (D₀ ⋙ ObjectProperty.ι _) hD₀ : SSet.{u}),
            ψ ≫ (fullyDualizableCore (D₀ ⋙ ObjectProperty.ι _) hD₀).ι =
                symmMonoidalFun.evalObj (A := B ⋙ ObjectProperty.ι _)
                  (D₀ ⋙ ObjectProperty.ι _) b ∧
              IsWeakEquivalence ψ)
    (hrefl : ∀ (A R : SegalGamma ⥤ InftyNCat.{u} n) (s : A ⟶ R),
      (∀ p, levelwiseWeakEquivalences.{u} n (s.app p)) →
        IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) →
        ∀ (x : (A.obj (1 : ℕ)).obj.Obj) (y : (R.obj (1 : ℕ)).obj.Obj),
          SSet.π₀.mk (X := (R.obj (1 : ℕ)).obj.obj (op (zeroIndex n)))
              (((s.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) = SSet.π₀.mk y →
            IsFullyDualizable (R ⋙ ObjectProperty.ι _) y →
              IsFullyDualizable (A ⋙ ObjectProperty.ι _) x) :
    Nonempty (SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n)) ∧
    (∃ (B : SegalGamma ⥤ InftyNCat.{u} n)
        (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶
          B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k) ∧
      ∀ (CSS : SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n))
        (C : SSet.{u + 1}) (e : CSS.obj ⟶ C) (he : InfinityCat.IsEquivalence e),
      ∀ (D : SymmMonoidalObject C) (B : SegalGamma ⥤ InftyNCat.{u} n)
        (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶
          B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k →
        let b := ((k.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (ULift.up (PBordFrGamma.point n))
        let L := CSS.loc ≫ e
        (∃ φ, SymmMonoidalObject.IsEvaluation L ⟨CSS, e, he, rfl⟩ B D b φ) ∧
          ∀ φ, SymmMonoidalObject.IsEvaluation L ⟨CSS, e, he, rfl⟩ B D b φ →
            ∃ ψ : SymmMonoidalObject.funSpace L ⟨CSS, e, he, rfl⟩ B D ⟶
                (SymmMonoidalObject.fullyDualizableSpace L ⟨CSS, e, he, rfl⟩ D : SSet),
              ψ ≫ (SymmMonoidalObject.fullyDualizableSpace L ⟨CSS, e, he, rfl⟩ D).ι = φ ∧
                IsWeakEquivalence ψ := by
  refine ⟨nonempty_nerveLocalization n, hex, fun CSS C e he D B k hk => ?_⟩
  intro b L
  have : SSet.Quasicategory C := he.2.1
  refine ⟨exists_isEvaluation L ⟨CSS, e, he, rfl⟩ B D b, fun φ hφ => ?_⟩
  obtain ⟨hBc, hbd, hCH⟩ := hB B k hk
  exact exists_weakEquivalence_fullyDualizableSpace ⟨CSS, e, he, rfl⟩ D hBc hbd
    hrefl hCH φ hφ

end CobordismGeneral.Models
