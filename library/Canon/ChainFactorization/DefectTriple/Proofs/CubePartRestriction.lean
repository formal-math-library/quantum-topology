/-
Restriction of symmetric monoidal functors along equivalences over pointed finite sets.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.FunTensorEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs

/-!
# Restriction along equivalences over pointed finite sets

An equivalence over pointed finite sets is a symmetric monoidal functor, and restriction along it
is an equivalence of ∞-categories of symmetric monoidal functors.

## Main results

* `FieldTheoryResults.DefectTriple.isSymMonFunctor_of_isEquivalence`
* `FieldTheoryResults.DefectTriple.isEquivalence_restriction_of_isEquivalence`
-/

universe w

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- An equivalence over pointed finite sets is a symmetric monoidal functor. -/
theorem isSymMonFunctor_of_isEquivalence {C D : SSet.{w}} {p : C ⟶ NFin.{w}} {p' : D ⟶ NFin.{w}}
    {f : C ⟶ D} (hf : IsEquivalence f) (h : f ≫ p' = p) : IsSymMonFunctor p p' f := by
  subst h
  exact ⟨rfl, fun _ he => hf.isCoCartesianEdge_app (D := FinPtd.{w}) (fun _ ↦ Iso.refl _)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) he⟩

/-- **Restriction along an equivalence over pointed finite sets is an equivalence**, when its
source is coCartesian fibred over them. -/
theorem isEquivalence_restriction_of_isEquivalence {C D V : SSet.{w}} {p : C ⟶ NFin.{w}}
    {p' : D ⟶ NFin.{w}} {q : V ⟶ NFin.{w}} [InnerFibration p'] [InnerFibration q]
    (hp : IsCoCartesianFibration p) {f : C ⟶ D} (hf : IsEquivalence f) (hfp : f ≫ p' = p)
    {R : (FunTensor p' q : SSet.{w}) ⟶ (FunTensor p q : SSet.{w})}
    (hR : R ≫ (FunTensor p q).ι = (FunTensor p' q).ι ≫ (MonoidalClosed.pre f).app V) :
    IsEquivalence R := by
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨hC, hD, -⟩ := id hf
  obtain ⟨G, H, K, hG, ⟨H₀, H₁, Hp, hH⟩, ⟨K₀, K₁, Kp, hK⟩⟩ :=
    hf.exists_inverse_over_isofibration (isIsofibration_of_isCoCartesianFibration hp) hfp
  have hG' : IsEquivalence G :=
    ⟨hD, hC, f, AreNaturallyEquivalent.symm ⟨K, K₀, K₁, hK⟩, ⟨H, H₀, H₁, hH⟩⟩
  exact isEquivalence_funTensor_restriction (isSymMonFunctor_of_isEquivalence hf hfp)
    (isSymMonFunctor_of_isEquivalence hG' hG) H H₀ H₁ Hp hH K K₀ K₁ Kp hK hR

end FieldTheoryResults.DefectTriple
