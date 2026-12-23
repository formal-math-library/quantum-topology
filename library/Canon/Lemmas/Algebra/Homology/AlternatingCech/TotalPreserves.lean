import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Colimits and finite limits in alternating Čech complexes of complexes

In each degree the total complex of the diagram of a complex is a finite product of its terms. So,
after any functor into complexes, it preserves the colimits and the finite limits preserved by
these terms.

## Main results

* `CategoryTheory.AlternatingCech.preservesColimitsOfShape_comp_totalOn_eval`
* `CategoryTheory.AlternatingCech.preservesFiniteLimits_comp_totalOn_eval`
-/

universe w w₁ w₂ v v' v'' u u' u''

open CategoryTheory Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Preadditive E]
  {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteProducts A]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {U : Finset (Finset ι)} (hU : IsUpperFamily U) (n : ℤ)

variable (U) in
/-- The terms of degree `n` of the total complex, as one functor. -/
abbrev totalOnTerms : CochainComplex E ℤ ⥤ Discrete U ⥤ A :=
  (Discrete.functor fun s : U ↦ HomologicalComplex.eval E (ComplexShape.up ℤ)
    (n + 1 - (s.1.card : ℤ)) ⋙ Φ ⋙ (evaluation (Finset ι) A).obj s.1).flip

/-- A degree of the total complex is the product of the terms. -/
def totalOnEvalIso :
    totalOn Φ hU ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) n ≅
      totalOnTerms Φ U n ⋙ lim :=
  NatIso.ofComponents
    (fun K ↦ HasLimit.isoOfNatIso (F := Discrete.functor fun s : U ↦
        (((system Φ).obj K).obj s.1).X (n + 1 - (s.1.card : ℤ)))
      (G := (totalOnTerms Φ U n).obj K) (Discrete.natIso fun _ ↦ Iso.refl _))
    fun {K L} f ↦ by
      refine limit.hom_ext fun ⟨s⟩ ↦ ?_
      change (mapObj U ((system Φ).map f) n ≫ _) ≫ _ = (_ ≫ limMap _) ≫ _
      rw [Category.assoc, Category.assoc, limMap_π]
      erw [HasLimit.isoOfNatIso_hom_π, HasLimit.isoOfNatIso_hom_π_assoc]
      erw [Category.comp_id, Category.id_comp]
      exact Pi.map_π _ _ |>.trans rfl

variable {D : Type u''} [Category.{v''} D] (F : D ⥤ CochainComplex E ℤ)

/-- Colimits preserved by all the terms are preserved by a degree of the total complex. -/
theorem preservesColimitsOfShape_comp_totalOn_eval (J : Type w₁) [Category.{w₂} J]
    [HasColimitsOfShape J A] (h : ∀ s ∈ U, ∀ q : ℤ, PreservesColimitsOfShape J
      (F ⋙ HomologicalComplex.eval E (ComplexShape.up ℤ) q ⋙ Φ ⋙
        (evaluation (Finset ι) A).obj s)) :
    PreservesColimitsOfShape J
      (F ⋙ totalOn Φ hU ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) n) :=
  have : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteProducts
  have : PreservesColimitsOfShape J (F ⋙ totalOnTerms Φ U n) :=
    preservesColimitsOfShape_of_evaluation _ J fun s ↦ h s.as.1 s.as.2 (n + 1 - (s.as.1.card : ℤ))
  preservesColimitsOfShape_of_natIso (Functor.isoWhiskerLeft (F ⋙ totalOnTerms Φ U n)
    HasBiproductsOfShape.colimIsoLim ≪≫
      Functor.isoWhiskerLeft F (totalOnEvalIso Φ hU n).symm)

/-- Finite limits preserved by all the terms are preserved by a degree of the total complex. -/
theorem preservesFiniteLimits_comp_totalOn_eval [HasFiniteLimits A]
    (h : ∀ s ∈ U, ∀ q : ℤ, PreservesFiniteLimits
      (F ⋙ HomologicalComplex.eval E (ComplexShape.up ℤ) q ⋙ Φ ⋙
        (evaluation (Finset ι) A).obj s)) :
    PreservesFiniteLimits
      (F ⋙ totalOn Φ hU ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) n) :=
  have : PreservesFiniteLimits (F ⋙ totalOnTerms Φ U n) :=
    preservesFiniteLimits_of_evaluation _ fun s ↦ h s.as.1 s.as.2 (n + 1 - (s.as.1.card : ℤ))
  have : PreservesFiniteLimits (lim (J := Discrete U) (C := A)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have := comp_preservesFiniteLimits (F ⋙ totalOnTerms Φ U n) (lim (J := Discrete U) (C := A))
  preservesFiniteLimits_of_natIso ((Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft F (totalOnEvalIso Φ hU n).symm)

end CategoryTheory.AlternatingCech
