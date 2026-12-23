import Canon.Lemmas.Algebra.Homology.Totalisation
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Colimits and finite limits in a totalisation

In each degree the totalisation of a complex-valued functor is the coproduct of its terms. So it
preserves the colimits that every degree of the functor preserves and, if coproducts are exact,
also finite limits.

## Main results

* `HomologicalComplex₂.totalisationEvalIso`
* `HomologicalComplex₂.preservesColimitsOfShape_totalisation_eval`
* `HomologicalComplex₂.preservesFiniteLimits_totalisation_eval`
-/

universe w w' v u v' u'

noncomputable section

open CategoryTheory Limits ComplexShape

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HomologicalComplex₂

variable {A : Type u'} [Category.{v'} A] [Preadditive A] {B : Type u} [Category.{v} B]
  [Preadditive B] [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (Φ : A ⥤ CochainComplex B ℤ) [Φ.PreservesZeroMorphisms] (n : ℤ)

/-- The bidegrees of total degree `n`. -/
abbrev totalDegree : Type :=
  (π (up ℤ) (up ℤ) (up ℤ)) ⁻¹' {n}

/-- The terms of total degree `n` of a totalisation, as one functor. -/
abbrev totalisationTerms : CochainComplex A ℤ ⥤ Discrete (totalDegree n) ⥤ B :=
  (Discrete.functor fun i : totalDegree n =>
    HomologicalComplex.eval A (up ℤ) i.1.1 ⋙ Φ ⋙ HomologicalComplex.eval B (up ℤ) i.1.2).flip

variable [HasColimitsOfShape (Discrete (totalDegree n)) B]

/-- A degree of a totalisation is the coproduct of the terms. -/
def totalisationEvalIso :
    totalisation Φ ⋙ HomologicalComplex.eval B (up ℤ) n ≅ totalisationTerms Φ n ⋙ colim :=
  NatIso.ofComponents
    (fun K => HasColimit.isoOfNatIso (F := Discrete.functor
        (GradedObject.mapObjFun
          (HomologicalComplex₂.toGradedObject ((Φ.mapHomologicalComplex (up ℤ)).obj K))
          (π (up ℤ) (up ℤ) (up ℤ)) n))
      (G := (totalisationTerms Φ n).obj K) (Discrete.natIso fun _ => Iso.refl _))
    fun {K L} φ => by
      refine total.hom_ext _ fun p q h => ?_
      change _ ≫ (total.map ((Φ.mapHomologicalComplex (up ℤ)).map φ) (up ℤ)).f n ≫ _ =
        _ ≫ _ ≫ colimMap _
      rw [ιTotal_map_assoc]
      erw [HasColimit.isoOfNatIso_ι_hom, HasColimit.isoOfNatIso_ι_hom_assoc, ι_colimMap]
      erw [Category.id_comp, Category.id_comp]
      rfl

/-- A totalisation preserves, degree by degree, the colimits preserved by every degree of the
functor. -/
theorem preservesColimitsOfShape_totalisation_eval (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J A] [HasColimitsOfShape J B]
    [∀ q, PreservesColimitsOfShape J (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)] :
    PreservesColimitsOfShape J (totalisation Φ ⋙ HomologicalComplex.eval B (up ℤ) n) :=
  have : PreservesColimitsOfShape J (totalisationTerms Φ n) :=
    preservesColimitsOfShape_of_evaluation _ J fun i => inferInstanceAs (PreservesColimitsOfShape J
      (HomologicalComplex.eval A (up ℤ) i.as.1.1 ⋙
        Φ ⋙ HomologicalComplex.eval B (up ℤ) i.as.1.2))
  preservesColimitsOfShape_of_natIso (totalisationEvalIso Φ n).symm

/-- With exact coproducts a totalisation preserves, degree by degree, finite limits if every
degree of the functor does. -/
theorem preservesFiniteLimits_totalisation_eval [HasFiniteLimits A] [HasFiniteLimits B]
    [HasExactColimitsOfShape (Discrete (totalDegree n)) B]
    [∀ q, PreservesFiniteLimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)] :
    PreservesFiniteLimits (totalisation Φ ⋙ HomologicalComplex.eval B (up ℤ) n) :=
  have : PreservesFiniteLimits (totalisationTerms Φ n) :=
    preservesFiniteLimits_of_evaluation _ fun i => inferInstanceAs (PreservesFiniteLimits
      (HomologicalComplex.eval A (up ℤ) i.as.1.1 ⋙
        Φ ⋙ HomologicalComplex.eval B (up ℤ) i.as.1.2))
  preservesFiniteLimits_of_natIso (totalisationEvalIso Φ n).symm

end HomologicalComplex₂
