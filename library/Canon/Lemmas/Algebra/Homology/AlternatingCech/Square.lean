import Canon.Lemmas.Algebra.Homology.AlternatingCech.Derived
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural
import Canon.Lemmas.Algebra.Homology.TotalisationSquare

/-!
# Alternating Čech complexes in a square with exact functors

An isomorphism `G ⋙ Φ' ≅ Φ ⋙ (- ⋙ H)` of functors to diagrams, with `G` and `H` exact, gives one
of the functors induced on derived categories by the total complexes.

## Main results

* `CategoryTheory.AlternatingCech.descendTotalOnSquareIso`
-/

universe w w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {E : Type u₁} [Category.{v₁} E] [Abelian E]
  {A : Type u₂} [Category.{v₂} A] [Abelian A] {E' : Type u₃} [Category.{v₃} E'] [Abelian E']
  {A' : Type u₄} [Category.{v₄} A'] [Abelian A']
  [HasDerivedCategory.{w₁} E] [HasDerivedCategory.{w₂} A] [HasDerivedCategory.{w₃} E']
  [HasDerivedCategory.{w₄} A']
  {Φ : E ⥤ Finset ι ⥤ A} [Φ.Additive] {Φ' : E' ⥤ Finset ι ⥤ A'} [Φ'.Additive]
  [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteLimits (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
  [∀ s, PreservesFiniteColimits (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
  {G : E ⥤ E'} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {H : A ⥤ A'} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  [∀ (K : Finset ι ⥤ CochainComplex A ℤ) (n : ℤ), PreservesLimit
    (Discrete.functor fun s : U ↦ (K.obj s.1).X (n + 1 - (s.1.card : ℤ))) H]

/-- **The total complexes in a square, on derived categories.** -/
def descendTotalOnSquareIso (e : G ⋙ Φ' ≅ Φ ⋙ (Functor.whiskeringRight _ _ _).obj H) :
    G.mapDerivedCategory ⋙ CochainComplex.descend (totalOn Φ' hU) ≅
      CochainComplex.descend (totalOn Φ hU) ⋙ H.mapDerivedCategory :=
  haveI : (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H).Additive := Functor.additive_of_iso e
  CochainComplex.descendSquareIso (r₀ := G) (r₁ := H)
    (totalOnPrecompIso Φ' hU G ≪≫ totalOnIso hU e ≪≫ (totalOnPostcompIso Φ hU H).symm)

end CategoryTheory.AlternatingCech

end
