/-
Bifunctors of complexes transported along functors in all three variables.
-/
import Canon.Lemmas.Algebra.Homology.MapTotal
import Mathlib.Algebra.Homology.Bifunctor

/-!
# Bifunctors of complexes transported along functors in all three variables

An isomorphism `F'(G₁ X, G₂ Y) ≅ H (F(X, Y))` of bifunctors gives one of the total complexes, when
`H` preserves coproducts.

## Main results

* `CategoryTheory.Functor.mapBifunctorHomologicalComplexTransportIso`
* `CategoryTheory.Functor.mapBifunctorTotalTransportIso`
-/

open CategoryTheory Limits ComplexShape

noncomputable section

namespace CategoryTheory.Functor

variable {C₁ C₂ D C₁' C₂' D' : Type*} [Category C₁] [Category C₂] [Category D] [Category C₁']
  [Category C₂'] [Category D'] [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  [Preadditive C₁'] [Preadditive C₂'] [Preadditive D']
  {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  {F' : C₁' ⥤ C₂' ⥤ D'} [F'.Additive] [∀ X, (F'.obj X).Additive]
  {G₁ : C₁ ⥤ C₁'} [G₁.Additive] {G₂ : C₂ ⥤ C₂'} [G₂.Additive] {H : D ⥤ D'} [H.Additive]
  (e : G₁ ⋙ F' ⋙ (whiskeringLeft _ _ _).obj G₂ ≅ F ⋙ (whiskeringRight _ _ _).obj H)

/-- The bicomplexes of transported bifunctors. -/
def mapBifunctorHomologicalComplexTransportIso :
    G₁.mapHomologicalComplex (up ℤ) ⋙ F'.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
        (whiskeringLeft _ _ _).obj (G₂.mapHomologicalComplex (up ℤ)) ≅
      F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
        ((H.mapHomologicalComplex (up ℤ)).mapHomologicalComplex (up ℤ)) :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun L => HomologicalComplex.Hom.isoOfComponents
        (fun p => HomologicalComplex.Hom.isoOfComponents
          (fun q => (e.app (K.X p)).app (L.X q))
          (fun q q' _ => ((e.app (K.X p)).hom.naturality (L.d q q')).symm))
        (fun p p' _ => HomologicalComplex.hom_ext _ _ fun q =>
          (NatTrans.congr_app (e.hom.naturality (K.d p p')) (L.X q)).symm))
      fun φ => HomologicalComplex.hom_ext _ _ fun p => HomologicalComplex.hom_ext _ _ fun q =>
        (e.app (K.X p)).hom.naturality (φ.f q))
    fun ψ => NatTrans.ext <| funext fun L => HomologicalComplex.hom_ext _ _ fun p =>
      HomologicalComplex.hom_ext _ _ fun q =>
        NatTrans.congr_app (e.hom.naturality (ψ.f p)) (L.X q)

variable [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ L : HomologicalComplex₂ D' (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]

variable (H) in
/-- A functor preserving coproducts commutes with the functor of total complexes. -/
def totalFunctorMapIso :
    (H.mapHomologicalComplex (up ℤ)).mapHomologicalComplex (up ℤ) ⋙
        HomologicalComplex₂.totalFunctor D' (up ℤ) (up ℤ) (up ℤ) ≅
      HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ) ⋙
        H.mapHomologicalComplex (up ℤ) :=
  NatIso.ofComponents (fun K => HomologicalComplex₂.mapTotalIso H K)
    fun φ => HomologicalComplex₂.totalMapComparison_naturality H _ φ

/-- **The total complexes of transported bifunctors.** -/
def mapBifunctorTotalTransportIso :
    G₁.mapHomologicalComplex (up ℤ) ⋙
        (F'.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor D' (up ℤ) (up ℤ) (up ℤ))) ⋙
        (whiskeringLeft _ _ _).obj (G₂.mapHomologicalComplex (up ℤ)) ≅
      (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ⋙
        (whiskeringRight _ _ _).obj (H.mapHomologicalComplex (up ℤ)) :=
  isoWhiskerRight (mapBifunctorHomologicalComplexTransportIso e) ((whiskeringRight _ _ _).obj
      (HomologicalComplex₂.totalFunctor D' (up ℤ) (up ℤ) (up ℤ))) ≪≫
    isoWhiskerLeft (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ))
      ((whiskeringRight _ _ _).mapIso (totalFunctorMapIso H))

end CategoryTheory.Functor

end
