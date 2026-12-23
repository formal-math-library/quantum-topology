/-
Derived external products of modules placed in one degree.
-/
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.ExternalComplex
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.SingleProducts

/-!
# Derived external products of D-modules in one degree

On smooth schemes over a field of characteristic zero the derived external product of a D-module
placed in degree `a` and a D-module placed in degree `b` is their external product, placed in degree
`a + b`.
-/

universe w w' w'' u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSatake TopologicalSpace
open ComplexShape (up)
open DerivedCategory (singleFunctor singleFunctorIsoCompQ)

noncomputable section

namespace ComplementaryLemmas.ShriekTensor

section Biexact

variable {X Y Z : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {T : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S ⥤ SheafOfModules.{u} T) [F.Additive]
  [∀ M, (F.obj M).Additive] [SatakeTheory.IsBiexact F]
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} S)] [HasDerivedCategory.{w''} (SheafOfModules.{u} T)]

/-- The derived functor of a biexact functor at complexes. -/
def derivedBiexactObjIso (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    (L : CochainComplex (SheafOfModules.{u} S) ℤ) :
    ((SatakeTheory.derivedBiexact F).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj ((SatakeTheory.totalPairs F).obj (K, L)) :=
  ((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} R) (up ℤ))
    (HomologicalComplex.quasiIso (SheafOfModules.{u} S) (up ℤ))
    (SatakeTheory.totalBifunctor F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
    (SatakeTheory.derivedBiexact F)).app K).app L

/-- The derived functor of a biexact functor at two modules placed in one degree. -/
def derivedBiexactSingle {a b c : ℤ} (h : a + b = c) (M : SheafOfModules.{u} R)
    (N : SheafOfModules.{u} S) :
    ((SatakeTheory.derivedBiexact F).obj ((singleFunctor _ a).obj M)).obj
      ((singleFunctor _ b).obj N) ≅ (singleFunctor _ c).obj ((F.obj M).obj N) :=
  ((SatakeTheory.derivedBiexact F).obj _).mapIso ((singleFunctorIsoCompQ _ b).app N) ≪≫
    ((SatakeTheory.derivedBiexact F).mapIso ((singleFunctorIsoCompQ _ a).app M)).app _ ≪≫
    derivedBiexactObjIso F _ _ ≪≫
    DerivedCategory.Q.mapIso ((SatakeTheory.singlePairsIso F h).symm.app (M, N)) ≪≫
    (singleFunctorIsoCompQ _ c).symm.app ((F.obj M).obj N)

end Biexact

variable {k : Type u} [Field k]

/-- The same for D-modules on schemes, for a functor equal to the derived one. -/
def derivedBiexactSingleOfEq {X Y Z : Over (Spec (CommRingCat.of k))}
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [HasDerivedCategory.{w''} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    (F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf Z)) [F.Additive]
    [∀ M, (F.obj M).Additive] [SatakeTheory.IsBiexact F]
    {E : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) ⥤
        DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z))}
    (hE : E = SatakeTheory.derivedBiexact F) {a b c : ℤ} (h : a + b = c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    (E.obj ((singleFunctor _ a).obj M)).obj ((singleFunctor _ b).obj N) ≅
      (singleFunctor _ c).obj ((F.obj M).obj N) := by
  subst hE
  exact derivedBiexactSingle F h M N

variable [CharZero k] (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w''} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))]

/-- **The derived external product of two D-modules placed in the degrees `a` and `b`** is their
external product placed in the degree `a + b`. -/
def derivedExternalProductSingle {a b c : ℤ} (h : a + b = c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ((SatakeTheory.derivedExternalProduct X Y).obj ((singleFunctor _ a).obj M)).obj
        ((singleFunctor _ b).obj N) ≅
      (singleFunctor _ c).obj (((externalProduct X Y).obj M).obj N) :=
  derivedBiexactSingleOfEq (externalProduct X Y) (E := SatakeTheory.derivedExternalProduct X Y)
    (by unfold SatakeTheory.derivedExternalProduct; rfl) h M N

end ComplementaryLemmas.ShriekTensor
