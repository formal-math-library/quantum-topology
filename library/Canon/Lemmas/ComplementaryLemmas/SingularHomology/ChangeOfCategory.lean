/-
Singular homology with coefficients in different categories.
-/
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Singular homology and functors of coefficients

An additive functor that preserves coproducts and homology takes singular homology with coefficients
in an object to singular homology with coefficients in its value.  So integral singular homology
with values in abelian groups is that with values in modules over the integers.

## Main results

* `ComplementaryLemmas.singularChainComplexIso`: the singular chains.
* `ComplementaryLemmas.singularHomologyIso`: singular homology.
* `ComplementaryLemmas.singularHomologyAddCommGrpIso`: integral singular homology in abelian groups.
-/

open CategoryTheory Limits AlgebraicTopology

universe w v v' u u'

noncomputable section

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]

/-- The sums of copies of the value of a functor that preserves coproducts. -/
def sigmaConstIso (R : C) : sigmaConst.{w}.obj (F.obj R) ≅ sigmaConst.{w}.obj R ⋙ F :=
  NatIso.ofComponents (fun J => (PreservesCoproduct.iso F fun _ : J => R).symm) fun {J J'} f => by
    refine Sigma.hom_ext _ _ fun j => ?_
    simp [← Functor.map_comp]

/-- The singular chains with coefficients in the value of a functor. -/
def singularChainComplexIso (R : C) : (singularChainComplexFunctor D).obj (F.obj R) ≅
    (singularChainComplexFunctor C).obj R ⋙ F.mapHomologicalComplex _ :=
  Functor.isoWhiskerLeft TopCat.toSSet.{w}
    (Functor.isoWhiskerRight ((SimplicialObject.whiskering (Type w) D).mapIso (sigmaConstIso F R))
        (alternatingFaceMapComplex D) ≪≫
      Functor.isoWhiskerLeft ((SimplicialObject.whiskering (Type w) C).obj (sigmaConst.{w}.obj R))
        (eqToIso (map_alternatingFaceMapComplex F)).symm)

variable [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology]

/-- The homology of complexes and a functor that preserves homology. -/
def mapHomologyFunctorIso (c : ComplexShape ℕ) (n : ℕ) :
    F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c n ≅
      HomologicalComplex.homologyFunctor C c n ⋙ F :=
  NatIso.ofComponents (fun K => (K.sc n).mapHomologyIso F) fun f =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C c n).map f) F

/-- **Singular homology with coefficients in the value of a functor.** -/
def singularHomologyIso (n : ℕ) (R : C) :
    (singularHomologyFunctor D n).obj (F.obj R) ≅ (singularHomologyFunctor C n).obj R ⋙ F :=
  Functor.isoWhiskerRight (singularChainComplexIso F R)
      (HomologicalComplex.homologyFunctor D _ n) ≪≫
    Functor.isoWhiskerLeft ((singularChainComplexFunctor C).obj R) (mapHomologyFunctorIso F _ n)

/-- **Integral singular homology in abelian groups** is that in modules over the integers. -/
def singularHomologyAddCommGrpIso (n : ℕ) :
    (singularHomologyFunctor AddCommGrpCat.{u} n).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ≅
      (singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ)) ⋙
        forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u} :=
  singularHomologyIso (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}) n
    (ModuleCat.of ℤ (ULift.{u} ℤ))

end ComplementaryLemmas
