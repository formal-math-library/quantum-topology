import Canon.Lemmas.ClassicalLanglands.DeRham.ClosedFunctions
import Canon.Lemmas.ClassicalLanglands.DeRham.ExtComparison
import Canon.Lemmas.ClassicalLanglands.DeRham.SheafFunctor

/-!
# The de Rham complex of sheaves is linear in the D-module

The functor from left `D_X`-modules to complexes of sheaves of vector spaces is linear over the base
field.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry DerivedGeometry

universe u

/-- Extending complexes along an embedding of shapes commutes with scalars. -/
theorem HomologicalComplex.extendMap_smul {ι ι' : Type*} {c : ComplexShape ι}
    {c' : ComplexShape ι'} {C R : Type*} [Category C] [HasZeroObject C] [Preadditive C] [Semiring R]
    [Linear R C] {K L : HomologicalComplex C c} (r : R) (f : K ⟶ L) (e : c.Embedding c') :
    extendMap (r • f) e = r • extendMap f e := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    simp [extendMap_f _ e hi]
  · exact (K.isZero_extend_X e i' fun i hi => hi' ⟨i, hi⟩).eq_of_src _ _

namespace ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sheafLinear sectionsAlgebra

instance (j : ℕ) : (formsSheaf X j).Linear k where
  map_smul {M N} f r := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun (η : RelativeForm (𝟙 X) ((forgetAction X).obj M) j U.unop)
      => RelativeForm.ext fun D v => by
        refine (constantSmul_app r f (op D.dom) (η.eval D v)).trans ?_
        change constantOperator X (op D.dom) r • (f.val.app (op D.dom) (η.eval D v) :
          N.val.obj (op D.dom)) = (mulOn X D.dom _ : (differentialOperatorSheaf X).obj.obj
            (op D.dom)) • (f.val.app (op D.dom) (η.eval D v) : N.val.obj (op D.dom))
        congr 1
        refine (mulOn_algebraMap (X := X) D.dom r).symm.trans (congrArg (mulOn X D.dom) ?_)
        refine ((restrictSections X D.le).commutes r).symm.trans (congrArg _ ?_)
        refine ((restrictSections X (le_top : U.unop ≤ ⊤)).commutes r).symm.trans (congrArg _ ?_)
        exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r))
          (Scheme.Hom.app_eq_appLE (f := X.hom) (U := ⊤)).symm)))

instance : (deRhamSheafNat X).Linear k where
  map_smul f r := HomologicalComplex.hom_ext _ _ fun j => (formsSheaf X j).map_smul r f

instance : (deRhamSheaf X).Linear k where
  map_smul f r := ObjectProperty.hom_ext _
    ((congrArg (HomologicalComplex.extendMap · ComplexShape.embeddingUpNat)
      ((deRhamSheafNat X).map_smul r f)).trans (HomologicalComplex.extendMap_smul r _ _))

end ClassicalLanglands

end
