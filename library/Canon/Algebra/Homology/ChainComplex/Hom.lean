import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.LinearAlgebra.Basis.Defs

open CategoryTheory CochainComplex.HomComplex

universe u

namespace ChainComplex

section InternalHom

variable {R : Type u} [CommRing R]

noncomputable def internalHom (X Y : ChainComplex (ModuleCat.{u} R) ℤ) :
    ChainComplex (ModuleCat.{u} R) ℤ where
  X n := ModuleCat.of R (Cochain ((cochainComplexEquivalence (ModuleCat.{u} R)).functor.obj X)
    ((cochainComplexEquivalence (ModuleCat.{u} R)).functor.obj Y) (-n))
  d n m := ModuleCat.ofHom (δ_hom R _ _ (-n) (-m))
  shape n m h := by
    simp only [ComplexShape.down_Rel] at h
    ext1
    exact LinearMap.ext fun z => δ_shape _ _ (by omega) z
  d_comp_d' n m l _ _ := by
    ext1
    exact LinearMap.ext fun z => δ_δ _ _ _ z

noncomputable def internalHom.component {X Y : ChainComplex (ModuleCat.{u} R) ℤ} {n : ℤ}
    (f : (internalHom X Y).X n) (i j : ℤ) (h : i + n = j) : X.X i ⟶ Y.X j :=
  (X.XIsoOfEq (neg_neg i)).inv ≫
    Cochain.v (F := (cochainComplexEquivalence (ModuleCat.{u} R)).functor.obj X)
      (G := (cochainComplexEquivalence (ModuleCat.{u} R)).functor.obj Y) f (-i) (-j)
      (by omega) ≫ (Y.XIsoOfEq (neg_neg j)).hom

end InternalHom

section BasedInjection

variable {R : Type u} [Ring R]

def IsBasedInjection {C C' : ChainComplex (ModuleCat.{u} R) ℤ} {ι ι' : ℤ → Type*}
    (b : ∀ n, Module.Basis (ι n) R (C.X n)) (b' : ∀ n, Module.Basis (ι' n) R (C'.X n))
    (f : C ⟶ C') : Prop :=
  ∀ n, Function.Injective (f.f n).hom ∧ Set.range ((f.f n).hom ∘ b n) ⊆ Set.range (b' n)

end BasedInjection

end ChainComplex
