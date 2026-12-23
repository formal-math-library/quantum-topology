/-
The action of a monoidal category on a derived category.
-/
import Canon.Lemmas.ComplementaryLemmas.DerivedAction.Localization
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Actions on derived categories

Let a monoidal category `C` act on an abelian category `A` by exact functors `c ⊙ₗ -`.  Then it acts
on complexes in each degree, and on the derived category of `A` by the derived functors.

## Main definitions

* `ComplementaryLemmas.DerivedAction.complexAction`: the action on complexes.
* `ComplementaryLemmas.DerivedAction.derivedAction`: the action on the derived category.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction Localization

namespace ComplementaryLemmas.DerivedAction

variable (C A : Type*) [Category* C] [MonoidalCategory C] [Category* A]

section Complexes

variable [Preadditive A] [MonoidalLeftAction C A] [∀ c : C, ((curriedAction C A).obj c).Additive]
  {ι : Type*} (s : ComplexShape ι)

/-- **The action on complexes**, in each degree. -/
@[instance_reducible]
def complexAction : MonoidalLeftAction C (HomologicalComplex A s) where
  actionObj c K := (((curriedAction C A).obj c).mapHomologicalComplex s).obj K
  actionHomLeft f K := (NatTrans.mapHomologicalComplex ((curriedAction C A).map f) s).app K
  actionHomRight c _ _ g := (((curriedAction C A).obj c).mapHomologicalComplex s).map g
  actionAssocIso c c' K := HomologicalComplex.Hom.isoOfComponents (fun i => αₗ c c' (K.X i))
    fun i j _ => by
      change (αₗ c c' (K.X i)).hom ≫ c ⊴ₗ c' ⊴ₗ K.d i j =
        (c ⊗ c') ⊴ₗ K.d i j ≫ (αₗ c c' (K.X j)).hom
      simp
  actionUnitIso K := HomologicalComplex.Hom.isoOfComponents (fun i => λₗ (K.X i))
    fun i j _ => actionUnitIso_hom_naturality (K.d i j)
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := CategoryTheory.Functor.map_id _ _
  id_actionHomLeft c K := HomologicalComplex.hom_ext _ _ fun i => id_actionHomLeft c (K.X i)
  actionHom_comp f₁ f₂ g₁ g₂ := HomologicalComplex.hom_ext _ _ fun i => by
    have h := actionHom_comp f₁ f₂ (g₁.f i) (g₂.f i)
    simp only [actionHom_def] at h
    exact h
  actionAssocIso_hom_naturality f g h := HomologicalComplex.hom_ext _ _ fun i => by
    have h := actionAssocIso_hom_naturality f g (h.f i)
    simp only [actionHom_def] at h
    exact h
  actionUnitIso_hom_naturality f := HomologicalComplex.hom_ext _ _ fun i =>
    actionUnitIso_hom_naturality (f.f i)
  whiskerLeft_actionHomLeft c _ _ f K := HomologicalComplex.hom_ext _ _ fun i =>
    whiskerLeft_actionHomLeft c f (K.X i)
  whiskerRight_actionHomLeft c f K := HomologicalComplex.hom_ext _ _ fun i =>
    whiskerRight_actionHomLeft c f (K.X i)
  associator_actionHom c₁ c₂ c₃ K := HomologicalComplex.hom_ext _ _ fun i =>
    associator_actionHom c₁ c₂ c₃ (K.X i)
  leftUnitor_actionHom c K := HomologicalComplex.hom_ext _ _ fun i =>
    leftUnitor_actionHom c (K.X i)
  rightUnitor_actionHom c K := HomologicalComplex.hom_ext _ _ fun i =>
    rightUnitor_actionHom c (K.X i)

end Complexes

section Derived

variable [Abelian A] [HasDerivedCategory A] [MonoidalLeftAction C A]
  [∀ c : C, ((curriedAction C A).obj c).Additive]
  [∀ c : C, PreservesFiniteLimits ((curriedAction C A).obj c)]
  [∀ c : C, PreservesFiniteColimits ((curriedAction C A).obj c)]

/-- **The action on the derived category**, by the derived functors of the exact functors
`c ⊙ₗ -`. -/
@[instance_reducible]
def derivedAction : MonoidalLeftAction C (DerivedCategory A) :=
  letI := complexAction C A (ComplexShape.up ℤ)
  letI (c : C) : Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      ((curriedAction C (CochainComplex A ℤ)).obj c ⋙ DerivedCategory.Q)
      ((curriedAction C A).obj c).mapDerivedCategory :=
    ⟨((curriedAction C A).obj c).mapDerivedCategoryFactors⟩
  LocalizedAction.localizedAction DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    fun c => ((curriedAction C A).obj c).mapDerivedCategory

end Derived

end ComplementaryLemmas.DerivedAction
