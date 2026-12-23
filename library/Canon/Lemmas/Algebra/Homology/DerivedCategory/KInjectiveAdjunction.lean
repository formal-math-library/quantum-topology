import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude
import Canon.Lemmas.CategoryTheory.LocalizationRightAdjoint
import Canon.Lemmas.ClassicalLanglands.DerivedAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The derived functor of the right adjoint of an exact functor

An adjunction `F ⊣ G` of additive functors passes to homotopy categories. When `F` is exact, the
functor it induces on derived categories is left adjoint to the derived functor of `G` computed by
K-injective complexes.

## Main definitions

* `CategoryTheory.Adjunction.mapHomotopyCategory`
* `CategoryTheory.Adjunction.mapDerivedCategory`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)

/-- An adjunction of additive functors on the homotopy categories of complexes. -/
def mapHomotopyCategory :
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⊣ G.mapHomotopyCategory (ComplexShape.up ℤ) :=
  .mkOfUnitCounit
    { unit :=
        { app := fun K => (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
            (untransposeComplexHom adj (𝟙 ((F.mapHomologicalComplex _).obj K.as)))
          naturality := by
            rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩
            refine ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp f _).symm.trans
              (Eq.trans (congrArg _ ?_)
                ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _))
            ext n : 1
            change f.f n ≫ adj.homEquiv _ _ (𝟙 _) =
              adj.homEquiv _ _ (𝟙 _) ≫ G.map (F.map (f.f n))
            rw [adj.homEquiv_id, adj.homEquiv_id]
            exact adj.unit.naturality (f.f n) }
      counit :=
        { app := fun L => (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
            (transposeComplexHom adj (𝟙 ((G.mapHomologicalComplex _).obj L.as)))
          naturality := by
            rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩
            refine ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map_comp _ _).symm.trans
              (Eq.trans (congrArg _ ?_)
                ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map_comp _ f))
            ext n : 1
            change F.map (G.map (f.f n)) ≫ (adj.homEquiv _ _).symm (𝟙 _) =
              (adj.homEquiv _ _).symm (𝟙 _) ≫ f.f n
            rw [adj.homEquiv_symm_id, adj.homEquiv_symm_id]
            exact adj.counit.naturality (f.f n) }
      left_triangle := by
        ext K
        refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans
          (((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map_comp _ _).symm.trans
            ((congrArg _ ?_).trans ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map_id _)))
        ext n : 1
        change F.map (adj.homEquiv _ _ (𝟙 _)) ≫ (adj.homEquiv _ _).symm (𝟙 _) = 𝟙 _
        rw [adj.homEquiv_id, adj.homEquiv_symm_id]
        exact adj.left_triangle_components (K.as.X n)
      right_triangle := by
        ext L
        refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans
          (((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _).symm.trans
            ((congrArg _ ?_).trans ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_id _)))
        ext n : 1
        change adj.homEquiv _ _ (𝟙 _) ≫ G.map ((adj.homEquiv _ _).symm (𝟙 _)) = 𝟙 _
        rw [adj.homEquiv_id, adj.homEquiv_symm_id]
        exact adj.right_triangle_components (L.as.X n) }

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [(DerivedCategory.Qh (C := D)).IsLeftAdjoint]

/-- The functor induced by an exact left adjoint is left adjoint to the derived right adjoint. -/
def mapDerivedCategory : F.mapDerivedCategory ⊣ DerivedCategory.kInjectiveDerived G :=
  (((adj.mapHomotopyCategory.comp
    (Adjunction.ofIsLeftAdjoint (DerivedCategory.Qh (C := D)))).ofNatIsoLeft
      F.mapDerivedCategoryFactorsh.symm).ofLocalizationComp
        (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).ofNatIsoRight
          (Functor.associator _ _ _)

end CategoryTheory.Adjunction
