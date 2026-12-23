import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Complexes adapted to a right derived functor of unbounded complexes

A map `η : F ⟶ RF` to a functor on the derived category that is invertible on K-injective
complexes is invertible on every bounded below complex with terms in a class adapted to `F`.

## Main results

* `CategoryTheory.Functor.IsAcyclicClass.isIso_app_of_isStrictlyGE`
-/

universe w w' v v' u u'

open CategoryTheory Limits

namespace CategoryTheory.Functor.IsAcyclicClass

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] {D : Type u'}
  [Category.{v'} D] [Abelian D] {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
  {P : ObjectProperty C} [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  {RF : DerivedCategory C ⥤ DerivedCategory D}
  (η : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
    DerivedCategory.Q ⋙ RF)

/-- A map to a derived functor invertible on K-injective complexes is invertible on bounded below
complexes with terms in an adapted class. -/
theorem isIso_app_of_isStrictlyGE (hP : IsAcyclicClass F P)
    (hη : ∀ I : CochainComplex C ℤ, I.IsKInjective → IsIso (η.app I))
    (K : CochainComplex C ℤ) (a : ℤ) [hK : K.IsStrictlyGE a] (hKX : ∀ n, P (K.X n)) :
    IsIso (η.app K) := by
  obtain ⟨L, hL, i, hi⟩ :=
    CochainComplex.Plus.exists_quasiIso_injective (⟨K, a, hK⟩ : CochainComplex.Plus C) a
  let I := ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj
  have hI : I.IsStrictlyGE a := by
    have := hL
    exact (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ _).2 this
  have hI' : ∀ n, Injective (I.X n) := fun n ↦ (L.obj.X n).property
  have : QuasiIso i.hom := hi
  have h₁ : IsIso (η.app I) := hη I (CochainComplex.isKInjective_of_injective I a)
  have h₂ : IsIso ((F.mapHomologicalComplex _ ⋙ DerivedCategory.Q).map i.hom) := by
    have : QuasiIso ((F.mapHomologicalComplex _).map i.hom) :=
      hP.quasiIso_map i.hom a a hKX fun n ↦ hP.of_injective _
    dsimp
    infer_instance
  have h₃ : IsIso ((DerivedCategory.Q ⋙ RF).map i.hom) := by
    dsimp
    infer_instance
  exact IsIso.of_isIso_fac_right (η.naturality i.hom).symm

end CategoryTheory.Functor.IsAcyclicClass
