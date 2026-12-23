import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Functorial embeddings into injective objects

In a Grothendieck abelian category there is a functor `E` preserving zero morphisms with injective
values and a natural monomorphism `X ⟶ E X`: the degree `0` term of a functorial K-injective
resolution, less its value at the zero object.

## Main results

* `CategoryTheory.exists_functorial_injective_mono`
-/

noncomputable section

universe w v u

open CategoryTheory Limits ZeroObject

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- Every object of a Grothendieck abelian category embeds functorially into an injective one, by
a functor that preserves zero morphisms. -/
theorem exists_functorial_injective_mono :
    ∃ (E : C ⥤ C) (_ : E.PreservesZeroMorphisms) (ι : 𝟭 C ⟶ E),
      (∀ X, Mono (ι.app X)) ∧ ∀ X, Injective (E.obj X) := by
  obtain ⟨R, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{w} C
  let S := HomologicalComplex.single C (ComplexShape.up ℤ) 0
  let F : C ⥤ C := S ⋙ R ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) 0
  let j : 𝟭 C ⟶ F := (HomologicalComplex.singleCompEvalIsoSelf C (ComplexShape.up ℤ) 0).inv ≫
    Functor.whiskerLeft S (Functor.whiskerRight η (HomologicalComplex.eval C (ComplexShape.up ℤ) 0))
  have hj : ∀ X, Mono (j.app X) := fun X => by
    have := (h (S.obj X)).1
    have : Mono (((η.app (S.obj X)).f 0)) := inferInstance
    exact @mono_comp _ _ _ _ _ _ inferInstance _ this
  have hF : ∀ X, Injective (F.obj X) := fun X => (h (S.obj X)).2.2.2 0
  let p (X : C) : F.obj X ⟶ F.obj 0 := F.map (0 : X ⟶ (0 : C))
  have hp : ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ p Y = p X := fun f =>
    (F.map_comp _ _).symm.trans (congrArg F.map (comp_zero))
  let E : C ⥤ C :=
    { obj := fun X => kernel (p X)
      map := fun {X Y} f => kernel.lift _ (kernel.ι (p X) ≫ F.map f) (by
        rw [Category.assoc, hp, kernel.condition])
      map_id := fun X => by ext; simp
      map_comp := fun f g => by ext; simp }
  refine ⟨E, ⟨fun X Y => ?_⟩,
    { app := fun X => kernel.lift _ (j.app X) (by
        have e := j.naturality (0 : X ⟶ (0 : C))
        rw [← e, Functor.id_map, zero_comp])
      naturality := fun X Y f => by
        ext
        simp only [Category.assoc, E, kernel.lift_ι, kernel.lift_ι_assoc, Functor.id_map]
        exact j.naturality f },
    fun X => ?_, fun X => ?_⟩
  · ext
    change kernel.lift _ _ _ ≫ kernel.ι (p Y) = 0 ≫ kernel.ι (p Y)
    have e : (0 : X ⟶ Y) = (0 : X ⟶ (0 : C)) ≫ 0 := zero_comp.symm
    rw [kernel.lift_ι, zero_comp, e, F.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ _) (kernel.condition (p X))).trans zero_comp
  · exact @mono_of_mono_fac _ _ _ _ _ _ _ (j.app X) (hj X) (kernel.lift_ι _ _ _)
  · let q : F.obj X ⟶ F.obj X := F.map (0 : X ⟶ (0 : C)) ≫ F.map (0 : (0 : C) ⟶ X)
    have hq : (𝟙 (F.obj X) - q) ≫ p X = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ← F.map_comp,
        (isZero_zero C).eq_of_src ((0 : (0 : C) ⟶ X) ≫ 0) (𝟙 (0 : C)), F.map_id,
        Category.comp_id, sub_self]
    let r : Retract (kernel (p X)) (F.obj X) :=
      { i := kernel.ι (p X)
        r := kernel.lift _ _ hq
        retract := by
          ext
          rw [Category.assoc, kernel.lift_ι, Category.id_comp, Preadditive.comp_sub,
            Category.comp_id, kernel.condition_assoc, zero_comp, sub_zero] }
    have := hF X
    exact r.injective

end CategoryTheory
