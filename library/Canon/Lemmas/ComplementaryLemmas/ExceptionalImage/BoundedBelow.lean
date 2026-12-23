import Canon.Lemmas.MicrolocalSheaf.Derived.Plus

/-!
# Right derived functors on bounded below complexes

A functor on the derived category with the values of an additive functor `F` on K-injective
complexes is the right derived functor of `F` on bounded below complexes.

## Main results

* `ComplementaryLemmas.rightDerivedPlusιIso`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory DerivedCategory

noncomputable section

namespace ComplementaryLemmas

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

/-- A bounded below complex of injective objects is K-injective. -/
theorem isKInjective_model (L : HomotopyCategory.Plus (InjectiveObject A)) :
    CochainComplex.IsKInjective
      ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L).obj.as := by
  obtain ⟨n, hn⟩ : ∃ n,
      CochainComplex.IsStrictlyGE ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L).1.as n :=
    (HomotopyCategory.plus_quotient_obj_iff _).1
      ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L).2
  exact CochainComplex.isKInjective_of_injective _ n

variable [EnoughInjectives A] [HasDerivedCategory.{w₁} A] {B : Type u₂} [Category.{v₂} B]
  [Abelian B] [HasDerivedCategory.{w₂} B] {F : A ⥤ B} [F.Additive]
  {T : DerivedCategory A ⥤ DerivedCategory B}

/-- A functor on the derived category with the values of `F` on K-injective complexes is the right
derived functor of `F` on bounded below complexes. -/
def rightDerivedPlusιIso
    (α : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ T)
    (h : ∀ K : CochainComplex A ℤ, K.IsKInjective → IsIso (α.app K)) :
    F.rightDerivedFunctorPlus ⋙ Plus.ι ≅ Plus.ι ⋙ T :=
  Plus.natIsoOfModel (Functor.isoWhiskerRight F.rightDerivedModelIso Plus.ι ≪≫
    NatIso.ofComponents (fun L ↦ @asIso _ _ _ _ _ (h _ (isKInjective_model L))) fun f ↦ by
      obtain ⟨g, hg⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective
        ((InjectiveObject.ι A).mapHomotopyCategoryPlus.map f).hom
      have e₁ : Plus.ι.map (Plus.Qh.map (F.mapHomotopyCategoryPlus.map
          ((InjectiveObject.ι A).mapHomotopyCategoryPlus.map f))) =
          DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g) := by
        change DerivedCategory.Qh.map ((F.mapHomotopyCategory (ComplexShape.up ℤ)).map
          ((InjectiveObject.ι A).mapHomotopyCategoryPlus.map f).hom) = _
        rw [← hg]
        rfl
      have e₂ : Plus.ι.map ((Plus.modelFunctor A).map f) = DerivedCategory.Q.map g := by
        change DerivedCategory.Qh.map ((InjectiveObject.ι A).mapHomotopyCategoryPlus.map f).hom = _
        rw [← hg]
        rfl
      exact (congrArg (· ≫ _) e₁).trans ((α.naturality g).trans
        (congrArg (_ ≫ T.map ·) e₂.symm)))

end ComplementaryLemmas
