/-
The functors on the category of decorated cobordisms.
-/
import Canon.Lemmas.Checks.DecoratedCobordismCat.Category

/-!
# Functors on the category of decorated cobordisms

The pairs of maps of `CGP.IsCobordismFunctor` are the functors on the category of decorated
cobordisms, whose morphisms are the diffeomorphism classes and whose composition is the gluing.

## Main results

* `CGP.exists_category_isCobordismFunctor_iff`.
-/

open scoped Manifold ContDiff
open CategoryTheory

universe v u

noncomputable section

namespace CGP

/-- **The pairs of maps of `CGP.IsCobordismFunctor` are the functors on the category of decorated
cobordisms.**  The decorated surfaces are the objects of a category whose morphisms are the classes
of decorated cobordisms up to diffeomorphism, whose identities are the classes of the identity
cylinders and whose composition is the gluing; and a pair of maps on decorated surfaces and
cobordisms satisfies `CGP.IsCobordismFunctor` exactly when it comes from a functor on this category,
which is then the only one. -/
theorem exists_category_isCobordismFunctor_iff (r : ℕ) [NeZero r] :
    ∃ (_ : Category.{1} (DecoratedSurface r))
      (cls : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (S ⟶ T)),
      (∀ {S T : DecoratedSurface r} (f : S ⟶ T), ∃ M, cls M = f) ∧
      (∀ {S T} (M M' : DecoratedCobordism S T), cls M = cls M' ↔ M.IsDiffeomorphic M') ∧
      (∀ {S} (I : DecoratedCobordism S S),
        I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) → cls I = 𝟙 S) ∧
      (∀ {S T U} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U) X,
        M.IsGluing N X → cls M ≫ cls N = cls X) ∧
      ∀ {C : Type u} [Category.{v} C] (obj : DecoratedSurface r → C)
        (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)),
        IsCobordismFunctor obj map ↔ ∃! F : DecoratedSurface r ⥤ C,
          F.obj = obj ∧ ∀ {S T} (M : DecoratedCobordism S T), F.map (cls M) ≍ map M := by
  let i : Category.{1} (DecoratedSurface r) := inferInstanceAs (Category (Checks.Cob r))
  refine ⟨i, Checks.Cob.hom, Checks.Cob.exists_hom, fun _ _ => Checks.Cob.mk_eq_mk_iff,
    fun _ => Checks.Cob.hom_eq_id, fun _ _ _ h => Checks.Cob.comp_mk h,
    fun {C} _ obj map => ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨Checks.Cob.functor h, ⟨rfl, fun _ => HEq.rfl⟩, fun F ⟨hF, hF'⟩ => ?_⟩
    refine Functor.hext (congrFun hF) fun S T f => ?_
    obtain ⟨M, rfl⟩ := Checks.Cob.exists_hom f
    exact hF' M
  · rintro ⟨F, ⟨rfl, hF⟩, -⟩
    obtain rfl : (fun {S T : DecoratedSurface r} (M : DecoratedCobordism S T) =>
        F.map (Checks.Cob.hom M)) = @map := by
      funext S T M
      exact eq_of_heq (hF M)
    exact Checks.Cob.isCobordismFunctor F

end CGP
