/-
Symmetric monoidal functors on decorated cobordisms, on representatives and on the category.
-/
import Canon.Lemmas.Checks.Proofs.RadicalQuotient
import Canon.Lemmas.FurtherTheory.GraphTheory.FunctorTrace

/-!
# Functors on decorated cobordisms given on representatives

Decorated surfaces and the diffeomorphism classes of decorated cobordisms form a symmetric monoidal
category.  The data `DGGPR.IsGraphFunctor` are, up to isomorphism, the braided functors on it.

## Main results

* `DGGPR.isGraphFunctor_iff_exists_braided`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
open SkeinStructure.GraphBasis GraphCob FurtherTheory.GraphTheory

universe w w' v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type w} [Category.{w'} V] [MonoidalCategory V] [BraidedCategory V]
  {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {m : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {i : 𝟙_ V ≅ obj DecoratedSurface.empty}

/-- `DGGPR.IsGraphFunctor` **holds exactly for the data that come from a symmetric monoidal
functor**: they are isomorphic to a braided functor on the symmetric monoidal category of decorated
surfaces and diffeomorphism classes of decorated cobordisms. -/
theorem isGraphFunctor_iff_exists_braided :
    IsGraphFunctor obj map m i ↔ ∃ (F : GraphCob C ⥤ V) (_ : F.Braided)
      (e : ∀ S : GraphCob C, F.obj S ≅ obj S.surface),
      (∀ {S T : GraphCob C} (M : DecoratedCobordism S.surface T.surface),
        F.map (homMk M) ≫ (e T).hom = (e S).hom ≫ map M) ∧
      (∀ S T : GraphCob C, μ F S T ≫ (e (S ⊗ T)).hom =
        ((e S).hom ⊗ₘ (e T).hom) ≫ (m S.surface T.surface).hom) ∧
      ε F ≫ (e (𝟙_ (GraphCob C))).hom = i.hom := by
  constructor
  · intro h
    let := (graphFunctorMonoidal h).toMonoidal
    refine ⟨graphFunctor h, { braided := graphFunctor_braided h }, fun _ => Iso.refl _,
      fun M => ?_, fun S T => ?_, ?_⟩
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans
        ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
    · exact Category.comp_id _
  · rintro ⟨F, _, e, hF, hm, hi⟩
    have h : IsGraphFunctor (fun S => F.obj ⟨S⟩)
        (fun {S T} M => F.map (homMk (S := ⟨S⟩) (T := ⟨T⟩) M)) (fun S T => μIso F ⟨S⟩ ⟨T⟩)
        (εIso F) := by
      have hA {S T : GraphCob C} (g : SurfaceIso S.surface T.surface)
          {A : DecoratedCobordism S.surface T.surface} (h : A.IsMappingCylinder g.toDiffeomorph) :
          F.map (homMk A) = F.map (ofIso g) := congrArg F.map (ofIso_eq_homMk g h).symm
      exact
      { map_comp := fun {S T U} M N X h =>
          (congrArg F.map (homMk_comp (S := ⟨S⟩) (T := ⟨T⟩) (U := ⟨U⟩) h)).symm.trans
            (F.map_comp _ _)
        μ_natural := fun {S T S' T'} M M' X h => (μ_natural F _ _).trans
          (congrArg (μ F _ _ ≫ F.map ·)
            (homMk_tensor (S := ⟨S⟩) (T := ⟨T⟩) (S' := ⟨S'⟩) (T' := ⟨T'⟩) h))
        map_congr := fun M M' h => congrArg F.map (homMk_congr h)
        map_id := fun S I h => (hA (S := ⟨S⟩) (T := ⟨S⟩) (SurfaceIso.refl S) h).trans (F.map_id ⟨S⟩)
        associativity := fun S T U A h => by
          refine (congrArg (_ ≫ _ ≫ ·) (hA (S := ⟨(S.sum T).sum U⟩) (T := ⟨S.sum (T.sum U)⟩)
            (SurfaceIso.sumAssoc S T U) h)).trans ?_
          exact associativity F (⟨S⟩ : GraphCob C) ⟨T⟩ ⟨U⟩
        left_unitality := fun S A h => by
          refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) (hA (S := ⟨DecoratedSurface.empty.sum S⟩)
            (T := ⟨S⟩) (SurfaceIso.emptySum S) h)).symm
          exact left_unitality F (⟨S⟩ : GraphCob C)
        right_unitality := fun S A h => by
          refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) (hA (S := ⟨S.sum DecoratedSurface.empty⟩)
            (T := ⟨S⟩) (SurfaceIso.sumEmpty S) h)).symm
          exact right_unitality F (⟨S⟩ : GraphCob C)
        braided := fun S T B h => by
          refine (congrArg (_ ≫ ·) (hA (S := ⟨S.sum T⟩) (T := ⟨T.sum S⟩)
            (SurfaceIso.sumComm S T) h)).trans ?_
          exact Functor.LaxBraided.braided (F := F) (⟨S⟩ : GraphCob C) ⟨T⟩ }
    obtain rfl : (fun S T =>
        ((e ⟨S⟩).symm ⊗ᵢ (e ⟨T⟩).symm) ≪≫ μIso F ⟨S⟩ ⟨T⟩ ≪≫ e ⟨S.sum T⟩) = m := by
      funext S T
      refine Iso.ext (((congrArg (_ ≫ ·) (hm ⟨S⟩ ⟨T⟩)).trans ?_))
      simp [tensorHom_comp_tensorHom_assoc]
    obtain rfl : εIso F ≪≫ e ⟨DecoratedSurface.empty⟩ = i := Iso.ext hi
    exact DefectTQFT.isGraphFunctor_of_iso h (fun S => e ⟨S⟩) fun M => hF M

end DGGPR
