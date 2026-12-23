import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe u

namespace LagrangianWidening.CentralFunctorTypes

open CategoryTheory MonoidalCategory

/-- DGNO's embedding `X ↦ (X, c_{-,X})` of a braided category into its centre (in Mathlib's
`Center C`, the half-braiding `c_{U,X}⁻¹`: `Center.ofBraided` for the reverse braiding), as a
central functor. -/
noncomputable def ofBraided (C : Type*) [Category C] [MonoidalCategory C] [BraidedCategory C] :
    CentralFunctor C C :=
  let _inst : BraidedCategory (Center C) := reverseBraiding (Center C)
  have hβ : ∀ A B : Center C, (β_ A B).hom.f = (B.2.β A.1).inv := fun A B => by
    show inv (B.2.β A.1).hom = _
    simp
  ⟨@Center.ofBraided C _ _ (reverseBraiding C),
    { toMonoidal := inferInstance
      braided := fun X Y => by
        apply Center.ext
        simp only [Center.comp_f, Center.ofBraided_μ_f, Center.ofBraided_map_f, hβ]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }⟩

/-- The central functor `Type u ⥤ Z(Type u)`, `X ↦ (X, c_{-,X})`, for the cartesian braiding of
types. -/
noncomputable def types : CentralFunctor (Type u) (Type u) :=
  ofBraided (Type u)

/-- The central functor on types sends a type `X` to `X` itself, with the half-braiding whose
inverse is the swap `U × X → X × U` of the cartesian braiding. -/
theorem types_obj (X U : Type u) :
    (types.toFunctor.obj X).1 = X ∧
      ((types.toFunctor.obj X).2.β U).inv = (β_ U X).hom :=
  ⟨rfl, rfl⟩

/-- The source's standing assumption fails at this instance: `Type u` carries no preadditive
structure (so it is no `k`-linear tensor category, and no functor into it is additive). -/
theorem isEmpty_preadditive : IsEmpty (Preadditive (Type u)) :=
  ⟨fun P => by
    let _ := P
    exact PEmpty.elim ((0 : (PUnit.{u + 1} : Type u) ⟶ (PEmpty.{u + 1} : Type u)) PUnit.unit)⟩

end LagrangianWidening.CentralFunctorTypes
