import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Sites.Monoidal

/-!
# Tensor products of sheaves

The tensor product of two sheaves is the sheaf associated with the tensor product of the underlying
presheaves. It is additive, and it commutes with colimits if this is true for the coefficients.

## Main results

* `SheafTensor.preservesColimitsOfShape_tensorLeft`: tensor products commute with colimits.
* `SheafTensor.monoidalPreadditive`: tensor products are additive.
-/

universe v v' v₁ u u' u₁

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace SheafTensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {A : Type u'} [Category.{v'} A]
  [HasWeakSheafify J A]

/-- A functor on sheaves preserves colimits if it does so on the sheaves associated with
presheaves. -/
theorem preservesColimitsOfShape_of_presheafToSheaf {I : Type u₁} [Category.{v₁} I]
    [HasColimitsOfShape I A] {E : Type*} [Category* E] (G : Sheaf J A ⥤ E)
    [PreservesColimitsOfShape I (presheafToSheaf J A ⋙ G)] : PreservesColimitsOfShape I G where
  preservesColimit {K} := by
    let adj := sheafificationAdjunction J A
    let L := presheafToSheaf J A
    let e : (K ⋙ sheafToPresheaf J A) ⋙ L ≅ K :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫ K.rightUnitor
    have : PreservesColimitsOfShape I L :=
      adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
    have h : PreservesColimit ((K ⋙ sheafToPresheaf J A) ⋙ L) G :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit (K ⋙ sheafToPresheaf J A)))
        (isColimitOfPreserves (L ⋙ G) (colimit.isColimit (K ⋙ sheafToPresheaf J A)))
    exact preservesColimit_of_iso_diagram G e

/-- A functor on sheaves is additive if it is so on the sheaves associated with presheaves. -/
theorem additive_of_presheafToSheaf [Preadditive A] {E : Type*} [Category* E] [Preadditive E]
    (G : Sheaf J A ⥤ E) [(presheafToSheaf J A ⋙ G).Additive] : G.Additive :=
  Functor.additive_of_iso (F := sheafToPresheaf J A ⋙ presheafToSheaf J A ⋙ G)
    (Functor.isoWhiskerRight (asIso (sheafificationAdjunction J A).counit) G)

variable [MonoidalCategory A] [(J.W (A := A)).IsMonoidal]

attribute [local instance] Sheaf.monoidalCategory

variable (J A) in
/-- Sheafification turns tensor products with a presheaf into those with the associated sheaf. -/
def sheafTensorLeft (P : Cᵒᵖ ⥤ A) : tensorLeft P ⋙ presheafToSheaf J A ≅
    presheafToSheaf J A ⋙ tensorLeft ((presheafToSheaf J A).obj P) :=
  NatIso.ofComponents (fun Q ↦ (Functor.Monoidal.μIso (presheafToSheaf J A) P Q).symm) fun f ↦ by
    simp [Functor.OplaxMonoidal.δ_natural_right]

/-- Colimits commute with tensor products of sheaves if they do so with those of coefficients. -/
theorem preservesColimitsOfShape_tensorLeft {I : Type u₁} [Category.{v₁} I]
    [HasColimitsOfShape I A] (h : ∀ X : A, PreservesColimitsOfShape I (tensorLeft X))
    (F : Sheaf J A) : PreservesColimitsOfShape I (tensorLeft F) := by
  let L := presheafToSheaf J A
  have h₁ (P : Cᵒᵖ ⥤ A) : PreservesColimitsOfShape I (tensorLeft P) :=
    preservesColimitsOfShape_of_evaluation _ _ fun U ↦
      inferInstanceAs (PreservesColimitsOfShape I ((evaluation _ _).obj U ⋙ tensorLeft (P.obj U)))
  have : PreservesColimitsOfShape I L :=
    (sheafificationAdjunction J A).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesColimitsOfShape I (L ⋙ tensorLeft (L.obj F.obj)) :=
    preservesColimitsOfShape_of_natIso (J := I) (sheafTensorLeft J A F.obj)
  have := preservesColimitsOfShape_of_presheafToSheaf (I := I) (tensorLeft (L.obj F.obj))
  exact preservesColimitsOfShape_of_natIso (F := tensorLeft (L.obj F.obj))
    ((tensoringLeft _).mapIso ((asIso (sheafificationAdjunction J A).counit).app F))

attribute [local instance] Sheaf.braidedCategory

/-- Tensor products of sheaves are additive if those of coefficients are. -/
theorem monoidalPreadditive [Preadditive A] [MonoidalPreadditive A] [BraidedCategory A]
    [HasBinaryBiproducts A] : MonoidalPreadditive (Sheaf J A) := by
  let L := presheafToSheaf J A
  have : MonoidalPreadditive (Cᵒᵖ ⥤ A) := { }
  have : L.Additive := (sheafificationAdjunction J A).left_adjoint_additive
  have h₁ (F : Sheaf J A) : (tensorLeft F).Additive := by
    have : (L ⋙ tensorLeft (L.obj F.obj)).Additive :=
      Functor.additive_of_iso (sheafTensorLeft J A F.obj)
    have := additive_of_presheafToSheaf (tensorLeft (L.obj F.obj))
    exact Functor.additive_of_iso (F := tensorLeft (L.obj F.obj))
      ((tensoringLeft _).mapIso ((asIso (sheafificationAdjunction J A).counit).app F))
  have h₂ (F : Sheaf J A) : (tensorRight F).Additive :=
    Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight F)
  exact
    { whiskerLeft_zero {X _ _} := (tensorLeft X).map_zero _ _
      zero_whiskerRight {X _ _} := (tensorRight X).map_zero _ _
      whiskerLeft_add {X _ _} _ _ := (tensorLeft X).map_add
      add_whiskerRight {X _ _} _ _ := (tensorRight X).map_add }

end SheafTensor
