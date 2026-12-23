import Canon.Lemmas.ComplementaryLemmas.ModuleAction.Families
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Actions of vector spaces

Vector spaces over `ℚ` act on families of vector spaces, and in many ways on a codiscrete category.
-/

universe v u

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace ComplementaryLemmas.ModuleAction

open AlgebraicGeometry MonoidalLeftAction

/-- Vector spaces act on families of vector spaces, `(V · W)(x) = V ⊗ W(x)`. -/
abbrev famAction (X : Type) : MonoidalLeftAction (ModuleCat.{0} ℚ) (X → ModuleCat.{0} ℚ) :=
  actionOfMonoidalFunctorToEndofunctorMop (Functor.pi' (fun _ : X => 𝟭 (ModuleCat.{0} ℚ)) ⋙
    curriedActionMop (X → ModuleCat.{0} ℚ) (X → ModuleCat.{0} ℚ))

theorem isCocomplete_famAction (X : Type) : IsCocomplete (famAction X) where
  hasColimits := hasColimits_pi (ModuleCat.{0} ℚ) X
  preservesColimits_actionLeft V := inferInstanceAs (PreservesColimits
    (tensorLeft (show X → ModuleCat.{0} ℚ from fun _ => V)))
  preservesColimits_actionRight W := preservesColimits_of_eval _ fun x =>
    (isCocomplete_moduleCat ℚ).preservesColimits_actionRight (W x)

theorem isLinear_restrictFam_famAction {X X' : Type} (f : X' → X) :
    IsLinear (𝟭 (ModuleCat.{0} ℚ)) (famAction X) (famAction X') (restrictFam _ f)
      (Iso.refl _) where
  preservesColimits := preservesColimits_restrictFam _ f
  unit W := by
    ext x : 1
    change 𝟙 _ ▷ W (f x) ≫ 𝟙 _ ≫ (𝟙 _ ▷ W (f x) ≫ (λ_ _).hom) = 𝟙 _ ▷ W (f x) ≫ (λ_ _).hom
    simp only [id_whiskerRight, Category.id_comp]
  assoc V V' W := by
    ext x : 1
    change 𝟙 _ ▷ W (f x) ≫ 𝟙 _ ≫ (𝟙 _ ▷ W (f x) ≫ (α_ _ _ _).hom) =
      (𝟙 _ ▷ W (f x) ≫ (α_ _ _ _).hom) ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

section Codiscrete

/-- Every cocone in a codiscrete category is a colimit. -/
def isColimitCodiscrete {A J : Type*} [Category J] {K : J ⥤ Codiscrete A} (c : Cocone K) :
    IsColimit c where
  desc _ := ()

/-- Vector spaces act on the codiscrete category with two objects, all of them by `f`. -/
@[reducible]
def codiscreteAction (f : ULift.{1} Bool → ULift.{1} Bool) :
    MonoidalLeftAction (ModuleCat.{0} ℚ) (Codiscrete (ULift.{1} Bool)) where
  actionObj _ x := ⟨f x.as⟩
  actionHomLeft _ _ := ()
  actionHomRight _ _ _ _ := ()
  actionHom _ _ := ()
  actionAssocIso _ _ _ := Codiscrete.iso _ _
  actionUnitIso _ := Codiscrete.iso _ _

theorem preservesColimits_codiscrete {E : Type 1} [Category.{0} E]
    (F : E ⥤ Codiscrete (ULift.{1} Bool)) : PreservesColimits F where
  preservesColimitsOfShape := ⟨fun {_} => ⟨fun {_} _ => ⟨isColimitCodiscrete _⟩⟩⟩

theorem isCocomplete_codiscreteAction (f : ULift.{1} Bool → ULift.{1} Bool) :
    IsCocomplete (codiscreteAction f) where
  hasColimits := ⟨fun _ _ => ⟨fun _ => ⟨⟨⟨⟨⟨true⟩⟩, Codiscrete.natTrans⟩, isColimitCodiscrete _⟩⟩⟩⟩
  preservesColimits_actionLeft _ := preservesColimits_codiscrete _
  preservesColimits_actionRight _ := preservesColimits_codiscrete _

end Codiscrete

variable (𝒜 : Type u) [Category.{v} 𝒜]

/-- The constant presheaf `D-mod(S) = Vect_ℚ`. -/
abbrev constVect : 𝒜ᵒᵖ ⥤ Cat.{0, 1} := (Functor.const _).obj (Cat.of (ModuleCat.{0} ℚ))

instance (S : 𝒜ᵒᵖ) : MonoidalCategory ((constVect 𝒜).obj S) :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))

instance {S S' : 𝒜ᵒᵖ} (f : S ⟶ S') : ((constVect 𝒜).map f).toFunctor.Monoidal :=
  inferInstanceAs (𝟭 (ModuleCat.{0} ℚ)).Monoidal

end ComplementaryLemmas.ModuleAction
