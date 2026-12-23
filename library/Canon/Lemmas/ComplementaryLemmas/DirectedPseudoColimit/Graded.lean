import Canon.Lemmas.ComplementaryLemmas.DirectedPseudoColimit.Criterion
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Families with finite support as a colimit of categories

The families of finite-dimensional vector spaces, indexed by a set, that are zero outside a finite
subset are the colimit of the categories of the families supported in the finite subsets, with the
inclusions as transition functors.
-/

noncomputable section

universe w

open CategoryTheory Bicategory Limits Published2
open scoped Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.DirectedPseudoColimit.Graded

variable (X C : Type w) [Category.{w} C]

/-- The families of objects that are zero outside a finite set of indices. -/
def supportedIn (A : Finset X) : ObjectProperty (X → C) :=
  fun V => ∀ x ∉ A, IsZero (V x)

variable {X C} in
/-- A family supported in a set is supported in every larger one. -/
theorem supportedIn_mono {A B : Finset X} (h : A ≤ B) : supportedIn X C A ≤ supportedIn X C B :=
  fun _ hV x hx => hV x fun hA => hx (h hA)

/-- The system of the families supported in the finite sets of indices, with the inclusions as
transition functors. -/
def system : Finset X ⥤ Cat.{w, w} where
  obj A := Cat.of (supportedIn X C A).FullSubcategory
  map h := (ObjectProperty.ιOfLE (supportedIn_mono (leOfHom h))).toCatHom

/-- The families with finite support. -/
def finiteSupport : ObjectProperty (X → C) :=
  fun V => ∃ A : Finset X, supportedIn X C A V

/-- The cocone of the inclusions in the category of the families with finite support. -/
def cocone : (system X C).toPseudofunctor' ⟶
    Bicolimit.constant (LocallyDiscrete (Finset X))
      (Cat.of (finiteSupport X C).FullSubcategory) where
  app A := (ObjectProperty.ιOfLE (fun _ hV => ⟨A.as, hV⟩)).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    ext V
    rfl
  naturality_id A := by
    ext V
    have h (V : (finiteSupport X C).FullSubcategory) : 𝟙 V ≫ 𝟙 V = 𝟙 V ≫ 𝟙 V ≫ 𝟙 V := by simp
    exact h _
  naturality_comp f g := by
    ext V
    have h (V : (finiteSupport X C).FullSubcategory) :
        𝟙 V ≫ 𝟙 V = 𝟙 V ≫ 𝟙 V ≫ 𝟙 V ≫ 𝟙 V ≫ 𝟙 V ≫ 𝟙 V := by simp
    exact h _

/-- The category of the families with finite support is the colimit of the categories of the
families supported in the finite sets of indices. -/
theorem isBicolimit_cocone : Bicolimit.IsBicolimit (cocone X C) := by
  refine (isBicolimit_iff _).2 ⟨fun V => ?_, fun A V W g g' h => ?_, fun A V W ψ => ?_⟩
  · obtain ⟨A, hA⟩ := V.property
    exact ⟨A, ⟨V.obj, hA⟩, ⟨Iso.refl _⟩⟩
  · have h : g.hom = g'.hom := congrArg
      (fun k : (leg (cocone X C) A).obj V ⟶ (leg (cocone X C) A).obj W => k.hom) h
    exact ⟨A, le_rfl, ObjectProperty.hom_ext _ h⟩
  · exact ⟨A, le_rfl, ObjectProperty.homMk ψ.hom,
      (Category.id_comp ψ).trans (Category.comp_id ψ).symm⟩

/-- For instance, the families of finite-dimensional vector spaces with finite support are the
colimit of those supported in the finite sets of indices. -/
theorem isBicolimit_cocone_vectorSpaces (X : Type) (k : Type) [Field k] :
    Bicolimit.IsBicolimit (cocone X (SmallModel.{0} (FGModuleCat.{0} k))) :=
  isBicolimit_cocone _ _

end ComplementaryLemmas.DirectedPseudoColimit.Graded
