import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.AlgebraicTopology.Quasicategory.KanExtension
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.ENat.Basic

/-!
# Truncated simplex categories and skeletal filtrations

Full subcategories of the categories of finite ordinals without `[0]` and with a bound on the
length, and the filtered object that a simplicial object of an ∞-category gives by its skeleta.
-/

universe v v' u u'

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

/-- The ordinals `[k]` with `1 ≤ k ≤ n`, with strictly monotone maps. -/
abbrev SemiSimplexCategory.NonunitalTruncated (n : ℕ∞) : Type :=
  ObjectProperty.FullSubcategory fun a : SemiSimplexCategory => 1 ≤ a.len ∧ (a.len : ℕ∞) ≤ n

/-- The ordinals `[k]` with `1 ≤ k ≤ n`, with the monomorphisms of the simplex category. -/
abbrev SimplexCategory.MonoTruncated (n : ℕ∞) : Type :=
  ObjectProperty.FullSubcategory
    fun a : WideSubcategory (MorphismProperty.monomorphisms SimplexCategory) =>
      1 ≤ a.obj.len ∧ (a.obj.len : ℕ∞) ≤ n

/-- The pairs of an integer `n` and an ordinal `[k]` with `k ≤ n`. -/
def SimplexCategory.skeletalFiltrationIndex :
    ObjectProperty (ULift.{u} ℤ × (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
  fun x => ((AsSmall.down.obj x.2.unop).len : ℤ) ≤ x.1.down


/-- The inclusion of the ordinals of length at most `k` as the pairs with first entry `k`. -/
def SimplexCategory.skeletalFiltrationIndex.fiberIncl (k : ℕ) :
    (AsSmall.{u} (SimplexCategory.Truncated k))ᵒᵖ ⥤
      SimplexCategory.skeletalFiltrationIndex.{u}.FullSubcategory where
  obj x := ⟨(ULift.up (k : ℤ), op (AsSmall.up.obj (AsSmall.down.obj x.unop).obj)), by
    change (((AsSmall.down.obj x.unop).obj.len : ℕ) : ℤ) ≤ (k : ℤ)
    exact_mod_cast (AsSmall.down.obj x.unop).property⟩
  map f := ObjectProperty.homMk (𝟙 _, (AsSmall.up.map (AsSmall.down.map f.unop).hom).op)


namespace SSet

/-- The filtered object `D`, with `η` as unit, is the skeletal filtration of the simplicial object
`X`: over the pairs of an integer `n` and an ordinal `[k]` with `k ≤ n`, it is the left Kan
extension of `X` at the second entry along the projection to the first. -/
def IsSkeletalFiltration {C : SSet.{u}} (X : nerve (AsSmall.{u} SimplexCategory)ᵒᵖ ⟶ C)
    (D : FilteredObject C)
    (η : Δ[1] ⊗ nerve SimplexCategory.skeletalFiltrationIndex.{u}.FullSubcategory ⟶ C) : Prop :=
  IsLeftKanExtension
    (nerveMap (ObjectProperty.ι _ ⋙ CategoryTheory.Prod.fst (ULift.{u} ℤ) _))
    (nerveMap (ObjectProperty.ι _ ⋙ CategoryTheory.Prod.snd _ (AsSmall.{u} SimplexCategory)ᵒᵖ)
      ≫ X) D η

end SSet
