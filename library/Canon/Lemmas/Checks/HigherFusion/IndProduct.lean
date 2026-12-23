/-
The ind-completion of a product of tensor categories is a product of the ind-completions.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product
import Canon.Lemmas.CategoryTheory.IndDiagram.Embed
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndProduct

/-!
# Ind-completion of products of tensor categories

* `Checks.TensorCatC.indProduct`: a product of tensor categories in finitely cocomplete categories
  becomes one in the presentable setting.
* `Checks.TensorCatC.indProductIso`: the two products agree on the objects of the given tensor
  categories.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat HigherFusion
open CategoryTheory.IndDiagram

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Checks.TensorCatC

variable {k : Type u} [Field k] {A B E : TensorCatC k} (T : TensorCatC.Product A B E)

/-- The functor of pairs of a product is its curried form, uncurried. -/
abbrev curryIso : T.functor ≅ Functor.uncurry.obj (Functor.curry.obj T.functor) :=
  (Functor.currying.counitIso.app T.functor).symm

/-- The curried form of the functor of pairs is monoidal. -/
@[instance_reducible]
def monoidalUncurryCurry : (Functor.uncurry.obj (Functor.curry.obj T.functor)).Monoidal :=
  .transport (curryIso T)

attribute [local instance] monoidalUncurryCurry

/-- The ind-completion of a product of tensor categories. -/
noncomputable def indProduct : TensCat.Product A.ind B.ind E.ind where
  functor := Functor.uncurry.obj (map₂ (Functor.curry.obj T.functor))
  monoidal := monoidalUncurry (Functor.curry.obj T.functor)
  isDeligneKellyProduct := (isDeligneKellyProduct_map₂ T.isDeligneKellyProduct).of_iso
    (Functor.currying.unitIso.app _)

/-- A tensor category in its ind-completion. -/
abbrev indEmbed (A : TensorCatC k) : A.carrier ⥤ A.ind.carrier :=
  embed

/-- A tensor category is a monoidal subcategory of its ind-completion. -/
instance (A : TensorCatC k) : (indEmbed A).Monoidal :=
  embedMonoidal

/-- The product of the ind-completions restricts to the given product. -/
noncomputable def indProductIso :
    T.functor ⋙ indEmbed E ≅ (indEmbed A).prod (indEmbed B) ⋙ (indProduct T).functor :=
  NatIso.ofComponents
    (fun p => ((compEmbedIso (Functor.curry.obj T.functor)).app p.1).app p.2)
    fun {p q} f => hom_ext fun _ => congrArg Point.mk
      (show T.functor.map f ≫ 𝟙 (T.functor.obj q) = 𝟙 (T.functor.obj p) ≫
          T.functor.map (Prod.mkHom f.1 (𝟙 p.2)) ≫ T.functor.map (Prod.mkHom (𝟙 q.1) f.2) by
        rw [← T.functor.map_comp, Category.comp_id, Category.id_comp]
        congr 1
        ext <;> simp)

/-- The restriction is monoidal. -/
instance : NatTrans.IsMonoidal (indProductIso T).hom where
  unit := hom_ext fun _ => congrArg Point.mk
    (show (𝟙 (𝟙_ E.carrier) ≫ ε T.functor) ≫ 𝟙 (T.functor.obj (𝟙_ (A.carrier × B.carrier))) =
      (ε T.functor ≫ 𝟙 _) ≫ T.functor.map (𝟙 (𝟙_ (A.carrier × B.carrier))) ≫
        T.functor.map (𝟙 (𝟙_ (A.carrier × B.carrier))) by simp)
  tensor p q := hom_ext fun _ => congrArg Point.mk
    (show (𝟙 (T.functor.obj p ⊗ T.functor.obj q) ≫ μ T.functor p q) ≫ 𝟙 (T.functor.obj (p ⊗ q)) =
      (𝟙 (T.functor.obj p) ▷ T.functor.obj q ≫ T.functor.obj p ◁ 𝟙 (T.functor.obj q)) ≫
        ((𝟙 (T.functor.obj p) ⊗ₘ 𝟙 (T.functor.obj q)) ≫ μ T.functor p q ≫ 𝟙 _) ≫
          T.functor.map (𝟙 (p ⊗ q)) ≫ T.functor.map (𝟙 (p ⊗ q)) by simp)

end Checks.TensorCatC
