/-
A bimodule category as a left module category over a product.
-/
import Canon.Lemmas.PrTensor.BimoduleProdAction
import Canon.Lemmas.PrTensor.PrComparison
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Bimodule categories as left module categories

A bimodule category `M` with a left action of `C` and a right action of `D` is a left module
category over `C × Dᴹᵒᵖ`, where the pair of `c` and `d` takes `m` to `(c ⊙ₗ m) ⊙ᵣ d`. The laws of
this action on components are in `Canon.Lemmas.PrTensor.BimoduleProdAction`.

* `ComplementaryLemmas.BimoduleTwoSided.exists_leftAction`: there is such an action.
* `ComplementaryLemmas.BimoduleTwoSided.exists_associator`: the associator of an action, carried along a
  natural isomorphism from the action functor to another functor.
-/

namespace ComplementaryLemmas.BimoduleTwoSided

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat PrTensorLemmas

open scoped MonoidalLeftAction MonoidalRightAction

universe v u v₂ u₂

section Bimodule

variable (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

attribute [local instance] bimoduleActionOfBimoduleCategory

/-- On a bimodule category the product of the left acting category with the right acting one, with
reversed tensor product, acts from the left by `(c, d) ⊙ₗ m = (c ⊙ₗ m) ⊙ᵣ d`. -/
theorem exists_leftAction [BimoduleCategory C D M] :
    ∃ (_ : MonoidalLeftAction (C × Dᴹᵒᵖ) M)
      (e : ∀ (x : C × Dᴹᵒᵖ) (m : M), x ⊙ₗ m ≅ (x.1 ⊙ₗ m) ⊙ᵣ x.2.unmop),
      ∀ {x y : C × Dᴹᵒᵖ} (f : x ⟶ y) {m n : M} (g : m ⟶ n),
        (f ⊙ₗₘ g) ≫ (e y n).hom = (e x m).hom ≫ ((f.1 ⊙ₗₘ g) ⊙ᵣₘ f.2.unmop) := by
  let a : MonoidalLeftAction (C × Dᴹᵒᵖ) M :=
    { actionObj := fun x m => (x.1 ⊙ₗ m) ⊙ᵣ x.2.unmop
      actionHomLeft := fun f m => (f.1 ⊵ₗ m) ⊙ᵣₘ f.2.unmop
      actionHomRight := fun x _ _ g => (x.1 ⊴ₗ g) ⊵ᵣ x.2.unmop
      actionHom := fun f g => (f.1 ⊙ₗₘ g) ⊙ᵣₘ f.2.unmop
      actionAssocIso := fun x y m => prodMopAssoc x.1 y.1 x.2.unmop y.2.unmop m
      actionUnitIso := fun m => ρᵣ (𝟙_ C ⊙ₗ m) ≪≫ λₗ m
      actionHom_def := fun f g => prodMop_actionHom_def f.1 f.2.unmop g
      actionHomRight_id := fun x m => by simp
      id_actionHomLeft := fun x m => by simp
      actionHom_comp := fun f₁ f₂ g₁ g₂ => by simp
      actionAssocIso_hom_naturality := fun f g h =>
        prodMopAssoc_naturality f.1 g.1 f.2.unmop g.2.unmop h
      actionUnitIso_hom_naturality := fun f => prodMop_unit_naturality f
      whiskerLeft_actionHomLeft := fun x _ _ f m =>
        prodMop_whiskerLeft x.1 x.2.unmop f.1 f.2.unmop m
      whiskerRight_actionHomLeft := fun y f m =>
        prodMop_whiskerRight y.1 y.2.unmop f.1 f.2.unmop m
      associator_actionHom := fun x y z m =>
        prodMop_pentagon x.1 y.1 z.1 x.2.unmop y.2.unmop z.2.unmop m
      leftUnitor_actionHom := fun x m => prodMop_leftUnitor x.1 x.2.unmop m
      rightUnitor_actionHom := fun x m => prodMop_rightUnitor x.1 x.2.unmop m }
  refine ⟨a, fun _ _ => Iso.refl _, ?_⟩
  intro x y f m n g
  exact (Category.comp_id ((f.1 ⊙ₗₘ g) ⊙ᵣₘ f.2.unmop)).trans (Category.id_comp _).symm

end Bimodule

section Transport

attribute [local instance] endofunctorMonoidalCategory

/-- The associator of an action of `X` on `N`, carried along a natural isomorphism from the action
functor to a functor `T`: it is natural and satisfies the pentagon. -/
theorem exists_associator {X : Type u} [Category.{v} X] [MonoidalCategory X] {N : Type u₂}
    [Category.{v₂} N] [MonoidalLeftAction X N] (T : X ⥤ N ⥤ N)
    (i : MonoidalLeftAction.curriedAction X N ≅ T) :
    ∃ A : ∀ (x y : X) (m : N), (T.obj (x ⊗ y)).obj m ≅ (T.obj x).obj ((T.obj y).obj m),
      (∀ {x x' y y' : X} (f : x ⟶ x') (g : y ⟶ y') {m m' : N} (h : m ⟶ m'),
        ((T.map (f ⊗ₘ g)).app m ≫ (T.obj (x' ⊗ y')).map h) ≫ (A x' y' m').hom =
          (A x y m).hom ≫ (T.map f).app _ ≫
            (T.obj x').map ((T.map g).app m ≫ (T.obj y').map h)) ∧
      ∀ (x y z : X) (m : N), (T.map (α_ x y z).hom).app m ≫ (A x (y ⊗ z) m).hom ≫
          (T.obj x).map (A y z m).hom = (A (x ⊗ y) z m).hom ≫ (A x y ((T.obj z).obj m)).hom := by
  let F : X ⥤ (N ⥤ N)ᴹᵒᵖ := T ⋙ mopFunctor (N ⥤ N)
  let : F.Monoidal := Functor.Monoidal.transport (F := MonoidalLeftAction.curriedActionMop X N)
    (Functor.isoWhiskerRight i (mopFunctor (N ⥤ N)))
  let b : MonoidalLeftAction X N := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop F
  refine ⟨fun x y m => b.actionAssocIso x y m, ?_, fun x y z m => b.associator_actionHom x y z m⟩
  intro x x' y y' f g m m' h
  exact b.actionAssocIso_hom_naturality f g h

end Transport

end ComplementaryLemmas.BimoduleTwoSided
