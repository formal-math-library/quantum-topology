/-
The action of the Drinfeld centre on the Drinfeld cocentre.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.DrinfeldCocenter
import Canon.TensorCat.Functor
import Canon.TensorCat.ModuleCategory

/-!
# The action of the centre on the cocentre

An object with a half-braiding tensors an object with a twisted half-braiding to an object with a
twisted half-braiding, so the Drinfeld centre of a fusion category acts on its cocentre.

## Main definitions

* `HigherFusion.IsCocentreAction B A Φ`: the action of `B` on `A` is that of the Drinfeld centre
  of `Φ` on the cocentre.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat

noncomputable section

namespace HigherFusion

/-- The complex linear category `A`, on which the braided category `B` acts, is the Drinfeld
cocentre of `Φ` as a module category over the Drinfeld centre: `A` is a module category over `B`,
and for a choice of duals there are a braided linear equivalence of `B` with the centre and a linear
equivalence of `A` with the category of objects with a twisted half-braiding that carry the action
of `B` on `A` to the standard one: a central object acts by tensoring on the left, the twisted
half-braiding of the product being the composite of the two half-braidings, naturally in both
variables and compatibly with the associator and the unitor of the action.

Convention: the twisted half-braiding goes x ⊗ U ≅ Uᘁᘁ ⊗ x as in TensorCat.DrinfeldCocenter; this cocentre of Freed–Teleman is what DSPS call the trace; any unit allowed; linearity and the action are compared on underlying objects and morphisms of Φ, through the forgetful functors.

See more: freed-teleman-gapped-boundary-3d p.6
See more: dsps-dualizable-tensor-categories p.74 -/
def IsCocentreAction (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (A : Type 1) [Category.{0} A] [Preadditive A]
    [Linear ℂ A] [MonoidalLeftAction B A] (Φ : FinTensorCat.{0, 0, 1} ℂ) : Prop :=
  ∃ (_ : RightRigidCategory Φ.carrier) (e : A ≌ (DrinfeldCocenter.ofRigid Φ.carrier : Type 1))
    (G : B ⥤ DrinfeldCenter Φ.carrier) (_ : G.Braided)
    (ι : ∀ (b : B) (a : A), (DrinfeldCocenter.forget Φ.carrier).obj (e.functor.obj (b ⊙ₗ a)) ≅
      (DrinfeldCenter.forget Φ.carrier).obj (G.obj b) ⊗
        (DrinfeldCocenter.forget Φ.carrier).obj (e.functor.obj a)),
    (∃ _ : (e.functor ⋙ DrinfeldCocenter.forget Φ.carrier).Additive,
      (e.functor ⋙ DrinfeldCocenter.forget Φ.carrier).Linear ℂ) ∧
    IsTensorFunctor ℂ G ∧ G.IsEquivalence ∧ IsModuleCategory ℂ B A ∧
      (∀ {b b' : B} {a a' : A} (f : b ⟶ b') (g : a ⟶ a'),
        (DrinfeldCocenter.forget Φ.carrier).map (e.functor.map (f ⊙ₗₘ g)) ≫ (ι b' a').hom =
          (ι b a).hom ≫ ((DrinfeldCenter.forget Φ.carrier).map (G.map f) ⊗ₘ
            (DrinfeldCocenter.forget Φ.carrier).map (e.functor.map g))) ∧
      (∀ (b : B) (a : A) (U : Φ.carrier),
        (DrinfeldCocenter.halfBraiding (e.functor.obj (b ⊙ₗ a)) U).hom ≫
            ((Uᘁ : Φ.carrier)ᘁ : Φ.carrier) ◁ (ι b a).hom =
          (ι b a).hom ▷ U ≫ (α_ _ _ _).hom ≫
            (DrinfeldCenter.forget Φ.carrier).obj (G.obj b) ◁
              (DrinfeldCocenter.halfBraiding (e.functor.obj a) U).hom ≫
            (α_ _ _ _).inv ≫
            (DrinfeldCenter.halfBraiding (G.obj b) ((Uᘁ : Φ.carrier)ᘁ : Φ.carrier)).hom ▷
              (DrinfeldCocenter.forget Φ.carrier).obj (e.functor.obj a) ≫
            (α_ _ _ _).hom) ∧
      (∀ (b b' : B) (a : A),
        (DrinfeldCocenter.forget Φ.carrier).map (e.functor.map (αₗ b b' a).hom) ≫
            (ι b (b' ⊙ₗ a)).hom ≫
            (DrinfeldCenter.forget Φ.carrier).obj (G.obj b) ◁ (ι b' a).hom =
          (ι (b ⊗ b') a).hom ≫
            (DrinfeldCenter.forget Φ.carrier).map (Functor.Monoidal.μIso G b b').inv ▷
              (DrinfeldCocenter.forget Φ.carrier).obj (e.functor.obj a) ≫
            (α_ _ _ _).hom) ∧
      ∀ a : A, (DrinfeldCocenter.forget Φ.carrier).map (e.functor.map (λₗ a).hom) =
        (ι (𝟙_ B) a).hom ≫
          (DrinfeldCenter.forget Φ.carrier).map (Functor.Monoidal.εIso G).inv ▷
            (DrinfeldCocenter.forget Φ.carrier).obj (e.functor.obj a) ≫
          (λ_ _).hom

end HigherFusion

end
