/-
Forgetting the orientations is a symmetric monoidal functor.
-/
import Canon.Lemmas.Bordism.Unoriented.Forget

/-!
# Forgetting orientations is symmetric monoidal

The functor `BordismB.forgetFunctor m` from the oriented to the unoriented bordism category
carries disjoint unions to disjoint unions, the empty manifold to the empty manifold, and the
associativity, unit and symmetry isomorphisms of the oriented bordism category to those of the
unoriented one.  So it is a symmetric monoidal functor, with identities as structure maps.

## Main results

* `BordismB.forgetFunctor_map_whiskerLeft`, `BordismB.forgetFunctor_map_whiskerRight`: the
  forgetful functor commutes with whiskering.
* `BordismB.forgetFunctorMonoidal`, `BordismB.forgetFunctorBraided`: the forgetful functor is
  monoidal and braided.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- The forgetful functor commutes with whiskering on the right. -/
theorem forgetFunctor_map_whiskerRight (f : M ⟶ N) (X : ClosedOrientedManifold m) :
    (forgetFunctor m).map (f ▷ X) = (forgetFunctor m).map f ▷ (forgetFunctor m).obj X :=
  Hom.forget_tensor f (Hom.id X)

/-- The forgetful functor commutes with whiskering on the left. -/
theorem forgetFunctor_map_whiskerLeft (X : ClosedOrientedManifold m) (f : M ⟶ N) :
    (forgetFunctor m).map (X ◁ f) = (forgetFunctor m).obj X ◁ (forgetFunctor m).map f :=
  Hom.forget_tensor (Hom.id X) f

/-- The structure maps which make the forgetful functor monoidal: identities, since the functor
commutes with disjoint unions and the empty manifold on the nose. -/
def forgetFunctorCoreMonoidal (m : ℕ) : (forgetFunctor m).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := Iso.refl ((forgetFunctor m).obj (X ⊗ Y))
  μIso_hom_natural_left {X Y} f X' := by
    rw [forgetFunctor_map_whiskerRight]
    exact (Category.comp_id ((forgetFunctor m).map f ▷ (forgetFunctor m).obj X')).trans
      (Category.id_comp ((forgetFunctor m).map f ▷ (forgetFunctor m).obj X')).symm
  μIso_hom_natural_right {X Y} X' f := by
    rw [forgetFunctor_map_whiskerLeft]
    exact (Category.comp_id ((forgetFunctor m).obj X' ◁ (forgetFunctor m).map f)).trans
      (Category.id_comp ((forgetFunctor m).obj X' ◁ (forgetFunctor m).map f)).symm
  associativity X Y Z := by
    change (𝟙 (X.forget ⊗ Y.forget) ▷ Z.forget) ≫ 𝟙 ((X.forget ⊗ Y.forget) ⊗ Z.forget) ≫
      (α_ X.forget Y.forget Z.forget).hom =
      (α_ X.forget Y.forget Z.forget).hom ≫ (X.forget ◁ 𝟙 (Y.forget ⊗ Z.forget)) ≫
        𝟙 (X.forget ⊗ Y.forget ⊗ Z.forget)
    simp
  left_unitality X := by
    change (λ_ X.forget).hom =
      (𝟙 (𝟙_ (Unoriented.BordismB.ClosedManifold m)) ▷ X.forget) ≫
        𝟙 (𝟙_ (Unoriented.BordismB.ClosedManifold m) ⊗ X.forget) ≫ (λ_ X.forget).hom
    simp
  right_unitality X := by
    change (ρ_ X.forget).hom =
      (X.forget ◁ 𝟙 (𝟙_ (Unoriented.BordismB.ClosedManifold m))) ≫
        𝟙 (X.forget ⊗ 𝟙_ (Unoriented.BordismB.ClosedManifold m)) ≫ (ρ_ X.forget).hom
    simp

/-- Forgetting the orientations is a monoidal functor from the oriented to the unoriented
bordism category, both with the disjoint union. -/
instance forgetFunctorMonoidal (m : ℕ) : (forgetFunctor m).Monoidal :=
  (forgetFunctorCoreMonoidal m).toMonoidal

/-- Forgetting the orientations is a braided, hence symmetric, monoidal functor: it carries the
exchange of the two summands of a disjoint union to the exchange of the two summands. -/
instance forgetFunctorBraided (m : ℕ) : (forgetFunctor m).Braided where
  braided X Y := by
    change 𝟙 (X.forget ⊗ Y.forget) ≫ (β_ X.forget Y.forget).hom =
      (β_ X.forget Y.forget).hom ≫ 𝟙 (Y.forget ⊗ X.forget)
    simp

end BordismB
