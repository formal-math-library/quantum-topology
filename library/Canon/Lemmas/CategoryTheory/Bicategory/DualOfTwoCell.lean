/-
The dual of a 2-cell under the duality 2-functor, written out.
-/
import Canon.CategoryTheory.Bicategory.Free.Quiver

/-!
# The dual of a 2-cell

For chosen right duals `f†`, the duality 2-functor carries a 2-cell `φ : f ⟶ g` to the composite
`(ev_g ⊗ 1) ∘ (1 ⊗ φ ⊗ 1) ∘ (1 ⊗ coev_f)`, a 2-cell `g† ⟶ f†`.

## Main results

* `CategoryTheory.Bicategory.RightDuals.map₂_dualizationOf_unop`: the composite.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.RightDuals

variable {B : Type u} [Bicategory.{w, v} B] {dual : ∀ {a b : B}, (a ⟶ b) → (b ⟶ a)}
  (adj : ∀ {a b : B} (f : a ⟶ b), dual f ⊣ f)

/-- **The dual of a 2-cell**: the coevaluation of `f`, then `φ`, then the evaluation of `g`. -/
theorem map₂_dualizationOf_unop {a b : B} {f g : a ⟶ b} (φ : f ⟶ g) :
    ((dualizationOf adj).map₂ φ).unop = (λ_ (dual g)).inv ≫ (adj f).unit ▷ dual g ≫
      (α_ _ _ _).hom ≫ dual f ◁ φ ▷ dual g ≫ dual f ◁ (adj g).counit ≫ (ρ_ (dual f)).hom :=
  conjugateEquiv_symm_apply' (adj f) (adj g) φ

end CategoryTheory.Bicategory.RightDuals
