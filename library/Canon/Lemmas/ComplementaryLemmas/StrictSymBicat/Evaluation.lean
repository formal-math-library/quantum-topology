/-
The value of a formal composite as a strict homomorphism from the free symmetric monoidal
bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.FreeAxioms
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat.Monad.StrictMap

/-!
# The universal property of the free symmetric monoidal bicategory

* `ComplementaryLemmas.CellTypes.Map.toStrict`: values of the generating cells in a symmetric monoidal
  bicategory extend to a strict homomorphism from the free one.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

namespace CellTypes.Map

variable {X : CellTypes} {N : SymmetricMonoidalBicat.{0, 0, 0}} (φ : X.Map (.ofBicat N))

/-- The value of a class of formal composites of 2-cells. -/
noncomputable def val {a b : X.free.carrier} {f g : a ⟶ b} (η : f ⟶ g) : φ.val₁ f ⟶ φ.val₁ g :=
  Quot.lift (fun p => φ.val₂ p) (fun _ _ h => h N φ) η

/-- The strict homomorphism from the free symmetric monoidal bicategory that has given values at
the generating cells. -/
noncomputable def toStrict : StrictPseudofunctor X.free.carrier N.carrier := .mk'
  { obj := φ.val₀
    map f := φ.val₁ f
    map₂ η := φ.val η
    map₂_id _ := rfl
    map₂_comp := by rintro _ _ _ _ _ ⟨p⟩ ⟨q⟩; rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by
      rintro _ _ _ f _ _ ⟨p⟩
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_whisker_right := by
      rintro _ _ _ _ _ ⟨p⟩ h
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_left_unitor _ := (Category.id_comp _).symm
    map₂_right_unitor _ := (Category.id_comp _).symm
    map₂_associator _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm }

theorem keepsOperations_toStrict : KeepsOperations (M := X.free) φ.toStrict where
  tensorObj _ _ := rfl
  tensorHom _ _ := rfl
  tensorMap₂ := by rintro _ _ _ _ _ _ _ _ ⟨p⟩ ⟨q⟩; rfl
  tensorId _ _ := rfl
  tensorComp _ _ _ _ := rfl
  associator := by constructor <;> intros <;> rfl
  pentagonator _ _ _ _ := rfl
  unit := rfl
  leftUnitor := by constructor <;> intros <;> rfl
  rightUnitor := by constructor <;> intros <;> rfl
  lambda _ _ := rfl
  mu _ _ := rfl
  rho _ _ := rfl
  braiding := by constructor <;> intros <;> rfl
  hexR _ _ _ := rfl
  hexS _ _ _ := rfl
  syllepsis _ _ := rfl

end CellTypes.Map

end ComplementaryLemmas
