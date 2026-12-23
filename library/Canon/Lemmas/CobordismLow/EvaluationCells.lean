import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricModification
import Canon.Lemmas.Bicategory.ProductModelSign

/-!
# A transformation and a modification of the model of integers with multiplied values

* `CobordismLow.degreeTrans`: the transformation of the identity homomorphism whose component at
  `a` is the 1-cell of degree `a`.
* `CobordismLow.signMod`: the modification of the identity transformation with value `(-1) ^ a`
  at `a`.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Bicategory.ProductModel
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CobordismLow

/-- The modification of the identity transformation with value `(-1) ^ a` at `a`. -/
def signMod : idTrans.Modification idTrans :=
  ⟨familyMod fun a => if Even a then 1 else -1,
    tensorComm_familyMod _ fun a b => by
      by_cases ha : Even a <;> by_cases hb : Even b <;> simp [Int.even_add, ha, hb],
    unitComm_familyMod _ (by simp)⟩

/-- The transformation of the identity with the 1-cell of degree `a` at `a`. -/
def degreeTrans : SymmetricMonoidalTransformation idHom idHom where
  app a := oneCell a a.n
  naturality {a b} f := iso₁ (by
    show PCell₁.k f + b.n = a.n + PCell₁.k f
    rw [(PCell₁.eq f)]; exact add_comm _ _)
  naturality_naturality η := hom₂_ext (by show val η * 1 = 1 * val η; simp)
  naturality_id a := hom₂_ext (by rfl)
  naturality_comp f g := hom₂_ext (by rfl)
  tensorMod A B := iso₁ (by show A.n + B.n + 0 = 0 + (A.n + B.n); simp)
  tensorMod_naturality {A B A' B'} g h := by
    apply hom₂_ext
    rfl
  unitMod := iso₁ (by rfl)
  mbta1 := fun A B C => hom₂_ext (by rfl)
  mbta2 := fun A => hom₂_ext (by rfl)
  mbta3 := fun A => hom₂_ext (by rfl)
  bta1 := fun A B => hom₂_ext (by rfl)

end CobordismLow
