/-
The identity monoidal homomorphism of the model of integers with multiplied values.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.ProductModel

/-!
# The identity homomorphism with trivial cells

`ProductModel.oneHom` is the monoidal homomorphism of `ProductModel.prodSym` on the identity
pseudofunctor all of whose constraint cells have value `1`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ProductModel

/-- An invertible 2-cell of the model whose value squares to `1`. -/
def signIso {a b : PModel} {f g : a ⟶ b} (h : deg f = deg g) (s : ℤ) (hs : s * s = 1) : f ≅ g :=
  ⟨cell h s, cell h.symm s, hom₂_ext hs, hom₂_ext hs⟩

/-- The value of an invertible 2-cell of the model is `1` or `-1`. -/
theorem val_hom_cases {a b : PModel} {f g : a ⟶ b} (e : f ≅ g) :
    val e.hom = 1 ∨ val e.hom = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (congrArg val e.hom_inv_id)

/-- An invertible 2-cell of the model is the sign cell `1` or the sign cell `-1`. -/
theorem eq_signIso {a b : PModel} {f g : a ⟶ b} (e : f ≅ g) :
    e = signIso (PCell₂.eq e.hom) 1 rfl ∨ e = signIso (PCell₂.eq e.hom) (-1) rfl :=
  (val_hom_cases e).imp (fun h => Iso.ext (hom₂_ext h)) (fun h => Iso.ext (hom₂_ext h))

/-- The tensor comparison of the identity, with cells of value `1`. -/
def oneComparison : Bicategory.Equivalence
    (((Pseudofunctor.id PModel).prod (Pseudofunctor.id PModel)).comp pS.tensor)
    (pS.tensor.comp (Pseudofunctor.id PModel)) :=
  pEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- The monoidal homomorphism on the identity all of whose cells have value `1`. -/
def oneHom : MonoidalHomomorphism prodSym.monoidal prodSym.monoidal where
  toPseudofunctor := Pseudofunctor.id PModel
  χ := oneComparison
  ι := Bicategory.Equivalence.id (⟨0⟩ : PModel)
  ω _ _ _ := iso₁ rfl
  ω_naturality _ _ _ := hom₂_ext rfl
  γ _ := iso₁ rfl
  γ_naturality _ := hom₂_ext rfl
  δ _ := iso₁ rfl
  δ_naturality _ := hom₂_ext rfl
  hta1 _ _ _ _ := hom₂_ext rfl
  hta2 _ _ := hom₂_ext rfl

end CategoryTheory.Bicategory.ProductModel
