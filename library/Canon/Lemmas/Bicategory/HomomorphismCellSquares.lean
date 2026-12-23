/-
The cells of a monoidal homomorphism commute with the naturality squares.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.Bicategory.UMateNaturality

/-!
# Squares of the cells of a monoidal homomorphism

The modification law at one square (`SquareComm`) for the cells that the axioms of a monoidal
homomorphism are pasted from: identity squares, the naturality squares of the comparison `χ`,
and the comparisons of images; the constraints of the tensor product are in
`Canon.Lemmas.Bicategory.TensorSquares`.

## Main results

* `CategoryTheory.Bicategory.TensorComparison.χNat_squareComm`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The identity squares of the legs satisfy the modification law for a square read as a 2-cell
between its two paths. -/
theorem idNat_squareComm {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    (n : u ≫ x' ≅ x ≫ v) :
    SquareComm (pasteNat n (idNat v)) (pasteNat (idNat u) n) (idNat x).hom (idNat x').hom :=
  (SquareComm.rightUnitor_hom n).comp (SquareComm.leftUnitor_inv n)

/-- The inverse identity squares satisfy the modification law. -/
theorem idNat_inv_squareComm {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) :
    SquareComm (pasteNat (idNat u) n) (pasteNat n (idNat v)) (idNat x).inv (idNat x').inv :=
  SquareComm.inv _ _ (idNat_squareComm n)

/-- The identity pseudofunctor does not change squares. -/
theorem id_mapSquare {a b c d : C} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    (σ : p ≫ x' ≅ x ≫ q) : (Pseudofunctor.id C).mapSquare σ = σ :=
  Iso.ext ((Category.id_comp _).trans (Category.comp_id _))

end Plain

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

/-- A product of pseudofunctors acts on squares componentwise. -/
theorem prod_mapSquare {N N' : Type*} [Bicategory N] [Bicategory N'] (F : M ⥤ᵖ M') (G : N ⥤ᵖ N')
    {a b c d : M} {a' b' c' d' : N} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    {p₂ : a' ⟶ b'} {y' : b' ⟶ d'} {y : a' ⟶ c'} {q₂ : c' ⟶ d'} (σ : p ≫ x' ≅ x ≫ q)
    (τ : p₂ ≫ y' ≅ y ≫ q₂) :
    (F.prod G).mapSquare (a := (a, a')) (b := (b, b')) (c := (c, c')) (d := (d, d'))
      (p := p ×ₘ p₂) (x' := x' ×ₘ y') (x := x ×ₘ y) (q := q ×ₘ q₂) (Iso.prod σ τ) =
        Iso.prod (F.mapSquare σ) (G.mapSquare τ) :=
  Iso.ext (Prod.ext rfl rfl)

namespace TensorComparison

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {F : M ⥤ᵖ M'}
  (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)

/-- The naturality squares of `χ` satisfy the modification law for two squares. -/
theorem χNat_squareComm {A B A₂ B₂ A' B' A₂' B₂' : M} {f : A ⟶ A'} {g : B ⟶ B'} {f₂ : A₂ ⟶ A₂'}
    {g₂ : B₂ ⟶ B₂'} {x : A ⟶ A₂} {y : B ⟶ B₂} {x' : A' ⟶ A₂'} {y' : B' ⟶ B₂'}
    (σ : f ≫ x' ≅ x ≫ f₂) (τ : g ≫ y' ≅ y ≫ g₂) :
    SquareComm (pasteNat (S'.tensorNat (F.mapSquare σ) (F.mapSquare τ)) (χNat χ f₂ g₂))
      (pasteNat (χNat χ f g) (F.mapSquare (S.tensorNat σ τ))) (χNat χ x y).hom
      (χNat χ x' y').hom := by
  have h := SquareComm.transpose _ _ _ _ _ _
    (χ.naturality_cube (a := (A, B)) (b := (A', B')) (c := (A₂, B₂)) (d := (A₂', B₂'))
      (p := f ×ₘ g) (x' := x' ×ₘ y') (x := x ×ₘ y) (q := f₂ ×ₘ g₂) (Iso.prod σ τ))
  rw [Pseudofunctor.mapSquare_comp, Pseudofunctor.mapSquare_comp, prod_mapSquare] at h
  exact h

/-- The inverse naturality squares of `χ` satisfy the modification law for two squares. -/
theorem χNat_inv_squareComm {A B A₂ B₂ A' B' A₂' B₂' : M} {f : A ⟶ A'} {g : B ⟶ B'}
    {f₂ : A₂ ⟶ A₂'} {g₂ : B₂ ⟶ B₂'} {x : A ⟶ A₂} {y : B ⟶ B₂} {x' : A' ⟶ A₂'}
    {y' : B' ⟶ B₂'} (σ : f ≫ x' ≅ x ≫ f₂) (τ : g ≫ y' ≅ y ≫ g₂) :
    SquareComm (pasteNat (χNat χ f g) (F.mapSquare (S.tensorNat σ τ)))
      (pasteNat (S'.tensorNat (F.mapSquare σ) (F.mapSquare τ)) (χNat χ f₂ g₂)) (χNat χ x y).inv
      (χNat χ x' y').inv :=
  SquareComm.inv _ _ (χNat_squareComm χ σ τ)

end TensorComparison

end CategoryTheory.Bicategory
