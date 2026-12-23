import Canon.Lemmas.DeligneProduct.UnitFactorization
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The tensor product of two spaces of morphisms

In a monoidal `k`-linear category the tensor product of morphisms is a linear map

`(X ⟶ X') ⊗ (Y ⟶ Y') → (X ⊗ Y ⟶ X' ⊗ Y')`      (`CategoryTheory.tensorHomLinear`).

When `X'` has a right dual `X'd` and `Y` has a right dual `Yd`, bending the strand `X'` to the
left and the strand `Y` to the right identifies `X ⊗ Y ⟶ X' ⊗ Y'` with
`X'd ⊗ X ⟶ Y' ⊗ Yd`, the morphisms `X ⟶ X'` with `X'd ⊗ X ⟶ 𝟙` and the morphisms `Y ⟶ Y'`
with `𝟙 ⟶ Y' ⊗ Yd`; under these identifications the tensor product `f ⊗ g` becomes the
composite through the unit object (`tensorHomRotate_tensorHom`).  Hence the tensor product map
is bijective as soon as every morphism `X'd ⊗ X ⟶ Y' ⊗ Yd` factors uniquely through copies of
the unit (`tensorHomLinear_bijective_of_compThrough_bijective`), which happens when the two
objects are finite direct sums of split simple objects with only the unit in common
(`tensorHomLinear_bijective_of_decomposition`).

This is the argument of Müger (*From subfactors to categories and topology II*,
Proposition 7.7) and of Drinfeld–Gelaki–Nikshych–Ostrik (*On braided fusion categories I*,
Lemma 2.12) for two subcategories that meet in the multiples of the unit object.
-/

namespace CategoryTheory

open MonoidalCategory TensorProduct

universe v u w

section rotate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (X X' Y Y' X'd Yd : C) [ExactPairing X' X'd] [ExactPairing Y Yd]

/-- Bending the strand `X'` down to the left and the strand `Y` up to the right: morphisms
`X ⊗ Y ⟶ X' ⊗ Y'` correspond to morphisms `X'd ⊗ X ⟶ Y' ⊗ Yd`, for a right dual `X'd` of `X'`
and a right dual `Yd` of `Y`. -/
def tensorHomRotate : (X ⊗ Y ⟶ X' ⊗ Y') ≃ (X'd ⊗ X ⟶ Y' ⊗ Yd) :=
  (tensorLeftHomEquiv (X ⊗ Y) X' X'd Y').symm.trans
    (((α_ X'd X Y).symm.homCongr (Iso.refl Y')).trans (tensorRightHomEquiv (X'd ⊗ X) Y Yd Y'))

/-- The explicit form of `tensorHomRotate`. -/
theorem tensorHomRotate_apply (h : X ⊗ Y ⟶ X' ⊗ Y') :
    tensorHomRotate X X' Y Y' X'd Yd h =
      (ρ_ (X'd ⊗ X)).inv ≫ (X'd ⊗ X) ◁ η_ Y Yd ≫ (α_ (X'd ⊗ X) Y Yd).inv ≫
        ((α_ X'd X Y).hom ≫ X'd ◁ h ≫ (α_ X'd X' Y').inv ≫ ε_ X' X'd ▷ Y' ≫ (λ_ Y').hom) ▷ Yd := by
  simp only [tensorHomRotate, Equiv.trans_apply, tensorLeftHomEquiv, tensorRightHomEquiv,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id]

/-- Under `tensorHomRotate`, a tensor product `f ⊗ g` becomes the composite of
`X'd ⊗ X ⟶ 𝟙` (the bent `f`) and `𝟙 ⟶ Y' ⊗ Yd` (the bent `g`). -/
theorem tensorHomRotate_tensorHom (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHomRotate X X' Y Y' X'd Yd (f ⊗ₘ g) =
      (X'd ◁ f ≫ ε_ X' X'd) ≫ (η_ Y Yd ≫ g ▷ Yd) := by
  rw [tensorHomRotate_apply, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ ((X'd ⊗ X) ◁ η_ Y Yd ≫ (X'd ◁ f) ▷ (Y ⊗ Yd)) ⊗≫
          ((X'd ⊗ X') ◁ (g ▷ Yd) ≫ ε_ X' X'd ▷ (Y' ⊗ Yd)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((X'd ◁ f) ▷ 𝟙_ C ≫ (X'd ⊗ X') ◁ η_ Y Yd) ⊗≫
          (ε_ X' X'd ▷ (Y ⊗ Yd) ≫ 𝟙_ C ◁ (g ▷ Yd)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]
    _ = 𝟙 _ ⊗≫ X'd ◁ f ⊗≫ ((X'd ⊗ X') ◁ η_ Y Yd ≫ ε_ X' X'd ▷ (Y ⊗ Yd)) ⊗≫ g ▷ Yd ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X'd ◁ f ⊗≫ (ε_ X' X'd ▷ 𝟙_ C ≫ 𝟙_ C ◁ η_ Y Yd) ⊗≫ g ▷ Yd ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Bending the target strand down to the left: morphisms `X ⟶ X'` correspond to morphisms
`X'd ⊗ X ⟶ 𝟙`, for a right dual `X'd` of `X'`. -/
def homEquivToUnit : (X ⟶ X') ≃ (X'd ⊗ X ⟶ 𝟙_ C) :=
  ((Iso.refl X).homCongr (ρ_ X').symm).trans (tensorLeftHomEquiv X X' X'd (𝟙_ C)).symm

/-- The explicit form of `homEquivToUnit`. -/
theorem homEquivToUnit_apply (f : X ⟶ X') :
    homEquivToUnit X X' X'd f = X'd ◁ f ≫ ε_ X' X'd := by
  simp only [homEquivToUnit, Equiv.trans_apply, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk,
    Iso.homCongr_apply, Iso.refl_inv, Iso.symm_hom, Category.id_comp]
  monoidal

/-- Bending the source strand up to the right: morphisms `Y ⟶ Y'` correspond to morphisms
`𝟙 ⟶ Y' ⊗ Yd`, for a right dual `Yd` of `Y`. -/
def homEquivFromUnit : (Y ⟶ Y') ≃ (𝟙_ C ⟶ Y' ⊗ Yd) :=
  ((λ_ Y).symm.homCongr (Iso.refl Y')).trans (tensorRightHomEquiv (𝟙_ C) Y Yd Y')

/-- The explicit form of `homEquivFromUnit`. -/
theorem homEquivFromUnit_apply (g : Y ⟶ Y') :
    homEquivFromUnit Y Y' Yd g = η_ Y Yd ≫ g ▷ Yd := by
  simp only [homEquivFromUnit, Equiv.trans_apply, tensorRightHomEquiv, Equiv.coe_fn_mk,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  monoidal

end rotate

section linear

variable (k : Type*) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The tensor product of morphisms, as a linear map on the tensor product of the two spaces of
morphisms. -/
def tensorHomLinear (X X' Y Y' : C) : (X ⟶ X') ⊗[k] (Y ⟶ Y') →ₗ[k] (X ⊗ Y ⟶ X' ⊗ Y') :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun (f : X ⟶ X') (g : Y ⟶ Y') => f ⊗ₘ g)
      (fun f f' g => by simp [tensorHom_def])
      (fun c f g => by simp [tensorHom_def])
      (fun f g g' => by simp [tensorHom_def])
      (fun c f g => by simp [tensorHom_def]))

variable {k}

/-- The tensor product map sends a pure tensor to the tensor product of the morphisms. -/
@[simp]
theorem tensorHomLinear_tmul {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHomLinear k X X' Y Y' (f ⊗ₜ[k] g) = f ⊗ₘ g :=
  rfl

variable (X X' Y Y' X'd Yd : C) [ExactPairing X' X'd] [ExactPairing Y Yd]

/-- **Tensor products of morphisms through the unit object.**  Let `X'` have a right dual
`X'd` and `Y` a right dual `Yd`.  If composition through the unit object is a bijection from
`(X'd ⊗ X ⟶ 𝟙) ⊗ (𝟙 ⟶ Y' ⊗ Yd)` onto the morphisms `X'd ⊗ X ⟶ Y' ⊗ Yd`, then the tensor
product of morphisms is a bijection from `(X ⟶ X') ⊗ (Y ⟶ Y')` onto the morphisms
`X ⊗ Y ⟶ X' ⊗ Y'`. -/
theorem tensorHomLinear_bijective_of_compThrough_bijective
    (h : Function.Bijective (Semisimple.compThrough k (X'd ⊗ X) (𝟙_ C) (Y' ⊗ Yd))) :
    Function.Bijective (tensorHomLinear k X X' Y Y') := by
  let a : (X ⟶ X') →ₗ[k] (X'd ⊗ X ⟶ 𝟙_ C) :=
    { toFun := fun f => X'd ◁ f ≫ ε_ X' X'd
      map_add' := fun f f' => by simp
      map_smul' := fun c f => by simp }
  let b : (Y ⟶ Y') →ₗ[k] (𝟙_ C ⟶ Y' ⊗ Yd) :=
    { toFun := fun g => η_ Y Yd ≫ g ▷ Yd
      map_add' := fun g g' => by simp
      map_smul' := fun c g => by simp }
  let r : (X ⊗ Y ⟶ X' ⊗ Y') →ₗ[k] (X'd ⊗ X ⟶ Y' ⊗ Yd) :=
    { toFun := tensorHomRotate X X' Y Y' X'd Yd
      map_add' := fun f f' => by simp [tensorHomRotate_apply]
      map_smul' := fun c f => by simp [tensorHomRotate_apply] }
  have ha : Function.Bijective a := by
    have : ⇑a = homEquivToUnit X X' X'd := funext fun f => (homEquivToUnit_apply X X' X'd f).symm
    rw [this]
    exact (homEquivToUnit X X' X'd).bijective
  have hb : Function.Bijective b := by
    have : ⇑b = homEquivFromUnit Y Y' Yd := funext fun g => (homEquivFromUnit_apply Y Y' Yd g).symm
    rw [this]
    exact (homEquivFromUnit Y Y' Yd).bijective
  have hr : Function.Bijective r := (tensorHomRotate X X' Y Y' X'd Yd).bijective
  have hab : Function.Bijective (TensorProduct.map a b) :=
    (TensorProduct.congr (LinearEquiv.ofBijective a ha) (LinearEquiv.ofBijective b hb)).bijective
  have hcomm : r ∘ₗ tensorHomLinear k X X' Y Y' =
      Semisimple.compThrough k (X'd ⊗ X) (𝟙_ C) (Y' ⊗ Yd) ∘ₗ TensorProduct.map a b :=
    TensorProduct.ext' fun f g => tensorHomRotate_tensorHom X X' Y Y' X'd Yd f g
  have hcomp : Function.Bijective (r ∘ tensorHomLinear k X X' Y Y') := by
    have : (r ∘ tensorHomLinear k X X' Y Y' : _ → _) =
        Semisimple.compThrough k (X'd ⊗ X) (𝟙_ C) (Y' ⊗ Yd) ∘ TensorProduct.map a b :=
      funext fun t => LinearMap.congr_fun hcomm t
    rw [this]
    exact h.comp hab
  exact (Function.Bijective.of_comp_iff' hr _).mp hcomp

end linear

section decomposition

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type w} {S : I → C}

/-- **Tensor products of morphisms between two subcategories meeting in the unit.**  Let `S` be
a Hom-orthogonal family of nonzero objects with scalar endomorphisms, one of which, `S i₀`, is
isomorphic to the unit object.  Let `X'` have a right dual `X'd` and `Y` a right dual `Yd`, and
suppose that `X'd ⊗ X` and `Y' ⊗ Yd` are finite direct sums of members of the family with only
`S i₀` in common.  Then the tensor product of morphisms is a bijection from
`(X ⟶ X') ⊗ (Y ⟶ Y')` onto the morphisms `X ⊗ Y ⟶ X' ⊗ Y'`. -/
theorem tensorHomLinear_bijective_of_decomposition (X X' Y Y' X'd Yd : C)
    [ExactPairing X' X'd] [ExactPairing Y Yd]
    (o : HomOrthogonal S) (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (h0 : ∀ i, 𝟙 (S i) ≠ 0) {i₀ : I} (e : S i₀ ≅ 𝟙_ C)
    (DA : Semisimple.Decomposition S (X'd ⊗ X)) (DB : Semisimple.Decomposition S (Y' ⊗ Yd))
    (h : ∀ j j', DA.idx j = DB.idx j' → DA.idx j = i₀) :
    Function.Bijective (tensorHomLinear k X X' Y Y') :=
  tensorHomLinear_bijective_of_compThrough_bijective X X' Y Y' X'd Yd
    (Semisimple.compThrough_bijective DA DB o hs h0 e h)

end decomposition

end CategoryTheory
