import Canon.Lemmas.Bimod.Sandwich
import Canon.Lemmas.Bimod.Splitting
import Canon.Lemmas.Bimod.TensorPi
import Canon.TensorCat.Component
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The corner of an algebra at an idempotent element

Let `A` be an algebra of a monoidal category and `e : 𝟙 ⟶ A` an idempotent element
(`e e = e`). When the idempotent endomorphisms `x ↦ e x e`, `x ↦ e x` and `x ↦ x e` of `A`
split, their images are the corner algebra `e A e`, an `e A e`-`A`-bimodule `e A` and an
`A`-`e A e`-bimodule `A e`, and `e A ⊗_A A e ≅ e A e`. If moreover `c = ∑ x ⊗ y` is a central
element of `A ⊗ A` with `∑ e x e y = e`, then `A e ⊗_{e A e} e A` is a retract of `A`, so that
sandwiching by the two bimodules is a functor from `A`-bimodules to `e A e`-bimodules to which
`Canon.Lemmas.Bimod.Sandwich` applies, and `e A e` has a central normalised copairing.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Left multiplication `x ↦ e x` by an element `e : 𝟙 ⟶ A` of an algebra. -/
def mulLeftElt (A : Mon C) (e : 𝟙_ C ⟶ A.X) : A.X ⟶ A.X := (λ_ A.X).inv ≫ e ▷ A.X ≫ μ[A.X]

/-- Right multiplication `x ↦ x e` by an element `e : 𝟙 ⟶ A` of an algebra. -/
def mulRightElt (A : Mon C) (e : 𝟙_ C ⟶ A.X) : A.X ⟶ A.X := (ρ_ A.X).inv ≫ A.X ◁ e ≫ μ[A.X]

section Elt

variable (A : Mon C)

/-- Left multiplication by an element commutes with the product on the right:
`(e x) y = e (x y)`. -/
@[reassoc]
theorem mulLeftElt_whiskerRight_mul (e : 𝟙_ C ⟶ A.X) :
    mulLeftElt A e ▷ A.X ≫ μ[A.X] = μ[A.X] ≫ mulLeftElt A e := by
  simp only [mulLeftElt, comp_whiskerRight, Category.assoc]
  rw [MonObj.mul_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

/-- Right multiplication by an element commutes with the product on the left:
`x (y e) = (x y) e`. -/
@[reassoc]
theorem whiskerLeft_mulRightElt_mul (e : 𝟙_ C ⟶ A.X) :
    A.X ◁ mulRightElt A e ≫ μ[A.X] = μ[A.X] ≫ mulRightElt A e := by
  have h := MonObj.mul_assoc (X := A.X)
  calc A.X ◁ mulRightElt A e ≫ μ[A.X]
      = A.X ◁ (ρ_ A.X).inv ≫ A.X ◁ A.X ◁ e ≫ (α_ A.X A.X A.X).inv ≫
          (μ[A.X] ▷ A.X ≫ μ[A.X]) := by
        rw [h, Iso.inv_hom_id_assoc]
        simp only [mulRightElt, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (ρ_ (A.X ⊗ A.X)).inv ≫ ((A.X ⊗ A.X) ◁ e ≫ μ[A.X] ▷ A.X) ≫ μ[A.X] := by monoidal
    _ = (ρ_ (A.X ⊗ A.X)).inv ≫ (μ[A.X] ▷ 𝟙_ C ≫ A.X ◁ e) ≫ μ[A.X] := by
        rw [whisker_exchange]
    _ = μ[A.X] ≫ mulRightElt A e := by
        simp only [mulRightElt]
        monoidal

/-- `(x e) y = x (e y)`. -/
@[reassoc]
theorem mulRightElt_whiskerRight_mul (e : 𝟙_ C ⟶ A.X) :
    mulRightElt A e ▷ A.X ≫ μ[A.X] = A.X ◁ mulLeftElt A e ≫ μ[A.X] := by
  simp only [mulRightElt, mulLeftElt, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [MonObj.mul_assoc]
  monoidal

/-- Left and right multiplications by elements commute. -/
theorem mulLeftElt_comp_mulRightElt (e f : 𝟙_ C ⟶ A.X) :
    mulLeftElt A e ≫ mulRightElt A f = mulRightElt A f ≫ mulLeftElt A e := by
  calc mulLeftElt A e ≫ mulRightElt A f
      = (ρ_ A.X).inv ≫ A.X ◁ f ≫ (mulLeftElt A e ▷ A.X ≫ μ[A.X]) := by
        simp only [mulRightElt]
        rw [rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]
    _ = mulRightElt A f ≫ mulLeftElt A e := by
        rw [mulLeftElt_whiskerRight_mul]
        simp only [mulRightElt, Category.assoc]

/-- An element followed by left multiplication by `e`: the product `e x`. -/
theorem comp_mulLeftElt (e x : 𝟙_ C ⟶ A.X) :
    x ≫ mulLeftElt A e = (λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ x) ≫ μ[A.X] := by
  simp only [mulLeftElt]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- An element followed by right multiplication by `e`: the product `x e`. -/
theorem comp_mulRightElt (e x : 𝟙_ C ⟶ A.X) :
    x ≫ mulRightElt A e = (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ e) ≫ μ[A.X] := by
  simp only [mulRightElt]
  rw [rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def, unitors_inv_equal,
    Category.assoc]

/-- Left multiplication by a product of elements. -/
theorem mulLeftElt_comp_mulLeftElt (e f : 𝟙_ C ⟶ A.X) :
    mulLeftElt A e ≫ mulLeftElt A f = mulLeftElt A ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ e) ≫ μ[A.X]) := by
  have h := mulLeftElt_whiskerRight_mul A f
  calc mulLeftElt A e ≫ mulLeftElt A f
      = (λ_ A.X).inv ≫ e ▷ A.X ≫ (μ[A.X] ≫ mulLeftElt A f) := by
        simp only [mulLeftElt, Category.assoc]
    _ = (λ_ A.X).inv ≫ (e ≫ mulLeftElt A f) ▷ A.X ≫ μ[A.X] := by
        rw [← h, comp_whiskerRight, Category.assoc]
    _ = mulLeftElt A ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ e) ≫ μ[A.X]) := by
        rw [comp_mulLeftElt]
        rfl

/-- Right multiplication by a product of elements. -/
theorem mulRightElt_comp_mulRightElt (e f : 𝟙_ C ⟶ A.X) :
    mulRightElt A e ≫ mulRightElt A f =
      mulRightElt A ((λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ f) ≫ μ[A.X]) := by
  have h := whiskerLeft_mulRightElt_mul A f
  calc mulRightElt A e ≫ mulRightElt A f
      = (ρ_ A.X).inv ≫ A.X ◁ e ≫ (μ[A.X] ≫ mulRightElt A f) := by
        simp only [mulRightElt, Category.assoc]
    _ = (ρ_ A.X).inv ≫ A.X ◁ (e ≫ mulRightElt A f) ≫ μ[A.X] := by
        rw [← h, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = mulRightElt A ((λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ f) ≫ μ[A.X]) := by
        rw [comp_mulRightElt]
        rfl

end Elt

/-- A corner of an algebra `A`: an idempotent element `e` together with splittings of the
idempotent endomorphisms `x ↦ e x e`, `x ↦ e x` and `x ↦ x e` of `A`. -/
structure Corner (A : Mon C) where
  /-- The idempotent element. -/
  e : 𝟙_ C ⟶ A.X
  idem : (λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ e) ≫ μ[A.X] = e
  /-- The object `e A e`. -/
  X : C
  /-- The inclusion of `e A e`. -/
  ι : X ⟶ A.X
  /-- The projection `x ↦ e x e`. -/
  π : A.X ⟶ X
  ι_π : ι ≫ π = 𝟙 X
  π_ι : π ≫ ι = mulLeftElt A e ≫ mulRightElt A e
  /-- The object `e A`. -/
  L : C
  /-- The inclusion of `e A`. -/
  ιL : L ⟶ A.X
  /-- The projection `x ↦ e x`. -/
  πL : A.X ⟶ L
  ιL_πL : ιL ≫ πL = 𝟙 L
  πL_ιL : πL ≫ ιL = mulLeftElt A e
  /-- The object `A e`. -/
  R : C
  /-- The inclusion of `A e`. -/
  ιR : R ⟶ A.X
  /-- The projection `x ↦ x e`. -/
  πR : A.X ⟶ R
  ιR_πR : ιR ≫ πR = 𝟙 R
  πR_ιR : πR ≫ ιR = mulRightElt A e

/-- In an idempotent complete category every idempotent element has a corner. -/
theorem Corner.exists_of_idem [IsIdempotentComplete C] (A : Mon C) (e : 𝟙_ C ⟶ A.X)
    (he : (λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ e) ≫ μ[A.X] = e) : ∃ K : Corner A, K.e = e := by
  have hl : mulLeftElt A e ≫ mulLeftElt A e = mulLeftElt A e := by
    rw [mulLeftElt_comp_mulLeftElt, he]
  have hr : mulRightElt A e ≫ mulRightElt A e = mulRightElt A e := by
    rw [mulRightElt_comp_mulRightElt, he]
  have hlr : (mulLeftElt A e ≫ mulRightElt A e) ≫ mulLeftElt A e ≫ mulRightElt A e =
      mulLeftElt A e ≫ mulRightElt A e := by
    rw [Category.assoc, ← Category.assoc (mulRightElt A e), ← mulLeftElt_comp_mulRightElt,
      Category.assoc, hr, ← Category.assoc, hl]
  obtain ⟨X, ι, π, h1, h2⟩ := IsIdempotentComplete.idempotents_split A.X _ hlr
  obtain ⟨L, ιL, πL, h3, h4⟩ := IsIdempotentComplete.idempotents_split A.X _ hl
  obtain ⟨R, ιR, πR, h5, h6⟩ := IsIdempotentComplete.idempotents_split A.X _ hr
  exact ⟨⟨e, he, X, ι, π, h1, h2, L, ιL, πL, h3, h4, R, ιR, πR, h5, h6⟩, rfl⟩

namespace Corner

variable {A : Mon C} (K : Corner A)

/-- Left multiplication by the idempotent of a corner is idempotent. -/
theorem mulLeftElt_idem : mulLeftElt A K.e ≫ mulLeftElt A K.e = mulLeftElt A K.e := by
  rw [mulLeftElt_comp_mulLeftElt, K.idem]

/-- Right multiplication by the idempotent of a corner is idempotent. -/
theorem mulRightElt_idem : mulRightElt A K.e ≫ mulRightElt A K.e = mulRightElt A K.e := by
  rw [mulRightElt_comp_mulRightElt, K.idem]

/-- The elements of `e A` are fixed by left multiplication by `e`. -/
@[reassoc]
theorem ιL_mulLeftElt : K.ιL ≫ mulLeftElt A K.e = K.ιL := by
  rw [← K.πL_ιL, ← Category.assoc, K.ιL_πL, Category.id_comp]

/-- The elements of `A e` are fixed by right multiplication by `e`. -/
theorem ιR_mulRightElt : K.ιR ≫ mulRightElt A K.e = K.ιR := by
  rw [← K.πR_ιR, ← Category.assoc, K.ιR_πR, Category.id_comp]

/-- The elements of `e A e` are fixed by `x ↦ e x e`. -/
theorem ι_mulLeftElt_mulRightElt : K.ι ≫ mulLeftElt A K.e ≫ mulRightElt A K.e = K.ι := by
  rw [← K.π_ι, ← Category.assoc, K.ι_π, Category.id_comp]

/-- The elements of `e A e` are fixed by left multiplication by `e`. -/
theorem ι_mulLeftElt : K.ι ≫ mulLeftElt A K.e = K.ι := by
  have h := K.ι_mulLeftElt_mulRightElt
  calc K.ι ≫ mulLeftElt A K.e
      = (K.ι ≫ mulLeftElt A K.e ≫ mulRightElt A K.e) ≫ mulLeftElt A K.e := by rw [h]
    _ = K.ι ≫ (mulLeftElt A K.e ≫ mulLeftElt A K.e) ≫ mulRightElt A K.e := by
        simp only [Category.assoc]
        rw [← mulLeftElt_comp_mulRightElt A K.e K.e]
    _ = K.ι := by rw [K.mulLeftElt_idem, h]

/-- The elements of `e A e` are fixed by right multiplication by `e`. -/
theorem ι_mulRightElt : K.ι ≫ mulRightElt A K.e = K.ι := by
  have h := K.ι_mulLeftElt_mulRightElt
  calc K.ι ≫ mulRightElt A K.e
      = (K.ι ≫ mulLeftElt A K.e ≫ mulRightElt A K.e) ≫ mulRightElt A K.e := by rw [h]
    _ = K.ι ≫ mulLeftElt A K.e ≫ mulRightElt A K.e ≫ mulRightElt A K.e := by
        simp only [Category.assoc]
    _ = K.ι := by rw [K.mulRightElt_idem, h]

/-- The idempotent element is fixed by left multiplication by itself. -/
theorem e_mulLeftElt : K.e ≫ mulLeftElt A K.e = K.e := by
  rw [comp_mulLeftElt, K.idem]

/-- The idempotent element is fixed by right multiplication by itself. -/
theorem e_mulRightElt : K.e ≫ mulRightElt A K.e = K.e := by
  rw [comp_mulRightElt, K.idem]

/-- The idempotent element lies in the corner. -/
theorem e_π_ι : K.e ≫ K.π ≫ K.ι = K.e := by
  rw [K.π_ι, ← Category.assoc, K.e_mulLeftElt, K.e_mulRightElt]

/-- The product of two elements of the corner lies in the corner. -/
theorem mul_π_ι : (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π ≫ K.ι = (K.ι ⊗ₘ K.ι) ≫ μ[A.X] := by
  rw [K.π_ι, ← Category.assoc μ[A.X], ← mulLeftElt_whiskerRight_mul, Category.assoc,
    ← whiskerLeft_mulRightElt_mul, tensorHom_comp_whiskerRight_assoc,
    tensorHom_comp_whiskerLeft_assoc, K.ι_mulLeftElt, K.ι_mulRightElt]

/-- The algebra structure of the corner `e A e`: the unit is `e` and the product is that of
`A`. -/
@[instance_reducible]
def monObj : MonObj K.X where
  one := K.e ≫ K.π
  mul := (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π
  one_mul := by
    have h : K.e ▷ A.X ≫ μ[A.X] = (λ_ A.X).hom ≫ mulLeftElt A K.e := by
      rw [mulLeftElt, Iso.hom_inv_id_assoc]
    rw [whiskerRight_comp_tensorHom_assoc, Category.assoc, K.e_π_ι,
      MonoidalCategory.tensorHom_def', Category.assoc, reassoc_of% h,
      leftUnitor_naturality_assoc, ← Category.assoc K.ι, K.ι_mulLeftElt, K.ι_π,
      Category.comp_id]
  mul_one := by
    have h : A.X ◁ K.e ≫ μ[A.X] = (ρ_ A.X).hom ≫ mulRightElt A K.e := by
      rw [mulRightElt, Iso.hom_inv_id_assoc]
    rw [whiskerLeft_comp_tensorHom_assoc, Category.assoc, K.e_π_ι,
      MonoidalCategory.tensorHom_def, Category.assoc, reassoc_of% h,
      rightUnitor_naturality_assoc, ← Category.assoc K.ι, K.ι_mulRightElt, K.ι_π,
      Category.comp_id]
  mul_assoc := by
    have hl : ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ▷ K.X ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π =
        ((K.ι ⊗ₘ K.ι) ⊗ₘ K.ι) ≫ μ[A.X] ▷ A.X ≫ μ[A.X] ≫ K.π := by
      rw [whiskerRight_comp_tensorHom_assoc, Category.assoc, Category.assoc, K.mul_π_ι,
        ← tensorHom_comp_whiskerRight_assoc]
    have hr : K.X ◁ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π =
        (K.ι ⊗ₘ (K.ι ⊗ₘ K.ι)) ≫ A.X ◁ μ[A.X] ≫ μ[A.X] ≫ K.π := by
      rw [whiskerLeft_comp_tensorHom_assoc, Category.assoc, Category.assoc, K.mul_π_ι,
        ← tensorHom_comp_whiskerLeft_assoc]
    rw [hl, hr, MonObj.mul_assoc_assoc, associator_naturality_assoc]

/-- The corner algebra `e A e`. -/
def mon : Mon C := @Mon.mk _ _ _ K.X K.monObj

/-- The projection onto `e A` absorbs left multiplication by `e`. -/
theorem mulLeftElt_πL : mulLeftElt A K.e ≫ K.πL = K.πL := by
  rw [← K.πL_ιL, Category.assoc, K.ιL_πL, Category.comp_id]

/-- `(x y) z = x (y z)`, for three maps into the algebra. -/
@[reassoc]
theorem tensorHom_mul_assoc (A : Mon C) {X Y Z : C} (f : X ⟶ A.X) (g : Y ⟶ A.X)
    (h : Z ⟶ A.X) :
    (((f ⊗ₘ g) ≫ μ[A.X]) ⊗ₘ h) ≫ μ[A.X] =
      (α_ X Y Z).hom ≫ (f ⊗ₘ ((g ⊗ₘ h) ≫ μ[A.X])) ≫ μ[A.X] := by
  rw [← tensorHom_comp_whiskerRight_assoc, MonObj.mul_assoc, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc]

/-- The product of an element of `e A e` and an element of `e A` lies in `e A`. -/
theorem mul_πL_ιL : (K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL ≫ K.ιL = (K.ι ⊗ₘ K.ιL) ≫ μ[A.X] := by
  rw [K.πL_ιL, ← mulLeftElt_whiskerRight_mul, tensorHom_comp_whiskerRight_assoc,
    K.ι_mulLeftElt]

/-- The unit of `e A e` acts on `e A` as the identity. -/
theorem left_one_actLeft :
    (K.e ≫ K.π) ▷ K.L ≫ (K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL = (λ_ K.L).hom := by
  have h : (K.e ⊗ₘ K.ιL) ≫ μ[A.X] = (λ_ K.L).hom ≫ K.ιL := by
    rw [← cancel_epi (λ_ K.L).inv, leftUnitor_inv_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]
    exact K.ιL_mulLeftElt
  rw [whiskerRight_comp_tensorHom_assoc, Category.assoc, K.e_π_ι, reassoc_of% h, K.ιL_πL,
    Category.comp_id]

/-- The left action of `e A e` on `e A` is associative. -/
theorem left_left_assoc :
    ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ▷ K.L ≫ (K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL =
      (α_ K.X K.X K.L).hom ≫ K.X ◁ ((K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL) ≫
        (K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL := by
  rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc]
  rw [K.mul_π_ι, K.mul_πL_ιL, tensorHom_mul_assoc_assoc]

/-- The unit of `A` acts on `e A` as the identity. -/
theorem left_actRight_one :
    K.L ◁ η[A.X] ≫ K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL = (ρ_ K.L).hom := by
  rw [whisker_exchange_assoc, MonObj.mul_one_assoc, rightUnitor_naturality_assoc, K.ιL_πL,
    Category.comp_id]

/-- The right action of `A` on `e A` is associative. -/
theorem left_right_assoc :
    K.L ◁ μ[A.X] ≫ K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL =
      (α_ K.L A.X A.X).inv ≫ (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL) ▷ A.X ≫
        K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc K.πL, K.πL_ιL,
    reassoc_of% (mulLeftElt_whiskerRight_mul A K.e), K.mulLeftElt_πL,
    MonObj.mul_assoc_assoc, whisker_exchange_assoc]
  simp

/-- The two actions on `e A` commute. -/
theorem left_middle_assoc :
    ((K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL) ▷ A.X ≫ K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL =
      (α_ K.X K.L A.X).hom ≫ K.X ◁ (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL) ≫
        (K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL := by
  have h : (K.ι ⊗ₘ (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL ≫ K.ιL)) ≫ μ[A.X] =
      (K.ι ⊗ₘ K.ιL ▷ A.X) ≫ A.X ◁ μ[A.X] ≫ μ[A.X] := by
    rw [K.πL_ιL, ← tensorHom_comp_whiskerLeft_assoc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, ← mulRightElt_whiskerRight_mul, whisker_exchange_assoc,
      tensorHom_comp_whiskerRight_assoc, K.ι_mulRightElt]
  rw [whiskerLeft_comp_tensorHom_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h, ← comp_whiskerRight_assoc K.πL, K.πL_ιL,
    reassoc_of% (mulLeftElt_whiskerRight_mul A K.e), K.mulLeftElt_πL,
    MonObj.mul_assoc_assoc]
  simp [MonoidalCategory.tensorHom_def]

/-- The `e A e`-`A`-bimodule `e A`. -/
def left : Bimod K.mon A where
  X := K.L
  actLeft := (K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL
  actRight := K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL
  one_actLeft := K.left_one_actLeft
  left_assoc := K.left_left_assoc
  actRight_one := K.left_actRight_one
  right_assoc := K.left_right_assoc
  middle_assoc := K.left_middle_assoc

/-- The projection onto `A e` absorbs `x ↦ x e`. -/
theorem mulRightElt_πR : mulRightElt A K.e ≫ K.πR = K.πR := by
  rw [← K.πR_ιR, Category.assoc, K.ιR_πR, Category.comp_id]

/-- The product of an element of `A e` and an element of the corner lies in `A e`. -/
theorem mul_πR_ιR : (K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR ≫ K.ιR = (K.ιR ⊗ₘ K.ι) ≫ μ[A.X] := by
  rw [K.πR_ιR, ← whiskerLeft_mulRightElt_mul, MonoidalCategory.tensorHom_def, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, K.ι_mulRightElt, Category.assoc]

/-- The product of an element of `A` and an element of `A e` lies in `A e`. -/
theorem whiskerLeft_ιR_mul : A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR ≫ K.ιR = A.X ◁ K.ιR ≫ μ[A.X] := by
  rw [K.πR_ιR, ← whiskerLeft_mulRightElt_mul, ← MonoidalCategory.whiskerLeft_comp_assoc,
    K.ιR_mulRightElt]

/-- The `A`-`e A e`-bimodule `A e`. -/
def right : Bimod A K.mon where
  X := K.R
  actLeft := A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR
  actRight := (K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR
  one_actLeft := by
    rw [← whisker_exchange_assoc, MonObj.one_mul_assoc, leftUnitor_naturality_assoc, K.ιR_πR,
      Category.comp_id]
  left_assoc := by
    have h : A.X ◁ (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR) ≫ A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR =
        A.X ◁ A.X ◁ K.ιR ≫ A.X ◁ μ[A.X] ≫ μ[A.X] ≫ K.πR := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
        K.whiskerLeft_ιR_mul, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h, ← whisker_exchange_assoc, MonObj.mul_assoc_assoc, associator_naturality_right_assoc]
  actRight_one := by
    change K.R ◁ (K.e ≫ K.π) ≫ (K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR = (ρ_ K.R).hom
    have h1 : A.X ◁ K.e ≫ μ[A.X] = (ρ_ A.X).hom ≫ mulRightElt A K.e := by
      rw [mulRightElt, Iso.hom_inv_id_assoc]
    rw [MonoidalCategory.tensorHom_def', Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, K.e_π_ι,
      whisker_exchange_assoc, reassoc_of% h1, rightUnitor_naturality_assoc,
      K.mulRightElt_πR, K.ιR_πR, Category.comp_id]
  right_assoc := by
    change K.R ◁ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ≫ (K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR =
      (α_ K.R K.X K.X).inv ≫ ((K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR) ▷ K.X ≫
        (K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR
    have hl : K.R ◁ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ≫ (K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR =
        (K.ιR ⊗ₘ (K.ι ⊗ₘ K.ι)) ≫ A.X ◁ μ[A.X] ≫ μ[A.X] ≫ K.πR := by
      rw [whiskerLeft_comp_tensorHom_assoc, Category.assoc, Category.assoc, K.mul_π_ι,
        ← tensorHom_comp_whiskerLeft_assoc]
    have hr : ((K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR) ▷ K.X ≫ (K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR =
        ((K.ιR ⊗ₘ K.ι) ⊗ₘ K.ι) ≫ μ[A.X] ▷ A.X ≫ μ[A.X] ≫ K.πR := by
      rw [whiskerRight_comp_tensorHom_assoc, Category.assoc, Category.assoc, K.mul_πR_ιR,
        ← tensorHom_comp_whiskerRight_assoc]
    rw [hl, hr, MonObj.mul_assoc_flip_assoc, associator_inv_naturality_assoc]
  middle_assoc := by
    change (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR) ▷ K.X ≫ (K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR =
      (α_ A.X K.R K.X).hom ≫ A.X ◁ ((K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR) ≫
        A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR
    have hl : (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR) ▷ K.X ≫ (K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR =
        (A.X ◁ K.ιR) ▷ K.X ≫ (A.X ⊗ A.X) ◁ K.ι ≫ μ[A.X] ▷ A.X ≫ μ[A.X] ≫ K.πR := by
      rw [MonoidalCategory.tensorHom_def, Category.assoc,
        ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, Category.assoc,
        K.whiskerLeft_ιR_mul, MonoidalCategory.comp_whiskerRight, Category.assoc,
        ← whisker_exchange_assoc]
    have hr : A.X ◁ ((K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR) ≫ A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR =
        A.X ◁ K.ιR ▷ K.X ≫ A.X ◁ A.X ◁ K.ι ≫ A.X ◁ μ[A.X] ≫ μ[A.X] ≫ K.πR := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
        K.mul_πR_ιR, MonoidalCategory.tensorHom_def, Category.assoc,
        MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Category.assoc]
    rw [hl, hr, MonObj.mul_assoc_assoc, associator_naturality_right_assoc,
      associator_naturality_middle_assoc]

/-- The product of an element of `e A` with an element of `A` lies in `e A`. -/
theorem ιL_whiskerRight_mul_πL_ιL :
    K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL ≫ K.ιL = K.ιL ▷ A.X ≫ μ[A.X] := by
  rw [K.πL_ιL, ← mulLeftElt_whiskerRight_mul, ← comp_whiskerRight_assoc, K.ιL_mulLeftElt]

/-- The product of an element of `A` with an element of `e A e` lies in `A e`. -/
theorem whiskerLeft_ι_mul_πR_ιR :
    A.X ◁ K.ι ≫ μ[A.X] ≫ K.πR ≫ K.ιR = A.X ◁ K.ι ≫ μ[A.X] := by
  rw [K.πR_ιR, ← whiskerLeft_mulRightElt_mul, ← whiskerLeft_comp_assoc, K.ι_mulRightElt]

/-- The product of an element of `e A e` with an element of `A` lies in `e A`. -/
theorem ι_whiskerRight_mul_πL_ιL :
    K.ι ▷ A.X ≫ μ[A.X] ≫ K.πL ≫ K.ιL = K.ι ▷ A.X ≫ μ[A.X] := by
  rw [K.πL_ιL, ← mulLeftElt_whiskerRight_mul, ← comp_whiskerRight_assoc, K.ι_mulLeftElt]

/-- `(a (a' e)) e = (a a') e` in `A e`. -/
theorem whiskerLeft_mulRightElt_mul_πR :
    A.X ◁ mulRightElt A K.e ≫ μ[A.X] ≫ K.πR = μ[A.X] ≫ K.πR := by
  rw [whiskerLeft_mulRightElt_mul_assoc, K.mulRightElt_πR]

/-- `e ((e a) a') = e (a a')` in `e A`. -/
theorem mulLeftElt_whiskerRight_mul_πL :
    mulLeftElt A K.e ▷ A.X ≫ μ[A.X] ≫ K.πL = μ[A.X] ≫ K.πL := by
  rw [mulLeftElt_whiskerRight_mul_assoc, K.mulLeftElt_πL]

/-- The multiplication `a e ⊗ e a' ↦ a e a'` commutes with the left actions of `A`. -/
theorem incl_actLeft :
    (α_ A.X K.R K.L).inv ≫ (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR) ▷ K.L ≫
        K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X] =
      A.X ◁ (K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X]) ≫ μ[A.X] := by
  calc (α_ A.X K.R K.L).inv ≫ (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR) ▷ K.L ≫
        K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X]
      = (α_ A.X K.R K.L).inv ≫ (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR ≫ K.ιR) ▷ K.L ≫
          A.X ◁ K.ιL ≫ μ[A.X] := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = (α_ A.X K.R K.L).inv ≫ (A.X ◁ K.ιR ≫ μ[A.X]) ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X] := by
        rw [K.whiskerLeft_ιR_mul]
    _ = 𝟙 _ ⊗≫ A.X ◁ K.ιR ▷ K.L ⊗≫ (μ[A.X] ▷ K.L ≫ A.X ◁ K.ιL) ≫ μ[A.X] := by
        monoidal
    _ = 𝟙 _ ⊗≫ A.X ◁ K.ιR ▷ K.L ⊗≫ ((A.X ⊗ A.X) ◁ K.ιL ≫ μ[A.X] ▷ A.X) ≫ μ[A.X] := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ A.X ◁ K.ιR ▷ K.L ⊗≫ (A.X ⊗ A.X) ◁ K.ιL ≫ (μ[A.X] ▷ A.X ≫ μ[A.X]) := by
        monoidal
    _ = 𝟙 _ ⊗≫ A.X ◁ K.ιR ▷ K.L ⊗≫ (A.X ⊗ A.X) ◁ K.ιL ≫
          ((α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ μ[A.X]) := by
        rw [MonObj.mul_assoc]
    _ = A.X ◁ (K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X]) ≫ μ[A.X] := by monoidal

/-- The multiplication `a e ⊗ e a' ↦ a e a'` commutes with the right actions of `A`. -/
theorem incl_actRight :
    (α_ K.R K.L A.X).hom ≫ K.R ◁ (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL) ≫
        K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X] =
      (K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X]) ▷ A.X ≫ μ[A.X] := by
  calc (α_ K.R K.L A.X).hom ≫ K.R ◁ (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL) ≫
        K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X]
      = (α_ K.R K.L A.X).hom ≫ K.ιR ▷ (K.L ⊗ A.X) ≫
          A.X ◁ (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL ≫ K.ιL) ≫ μ[A.X] := by
        rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
        simp only [Category.assoc]
    _ = (α_ K.R K.L A.X).hom ≫ K.ιR ▷ (K.L ⊗ A.X) ≫ A.X ◁ (K.ιL ▷ A.X ≫ μ[A.X]) ≫ μ[A.X] := by
        rw [K.ιL_whiskerRight_mul_πL_ιL]
    _ = 𝟙 _ ⊗≫ K.ιR ▷ K.L ▷ A.X ⊗≫ A.X ◁ K.ιL ▷ A.X ⊗≫ (A.X ◁ μ[A.X] ≫ μ[A.X]) := by
        monoidal
    _ = 𝟙 _ ⊗≫ K.ιR ▷ K.L ▷ A.X ⊗≫ A.X ◁ K.ιL ▷ A.X ⊗≫
          ((α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X ≫ μ[A.X]) := by
        rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
    _ = (K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X]) ▷ A.X ≫ μ[A.X] := by monoidal

/-- The multiplication `a e ⊗ e a' ↦ a e a'` identifies the two actions of `e A e`. -/
theorem incl_balanced :
    ((K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR) ▷ K.L ≫ K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X] =
      (α_ K.R K.X K.L).hom ≫ K.R ◁ ((K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL) ≫
        K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X] := by
  calc ((K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR) ▷ K.L ≫ K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X]
      = (K.ιR ▷ K.X ≫ A.X ◁ K.ι ≫ μ[A.X] ≫ K.πR ≫ K.ιR) ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X] := by
        simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
    _ = (K.ιR ▷ K.X ≫ A.X ◁ K.ι ≫ μ[A.X]) ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X] := by
        rw [K.whiskerLeft_ι_mul_πR_ιR]
    _ = (K.R ⊗ K.X) ◁ K.ιL ≫ (K.ιR ▷ K.X ≫ A.X ◁ K.ι ≫ μ[A.X]) ▷ A.X ≫ μ[A.X] := by
        rw [← whisker_exchange_assoc]
    _ = (K.R ⊗ K.X) ◁ K.ιL ≫ (K.ιR ▷ K.X ≫ A.X ◁ K.ι) ▷ A.X ≫ (μ[A.X] ▷ A.X ≫ μ[A.X]) := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = (K.R ⊗ K.X) ◁ K.ιL ≫ (K.ιR ▷ K.X ≫ A.X ◁ K.ι) ▷ A.X ≫
          ((α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ μ[A.X]) := by
        rw [MonObj.mul_assoc]
    _ = (α_ K.R K.X K.L).hom ≫ K.R ◁ (K.X ◁ K.ιL) ≫ K.ιR ▷ (K.X ⊗ A.X) ≫
          A.X ◁ (K.ι ▷ A.X ≫ μ[A.X]) ≫ μ[A.X] := by
        monoidal
    _ = (α_ K.R K.X K.L).hom ≫ K.R ◁ (K.X ◁ K.ιL) ≫ K.ιR ▷ (K.X ⊗ A.X) ≫
          A.X ◁ (K.ι ▷ A.X ≫ μ[A.X] ≫ K.πL ≫ K.ιL) ≫ μ[A.X] := by
        rw [K.ι_whiskerRight_mul_πL_ιL]
    _ = (α_ K.R K.X K.L).hom ≫ K.R ◁ ((K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL) ≫
          K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X] := by
        rw [whisker_exchange_assoc K.ιR ((K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL),
          ← whiskerLeft_comp_assoc A.X]
        simp only [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        rw [whisker_exchange_assoc K.ιR (K.X ◁ K.ιL)]

/-- The retraction `a ↦ s(a)` followed by the projections commutes with the left actions of
`A`, for a left linear `s : A ⟶ A ⊗ A`. -/
theorem retr_actLeft (s : A.X ⟶ A.X ⊗ A.X)
    (hsl : μ[A.X] ≫ s = A.X ◁ s ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) :
    μ[A.X] ≫ s ≫ K.πR ▷ A.X ≫ K.R ◁ K.πL =
      A.X ◁ (s ≫ K.πR ▷ A.X ≫ K.R ◁ K.πL) ≫ (α_ A.X K.R K.L).inv ≫
        (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR) ▷ K.L := by
  calc μ[A.X] ≫ s ≫ K.πR ▷ A.X ≫ K.R ◁ K.πL
      = A.X ◁ s ≫ (α_ A.X A.X A.X).inv ≫ (μ[A.X] ≫ K.πR) ▷ A.X ≫ K.R ◁ K.πL := by
        rw [reassoc_of% hsl, comp_whiskerRight, Category.assoc]
    _ = A.X ◁ s ≫ (α_ A.X A.X A.X).inv ≫
          (A.X ◁ (K.πR ≫ K.ιR) ≫ μ[A.X] ≫ K.πR) ▷ A.X ≫ K.R ◁ K.πL := by
        rw [K.πR_ιR, K.whiskerLeft_mulRightElt_mul_πR]
    _ = A.X ◁ s ≫ 𝟙 _ ⊗≫ A.X ◁ K.πR ▷ A.X ⊗≫
          ((A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR) ▷ A.X ≫ K.R ◁ K.πL) := by
        monoidal
    _ = A.X ◁ s ≫ 𝟙 _ ⊗≫ A.X ◁ K.πR ▷ A.X ⊗≫
          ((A.X ⊗ K.R) ◁ K.πL ≫ (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR) ▷ K.L) := by
        rw [whisker_exchange]
    _ = A.X ◁ (s ≫ K.πR ▷ A.X ≫ K.R ◁ K.πL) ≫ (α_ A.X K.R K.L).inv ≫
          (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR) ▷ K.L := by
        monoidal

/-- The retraction `a ↦ s(a)` followed by the projections commutes with the right actions of
`A`, for a right linear `s : A ⟶ A ⊗ A`. -/
theorem retr_actRight (s : A.X ⟶ A.X ⊗ A.X)
    (hsr : μ[A.X] ≫ s = s ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) :
    μ[A.X] ≫ s ≫ K.πR ▷ A.X ≫ K.R ◁ K.πL =
      (s ≫ K.πR ▷ A.X ≫ K.R ◁ K.πL) ▷ A.X ≫ (α_ K.R K.L A.X).hom ≫
        K.R ◁ (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL) := by
  calc μ[A.X] ≫ s ≫ K.πR ▷ A.X ≫ K.R ◁ K.πL
      = s ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X] ≫ K.πR ▷ A.X) ≫ K.R ◁ K.πL := by
        rw [reassoc_of% hsr]
        simp only [Category.assoc]
    _ = s ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ (K.πR ▷ (A.X ⊗ A.X) ≫ K.R ◁ μ[A.X]) ≫
          K.R ◁ K.πL := by
        rw [whisker_exchange]
    _ = s ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ K.πR ▷ (A.X ⊗ A.X) ≫
          K.R ◁ ((K.πL ≫ K.ιL) ▷ A.X ≫ μ[A.X] ≫ K.πL) := by
        rw [K.πL_ιL, K.mulLeftElt_whiskerRight_mul_πL]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (s ≫ K.πR ▷ A.X ≫ K.R ◁ K.πL) ▷ A.X ≫ (α_ K.R K.L A.X).hom ≫
          K.R ◁ (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL) := by
        monoidal

/-- `(u (e x e)) e = (u x) e` for `u` in `A e`. -/
theorem whiskerLeft_π_mul_πR :
    K.R ◁ K.π ≫ K.ιR ▷ K.X ≫ A.X ◁ K.ι ≫ μ[A.X] ≫ K.πR = K.ιR ▷ A.X ≫ μ[A.X] ≫ K.πR := by
  calc K.R ◁ K.π ≫ K.ιR ▷ K.X ≫ A.X ◁ K.ι ≫ μ[A.X] ≫ K.πR
      = K.ιR ▷ A.X ≫ A.X ◁ mulLeftElt A K.e ≫ A.X ◁ mulRightElt A K.e ≫ μ[A.X] ≫ K.πR := by
        rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, K.π_ι,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (K.ιR ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] ≫ K.πR := by
        rw [K.whiskerLeft_mulRightElt_mul_πR, ← mulRightElt_whiskerRight_mul_assoc,
          comp_whiskerRight, Category.assoc]
    _ = K.ιR ▷ A.X ≫ μ[A.X] ≫ K.πR := by rw [K.ιR_mulRightElt]

/-- The composite of the multiplication `a e ⊗ e a' ↦ a e a'` and the retraction is the right
action of `e A e` on `A e` after the morphism `u ⊗ v ↦ (u ⊗ e x e) ⊗ e y`, where
`s(v) = ∑ x ⊗ y`. -/
theorem incl_retr (s : A.X ⟶ A.X ⊗ A.X)
    (hsl : μ[A.X] ≫ s = A.X ◁ s ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) :
    (K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X]) ≫ s ≫ K.πR ▷ A.X ≫ K.R ◁ K.πL =
      (K.R ◁ (K.ιL ≫ s) ≫ (α_ K.R A.X A.X).inv ≫ (K.R ◁ K.π) ▷ A.X ≫ (K.R ⊗ K.X) ◁ K.πL) ≫
        ((K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR) ▷ K.L := by
  calc (K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X]) ≫ s ≫ K.πR ▷ A.X ≫ K.R ◁ K.πL
      = (K.ιR ▷ K.L ≫ A.X ◁ (K.ιL ≫ s)) ≫ (α_ A.X A.X A.X).inv ≫ (μ[A.X] ≫ K.πR) ▷ A.X ≫
          K.R ◁ K.πL := by
        simp only [Category.assoc]
        rw [reassoc_of% hsl]
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = (K.R ◁ (K.ιL ≫ s) ≫ K.ιR ▷ (A.X ⊗ A.X)) ≫ (α_ A.X A.X A.X).inv ≫
          (μ[A.X] ≫ K.πR) ▷ A.X ≫ K.R ◁ K.πL := by
        rw [whisker_exchange]
    _ = K.R ◁ (K.ιL ≫ s) ≫ (α_ K.R A.X A.X).inv ≫ (K.ιR ▷ A.X ≫ μ[A.X] ≫ K.πR) ▷ A.X ≫
          K.R ◁ K.πL := by
        monoidal
    _ = K.R ◁ (K.ιL ≫ s) ≫ (α_ K.R A.X A.X).inv ≫ (K.R ◁ K.π) ▷ A.X ≫
          ((K.ιR ▷ K.X ≫ A.X ◁ K.ι ≫ μ[A.X] ≫ K.πR) ▷ A.X ≫ K.R ◁ K.πL) := by
        rw [← K.whiskerLeft_π_mul_πR]
        simp only [comp_whiskerRight, Category.assoc]
    _ = K.R ◁ (K.ιL ≫ s) ≫ (α_ K.R A.X A.X).inv ≫ (K.R ◁ K.π) ▷ A.X ≫
          ((K.R ⊗ K.X) ◁ K.πL ≫ (K.ιR ▷ K.X ≫ A.X ◁ K.ι ≫ μ[A.X] ≫ K.πR) ▷ K.L) := by
        rw [whisker_exchange]
    _ = (K.R ◁ (K.ιL ≫ s) ≫ (α_ K.R A.X A.X).inv ≫ (K.R ◁ K.π) ▷ A.X ≫
          (K.R ⊗ K.X) ◁ K.πL) ≫ ((K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR) ▷ K.L := by
        simp only [MonoidalCategory.tensorHom_def, Category.assoc]

/-- `(e x e) (e y) = (e x e) y`. -/
@[reassoc]
theorem mulLeftElt_mulRightElt_whiskerRight_whiskerLeft_mul :
    (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ A.X ◁ mulLeftElt A K.e ≫ μ[A.X] =
      (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] := by
  rw [← mulRightElt_whiskerRight_mul, ← comp_whiskerRight_assoc, Category.assoc,
    K.mulRightElt_idem]

/-- The morphism `u ⊗ v ↦ (u ⊗ e x e) ⊗ e y`, where `s(v) = ∑ x ⊗ y`, is a section of the left
action of `e A e` on `e A` when `∑ (e x e) y = e v`. -/
theorem section_actLeft (s : A.X ⟶ A.X ⊗ A.X)
    (hse : s ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] = mulLeftElt A K.e) :
    (K.R ◁ (K.ιL ≫ s) ≫ (α_ K.R A.X A.X).inv ≫ (K.R ◁ K.π) ▷ A.X ≫ (K.R ⊗ K.X) ◁ K.πL) ≫
        (α_ K.R K.X K.L).hom ≫ K.R ◁ ((K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL) = 𝟙 (K.R ⊗ K.L) := by
  calc (K.R ◁ (K.ιL ≫ s) ≫ (α_ K.R A.X A.X).inv ≫ (K.R ◁ K.π) ▷ A.X ≫ (K.R ⊗ K.X) ◁ K.πL) ≫
        (α_ K.R K.X K.L).hom ≫ K.R ◁ ((K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL)
      = K.R ◁ (K.ιL ≫ s ≫ K.π ▷ A.X ≫ (K.X ◁ (K.πL ≫ K.ιL) ≫ K.ι ▷ A.X) ≫ μ[A.X] ≫ K.πL) := by
        simp only [MonoidalCategory.tensorHom_def']
        monoidal
    _ = K.R ◁ (K.ιL ≫ s ≫ K.π ▷ A.X ≫ (K.ι ▷ A.X ≫ A.X ◁ mulLeftElt A K.e) ≫ μ[A.X] ≫
          K.πL) := by
        rw [K.πL_ιL, whisker_exchange]
    _ = K.R ◁ (K.ιL ≫ s ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] ≫ K.πL) := by
        rw [← K.mulLeftElt_mulRightElt_whiskerRight_whiskerLeft_mul_assoc, ← K.π_ι]
        simp only [comp_whiskerRight, Category.assoc]
    _ = 𝟙 (K.R ⊗ K.L) := by
        rw [reassoc_of% hse, K.ιL_mulLeftElt_assoc, K.ιL_πL, whiskerLeft_id]

/-- The morphism `a ↦ ∑ a x ⊗ y` is left linear. -/
theorem coact_actLeft (c : 𝟙_ C ⟶ A.X ⊗ A.X) :
    μ[A.X] ≫ (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X =
      A.X ◁ ((ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫
        (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X := by
  calc μ[A.X] ≫ (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X
      = (ρ_ (A.X ⊗ A.X)).inv ≫ (μ[A.X] ▷ 𝟙_ C ≫ A.X ◁ c) ≫ (α_ A.X A.X A.X).inv ≫
          μ[A.X] ▷ A.X := by
        monoidal
    _ = (ρ_ (A.X ⊗ A.X)).inv ≫ ((A.X ⊗ A.X) ◁ c ≫ μ[A.X] ▷ (A.X ⊗ A.X)) ≫
          (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (A.X ⊗ A.X) ◁ c ⊗≫ (μ[A.X] ▷ A.X ≫ μ[A.X]) ▷ A.X := by monoidal
    _ = 𝟙 _ ⊗≫ (A.X ⊗ A.X) ◁ c ⊗≫
          ((α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ μ[A.X]) ▷ A.X := by
        rw [MonObj.mul_assoc]
    _ = A.X ◁ ((ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫
          (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X := by
        monoidal

/-- For a central `c = ∑ x ⊗ y` with `∑ e x e y = e`: `∑ (e x' e) y' = e a` where
`∑ x' ⊗ y' = ∑ a x ⊗ y = ∑ x ⊗ y a`. -/
theorem coact_full (c : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hfull : c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] = K.e) :
    ((ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫
        (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] = mulLeftElt A K.e := by
  calc ((ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫
        (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X]
      = (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫
          (A.X ◁ μ[A.X] ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X) ≫ μ[A.X] := by
        rw [← hc]
        simp only [Category.assoc]
    _ = (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫
          ((mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ (A.X ⊗ A.X) ≫ A.X ◁ μ[A.X]) ≫ μ[A.X] := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X) ▷ A.X ⊗≫
          (A.X ◁ μ[A.X] ≫ μ[A.X]) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X) ▷ A.X ⊗≫
          ((α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X ≫ μ[A.X]) := by
        rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
    _ = (λ_ A.X).inv ≫ (c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X]) ▷ A.X ≫
          μ[A.X] := by
        monoidal
    _ = mulLeftElt A K.e := by rw [hfull, mulLeftElt]

section Tensor

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

section

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection of `e x e` is that of `x`. -/
private theorem mulLeftElt_mulRightElt_π :
    mulLeftElt A K.e ≫ mulRightElt A K.e ≫ K.π = K.π := by
  rw [← Category.assoc, ← K.π_ι, Category.assoc, K.ι_π, Category.comp_id]

/-- The projection onto the corner absorbs left multiplication by `e`. -/
private theorem mulLeftElt_π : mulLeftElt A K.e ≫ K.π = K.π := by
  calc mulLeftElt A K.e ≫ K.π
      = (mulLeftElt A K.e ≫ mulLeftElt A K.e) ≫ mulRightElt A K.e ≫ K.π := by
        rw [Category.assoc, K.mulLeftElt_mulRightElt_π]
    _ = K.π := by rw [K.mulLeftElt_idem, K.mulLeftElt_mulRightElt_π]

/-- The projection onto the corner absorbs right multiplication by `e`. -/
private theorem mulRightElt_π : mulRightElt A K.e ≫ K.π = K.π := by
  calc mulRightElt A K.e ≫ K.π
      = mulLeftElt A K.e ≫ (mulRightElt A K.e ≫ mulRightElt A K.e) ≫ K.π := by
        rw [Category.assoc, ← Category.assoc (mulLeftElt A K.e),
          mulLeftElt_comp_mulRightElt A K.e K.e, Category.assoc, K.mulLeftElt_mulRightElt_π]
    _ = K.π := by rw [K.mulRightElt_idem, K.mulLeftElt_mulRightElt_π]

/-- The product of an element of `e A` and an element of `A e` lies in `e A e`. -/
@[reassoc]
private theorem ιL_ιR_mul_π_ι :
    (K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π ≫ K.ι = (K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] := by
  rw [K.π_ι, ← Category.assoc μ[A.X], ← mulLeftElt_whiskerRight_mul, Category.assoc,
    ← whiskerLeft_mulRightElt_mul, ← MonoidalCategory.tensorHom_def_assoc,
    tensorHom_comp_tensorHom_assoc, K.ιL_mulLeftElt, K.ιR_mulRightElt]

/-- The projection of `(e x) y` is that of `x y`. -/
private theorem mulLeftElt_whiskerRight_mul_π :
    mulLeftElt A K.e ▷ A.X ≫ μ[A.X] ≫ K.π = μ[A.X] ≫ K.π := by
  rw [reassoc_of% mulLeftElt_whiskerRight_mul A K.e, K.mulLeftElt_π]

/-- The projection of `x (y e)` is that of `x y`. -/
private theorem whiskerLeft_mulRightElt_mul_π :
    A.X ◁ mulRightElt A K.e ≫ μ[A.X] ≫ K.π = μ[A.X] ≫ K.π := by
  rw [reassoc_of% whiskerLeft_mulRightElt_mul A K.e, K.mulRightElt_π]

/-- The multiplication `e a ⊗ a' e ↦ e a a' e` is balanced over `A`. -/
private theorem tensorIso_balanced :
    (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL) ▷ K.R ≫ (K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π =
      ((α_ K.L A.X K.R).hom ≫ K.L ◁ (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR)) ≫
        (K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π := by
  rw [whiskerRight_comp_tensorHom_assoc]
  simp only [Category.assoc]
  rw [whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, K.πL_ιL, K.πR_ιR]
  rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    K.mulLeftElt_whiskerRight_mul_π, K.whiskerLeft_mulRightElt_mul_π]
  rw [MonObj.mul_assoc_assoc, ← tensorHom_id, ← id_tensorHom A.X K.ιR,
    associator_naturality_assoc]

/-- `x ⊗ e ↦ x e`. -/
@[reassoc]
private theorem tensorHom_e_mul {Z : C} (f : Z ⟶ A.X) :
    (ρ_ Z).inv ≫ (f ⊗ₘ K.e) ≫ μ[A.X] = f ≫ mulRightElt A K.e := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]
  rfl

/-- `w e = w` for `w` in `A e`. -/
private theorem right_act_e :
    (ρ_ K.R).inv ≫ (K.ιR ⊗ₘ (K.e ≫ K.πR)) ≫ A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR = 𝟙 K.R := by
  rw [tensorHom_comp_whiskerLeft_assoc, Category.assoc, K.πR_ιR, K.e_mulRightElt,
    K.tensorHom_e_mul_assoc, reassoc_of% K.ιR_mulRightElt, K.ιR_πR]

/-- `x ↦ x ⊗ e ↦ x e = x` for `x` in `e A e`. -/
private theorem tensorIso_inv_hom :
    (ρ_ K.X).inv ≫ ((K.ι ≫ K.πL) ⊗ₘ (K.e ≫ K.πR)) ≫ (K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π =
      𝟙 K.X := by
  rw [tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, K.πL_ιL,
    K.πR_ιR, K.ι_mulLeftElt, K.e_mulRightElt, K.tensorHom_e_mul_assoc,
    reassoc_of% K.ι_mulRightElt, K.ι_π]

/-- `v w ⊗ e` is the right action of `w` on `v`, tensored with `e`. -/
@[reassoc]
private theorem tensorIso_hom_tensor_e :
    (K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π ≫ (ρ_ K.X).inv ≫ ((K.ι ≫ K.πL) ⊗ₘ (K.e ≫ K.πR)) =
      (ρ_ (K.L ⊗ K.R)).inv ≫ ((K.L ◁ K.ιR) ⊗ₘ (K.e ≫ K.πR)) ≫
        (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL) ▷ K.R := by
  rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    rightUnitor_inv_naturality_assoc, whiskerRight_comp_tensorHom, whiskerRight_comp_tensorHom,
    whiskerRight_comp_tensorHom, K.ιL_ιR_mul_π_ι_assoc, tensorHom_comp_whiskerRight,
    ← MonoidalCategory.tensorHom_def'_assoc]

/-- `v ⊗ w ⊗ e ↦ v ⊗ w e = v ⊗ w`. -/
@[reassoc]
private theorem tensor_act_e :
    (ρ_ (K.L ⊗ K.R)).inv ≫ ((K.L ◁ K.ιR) ⊗ₘ (K.e ≫ K.πR)) ≫ (α_ K.L A.X K.R).hom ≫
        K.L ◁ (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR) = 𝟙 (K.L ⊗ K.R) := by
  rw [← id_tensorHom K.L K.ιR, associator_naturality_assoc, id_tensorHom, ← whiskerLeft_comp,
    rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, K.right_act_e,
    whiskerLeft_id]

/-- `v ⊗ w ↦ v w ↦ v w ⊗ e = v ⊗ w` in every quotient of `e A ⊗ A e` that is balanced over
`A`. -/
private theorem tensorIso_hom_inv {Z : C} (p : K.L ⊗ K.R ⟶ Z)
    (hp : (K.ιL ▷ A.X ≫ μ[A.X] ≫ K.πL) ▷ K.R ≫ p =
      ((α_ K.L A.X K.R).hom ≫ K.L ◁ (A.X ◁ K.ιR ≫ μ[A.X] ≫ K.πR)) ≫ p) :
    ((K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π) ≫ (ρ_ K.X).inv ≫ ((K.ι ≫ K.πL) ⊗ₘ (K.e ≫ K.πR)) ≫ p =
      p := by
  simp only [Category.assoc]
  rw [K.tensorIso_hom_tensor_e_assoc, hp]
  simp only [Category.assoc]
  rw [K.tensor_act_e_assoc]

/-- The multiplication `e a ⊗ a' e ↦ e a a' e` is linear over `e A e` on the left. -/
private theorem tensorIso_left_linear :
    (α_ K.X K.L K.R).inv ≫ ((K.ι ⊗ₘ K.ιL) ≫ μ[A.X] ≫ K.πL) ▷ K.R ≫
        (K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π =
      K.X ◁ ((K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π) ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π := by
  rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, K.πL_ιL]
  rw [K.ιL_ιR_mul_π_ι, ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc]
  simp only [comp_whiskerRight, Category.assoc, K.mulLeftElt_whiskerRight_mul_π]
  rw [MonObj.mul_assoc_assoc, associator_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The multiplication `e a ⊗ a' e ↦ e a a' e` is linear over `e A e` on the right. -/
private theorem tensorIso_right_linear :
    (α_ K.L K.R K.X).hom ≫ K.L ◁ ((K.ιR ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.πR) ≫
        (K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π =
      ((K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π) ▷ K.X ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π := by
  rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, K.πR_ιR]
  rw [K.ιL_ιR_mul_π_ι, ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc]
  simp only [whiskerLeft_comp, Category.assoc, K.whiskerLeft_mulRightElt_mul_π]
  rw [MonObj.mul_assoc_assoc, associator_naturality_assoc]

/-- A map is linear on the left as soon as it is so after an epimorphism that stays one after
whiskering. -/
private theorem left_linear_of_epi {W V Y Z N : C} (p : Y ⟶ Z) [Epi (W ◁ p)] (a : W ⊗ Y ⟶ V)
    (b : V ⟶ Y) (actZ : W ⊗ Z ⟶ Z) (actN : W ⊗ N ⟶ N) (d : Z ⟶ N) (h : Y ⟶ N) (hd : p ≫ d = h)
    (hp : W ◁ p ≫ actZ = a ≫ b ≫ p) (hl : a ≫ b ≫ h = W ◁ h ≫ actN) :
    actZ ≫ d = W ◁ d ≫ actN := by
  subst hd
  rw [← cancel_epi (W ◁ p), reassoc_of% hp, hl, whiskerLeft_comp, Category.assoc]

/-- A map is linear on the right as soon as it is so after an epimorphism that stays one after
whiskering. -/
private theorem right_linear_of_epi {W V Y Z N : C} (p : Y ⟶ Z) [Epi (p ▷ W)] (a : Y ⊗ W ⟶ V)
    (b : V ⟶ Y) (actZ : Z ⊗ W ⟶ Z) (actN : N ⊗ W ⟶ N) (d : Z ⟶ N) (h : Y ⟶ N) (hd : p ≫ d = h)
    (hp : p ▷ W ≫ actZ = a ≫ b ≫ p) (hr : a ≫ b ≫ h = h ▷ W ≫ actN) :
    actZ ≫ d = d ▷ W ≫ actN := by
  subst hd
  rw [← cancel_epi (p ▷ W), reassoc_of% hp, hr, comp_whiskerRight, Category.assoc]

end

/-- `e A ⊗_A A e ≅ e A e` as `e A e`-bimodules: `e a ⊗ a' e ↦ e a a' e`, with
inverse `x ↦ x ⊗ e`. -/
theorem nonempty_left_tensor_right_iso :
    Nonempty (K.left.tensorBimod K.right ≅ Bimod.regular K.mon) := by
  let f : Bimod.TensorBimod.X K.left K.right ≅ K.X :=
    { hom := coequalizer.desc ((K.ιL ⊗ₘ K.ιR) ≫ μ[A.X] ≫ K.π) K.tensorIso_balanced
      inv := (ρ_ K.X).inv ≫ ((K.ι ≫ K.πL) ⊗ₘ (K.e ≫ K.πR)) ≫ coequalizer.π _ _
      hom_inv_id := by
        apply coequalizer.hom_ext
        refine (coequalizer.π_desc_assoc _ _ _).trans ?_
        refine Eq.trans ?_ (Category.comp_id _).symm
        exact K.tensorIso_hom_inv _ (coequalizer.condition _ _)
      inv_hom_id := by
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (fun t => _ ≫ t) ((Category.assoc _ _ _).trans
          (congrArg (fun t => _ ≫ t) (coequalizer.π_desc _ _)))).trans ?_
        exact K.tensorIso_inv_hom }
  have : Epi (K.mon.X ◁ coequalizer.π (K.left.actRight ▷ K.right.X)
      ((α_ K.left.X A.X K.right.X).hom ≫ K.left.X ◁ K.right.actLeft)) :=
    inferInstanceAs (Epi ((tensorLeft K.mon.X).map (coequalizer.π _ _)))
  have : Epi (coequalizer.π (K.left.actRight ▷ K.right.X)
      ((α_ K.left.X A.X K.right.X).hom ≫ K.left.X ◁ K.right.actLeft) ▷ K.mon.X) :=
    inferInstanceAs (Epi ((tensorRight K.mon.X).map (coequalizer.π _ _)))
  exact ⟨Bimod.isoOfIso f
    (left_linear_of_epi (coequalizer.π _ _) _ _ _ _ _ _ (coequalizer.π_desc _ _)
      (Bimod.TensorBimod.whiskerLeft_π_actLeft K.left K.right) K.tensorIso_left_linear)
    (right_linear_of_epi (coequalizer.π _ _) _ _ _ _ _ _ (coequalizer.π_desc _ _)
      (Bimod.TensorBimod.π_tensor_id_actRight K.left K.right) K.tensorIso_right_linear)⟩

/-- A retract criterion: the tensor product over `S` of the bimodules `M` and `N` is a retract
of a bimodule `W` when a balanced morphism `j : M ⊗ N ⟶ W` and a morphism `r : W ⟶ M ⊗ N`,
both linear on both sides, are such that `j ≫ r` is the right action of `S` on `M` after a
section `t` of the left action of `S` on `N`. -/
theorem nonempty_retract_tensorBimod_of_section {R S T : Mon C} (M : Bimod R S) (N : Bimod S T)
    (W : Bimod R T) (j : M.X ⊗ N.X ⟶ W.X) (r : W.X ⟶ M.X ⊗ N.X)
    (t : M.X ⊗ N.X ⟶ (M.X ⊗ S.X) ⊗ N.X)
    (hbal : M.actRight ▷ N.X ≫ j = (α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft ≫ j)
    (hjl : (α_ R.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ j = R.X ◁ j ≫ W.actLeft)
    (hjr : (α_ M.X N.X T.X).hom ≫ M.X ◁ N.actRight ≫ j = j ▷ T.X ≫ W.actRight)
    (hrl : W.actLeft ≫ r = R.X ◁ r ≫ (α_ R.X M.X N.X).inv ≫ M.actLeft ▷ N.X)
    (hrr : W.actRight ≫ r = r ▷ T.X ≫ (α_ M.X N.X T.X).hom ≫ M.X ◁ N.actRight)
    (hjt : j ≫ r = t ≫ M.actRight ▷ N.X)
    (ht : t ≫ (α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft = 𝟙 (M.X ⊗ N.X)) :
    Nonempty (Retract (M.tensorBimod N) W) := by
  let f : M.tensorBimod N ⟶ W :=
    { hom := Bimod.tensorDesc M N j hbal
      left_act_hom := by
        rw [← cancel_epi (R.X ◁ Bimod.tensorπ M N), Bimod.whiskerLeft_tensorπ_actLeft_assoc,
          Bimod.tensorπ_tensorDesc, ← whiskerLeft_comp_assoc, Bimod.tensorπ_tensorDesc, hjl]
      right_act_hom := by
        rw [← cancel_epi (Bimod.tensorπ M N ▷ T.X), Bimod.tensorπ_whiskerRight_actRight_assoc,
          Bimod.tensorπ_tensorDesc, ← comp_whiskerRight_assoc, Bimod.tensorπ_tensorDesc, hjr] }
  let g : W ⟶ M.tensorBimod N :=
    { hom := r ≫ Bimod.tensorπ M N
      left_act_hom := by
        rw [whiskerLeft_comp, Category.assoc, Bimod.whiskerLeft_tensorπ_actLeft, reassoc_of% hrl]
      right_act_hom := by
        rw [comp_whiskerRight, Category.assoc, Bimod.tensorπ_whiskerRight_actRight,
          reassoc_of% hrr] }
  refine ⟨{ i := f, r := g, retract := ?_ }⟩
  apply Bimod.hom_ext
  rw [← cancel_epi (Bimod.tensorπ M N)]
  change Bimod.tensorπ M N ≫ Bimod.tensorDesc M N j hbal ≫ r ≫ Bimod.tensorπ M N =
    Bimod.tensorπ M N ≫ 𝟙 _
  rw [Bimod.tensorπ_tensorDesc_assoc, Category.comp_id, reassoc_of% hjt,
    Bimod.tensorπ_condition, reassoc_of% ht]

/-- For a central element `c = ∑ x ⊗ y` of `A ⊗ A` with `∑ e x e y = e`,
the `A`-bimodule `A e ⊗_{e A e} e A` is a retract of `A`: the inclusion is `a e ⊗ e a' ↦ a e a'`
and the retraction is `a ↦ ∑ a x e ⊗ e y`. -/
theorem nonempty_retract_right_tensor_left (c : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hfull : c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] = K.e) :
    Nonempty (Retract (K.right.tensorBimod K.left) (Bimod.regular A)) :=
  nonempty_retract_tensorBimod_of_section K.right K.left (Bimod.regular A)
    (K.ιR ▷ K.L ≫ A.X ◁ K.ιL ≫ μ[A.X])
    (((ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫ K.πR ▷ A.X ≫
      K.R ◁ K.πL)
    (K.R ◁ (K.ιL ≫ (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫
      (α_ K.R A.X A.X).inv ≫ (K.R ◁ K.π) ▷ A.X ≫ (K.R ⊗ K.X) ◁ K.πL)
    K.incl_balanced K.incl_actLeft K.incl_actRight
    (K.retr_actLeft _ (coact_actLeft c))
    (K.retr_actRight _ (BimodCatB.actRight_coactRight c hc (Bimod.regular A)))
    (K.incl_retr _ (coact_actLeft c))
    (K.section_actLeft _ (K.coact_full c hc hfull))

/-- The corner functor `M ↦ e M e = e A ⊗_A M ⊗_A A e` from `A`-bimodules to
`e A e`-bimodules. -/
noncomputable def functor : BimodCatB A ⥤ BimodCatB K.mon := BimodCatB.sandwich K.left K.right

/-- Sandwiching by the corner bimodules is an additive functor. -/
instance functor_additive [Preadditive C] [MonoidalPreadditive C] : K.functor.Additive :=
  BimodCatB.sandwich_additive K.left K.right

/-- The corner functor sends the unit bimodule to the unit bimodule. -/
theorem nonempty_functor_unit_iso :
    Nonempty (K.functor.obj (𝟙_ (BimodCatB A)) ≅ 𝟙_ (BimodCatB K.mon)) := by
  obtain ⟨φ⟩ := K.nonempty_left_tensor_right_iso
  exact BimodCatB.nonempty_sandwich_unit_iso K.left K.right φ

/-- The tensor product of two values of the corner functor is a retract of its value at the
tensor product. -/
theorem nonempty_retract_functor_tensor (c : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hfull : c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] = K.e)
    (M N : BimodCatB A) :
    Nonempty (Retract (K.functor.obj M ⊗ K.functor.obj N) (K.functor.obj (M ⊗ N))) := by
  obtain ⟨ψ⟩ := K.nonempty_retract_right_tensor_left c hc hfull
  exact BimodCatB.nonempty_retract_sandwich_tensor K.left K.right ψ M N

/-- Every bimodule over the corner algebra is a value of the corner functor. -/
theorem exists_functor_iso (Z : BimodCatB K.mon) :
    ∃ M : BimodCatB A, Nonempty (Z ≅ K.functor.obj M) := by
  obtain ⟨φ⟩ := K.nonempty_left_tensor_right_iso
  exact BimodCatB.exists_sandwich_iso K.left K.right φ Z

end Tensor

/-- `(e x e) y` and `x (e y)` have the same projection. -/
private theorem mulLeftElt_mulRightElt_whiskerRight_mul_π :
    (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] ≫ K.π =
      A.X ◁ mulLeftElt A K.e ≫ μ[A.X] ≫ K.π := by
  calc (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] ≫ K.π
      = mulLeftElt A K.e ▷ A.X ≫ (mulRightElt A K.e ▷ A.X ≫ μ[A.X]) ≫ K.π := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = (mulLeftElt A K.e ▷ A.X ≫ A.X ◁ mulLeftElt A K.e) ≫ μ[A.X] ≫ K.π := by
        rw [mulRightElt_whiskerRight_mul]; simp only [Category.assoc]
    _ = A.X ◁ mulLeftElt A K.e ≫ (mulLeftElt A K.e ▷ A.X ≫ μ[A.X]) ≫ K.π := by
        rw [← whisker_exchange]; simp only [Category.assoc]
    _ = A.X ◁ mulLeftElt A K.e ≫ μ[A.X] ≫ mulLeftElt A K.e ≫ K.π := by
        rw [mulLeftElt_whiskerRight_mul]; simp only [Category.assoc]
    _ = A.X ◁ mulLeftElt A K.e ≫ μ[A.X] ≫ K.π := by
        rw [K.mulLeftElt_π]

/-- `x (e y e)` and `(x e) y` have the same projection. -/
private theorem whiskerLeft_mulLeftElt_mulRightElt_mul_π :
    A.X ◁ (mulLeftElt A K.e ≫ mulRightElt A K.e) ≫ μ[A.X] ≫ K.π =
      mulRightElt A K.e ▷ A.X ≫ μ[A.X] ≫ K.π := by
  calc A.X ◁ (mulLeftElt A K.e ≫ mulRightElt A K.e) ≫ μ[A.X] ≫ K.π
      = A.X ◁ mulLeftElt A K.e ≫ (A.X ◁ mulRightElt A K.e ≫ μ[A.X]) ≫ K.π := by
        simp only [whiskerLeft_comp, Category.assoc]
    _ = A.X ◁ mulLeftElt A K.e ≫ μ[A.X] ≫ mulRightElt A K.e ≫ K.π := by
        rw [whiskerLeft_mulRightElt_mul]; simp only [Category.assoc]
    _ = (A.X ◁ mulLeftElt A K.e ≫ μ[A.X]) ≫ K.π := by
        rw [K.mulRightElt_π]; simp only [Category.assoc]
    _ = mulRightElt A K.e ▷ A.X ≫ μ[A.X] ≫ K.π := by
        rw [← mulRightElt_whiskerRight_mul]; simp only [Category.assoc]

/-- `π (e x e · a) = π (x a)` for `a` in the corner. -/
private theorem π_whiskerRight_mul_π :
    K.π ▷ K.X ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π = A.X ◁ K.ι ≫ μ[A.X] ≫ K.π := by
  calc K.π ▷ K.X ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π
      = ((K.π ≫ K.ι) ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = A.X ◁ K.ι ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] ≫ K.π := by
        rw [K.π_ι, tensorHom_def', Category.assoc]
    _ = A.X ◁ (K.ι ≫ mulLeftElt A K.e) ≫ μ[A.X] ≫ K.π := by
        rw [K.mulLeftElt_mulRightElt_whiskerRight_mul_π]
        simp only [whiskerLeft_comp, Category.assoc]
    _ = A.X ◁ K.ι ≫ μ[A.X] ≫ K.π := by
        rw [K.ι_mulLeftElt]

/-- `π (a · e x e) = π (a x)` for `a` in the corner. -/
private theorem whiskerLeft_π_mul_π :
    K.X ◁ K.π ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π = K.ι ▷ A.X ≫ μ[A.X] ≫ K.π := by
  calc K.X ◁ K.π ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π
      = (K.ι ⊗ₘ (K.π ≫ K.ι)) ≫ μ[A.X] ≫ K.π := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = K.ι ▷ A.X ≫ A.X ◁ (mulLeftElt A K.e ≫ mulRightElt A K.e) ≫ μ[A.X] ≫ K.π := by
        rw [K.π_ι, MonoidalCategory.tensorHom_def, Category.assoc]
    _ = (K.ι ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] ≫ K.π := by
        rw [K.whiskerLeft_mulLeftElt_mulRightElt_mul_π]
        simp only [comp_whiskerRight, Category.assoc]
    _ = K.ι ▷ A.X ≫ μ[A.X] ≫ K.π := by
        rw [K.ι_mulRightElt]

/-- `∑ π x ⊗ π (e y e · a) = ∑ π x ⊗ π (y a)` for `a` in the corner, before summing. -/
private theorem copairing_central_left :
    (K.π ⊗ₘ K.π) ▷ K.X ≫ (α_ K.X K.X K.X).hom ≫ K.X ◁ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) =
      (A.X ⊗ A.X) ◁ K.ι ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ (K.π ⊗ₘ K.π) := by
  calc (K.π ⊗ₘ K.π) ▷ K.X ≫ (α_ K.X K.X K.X).hom ≫ K.X ◁ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π)
      = (α_ A.X A.X K.X).hom ≫ (K.π ⊗ₘ (K.π ▷ K.X ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π)) := by
        rw [← tensorHom_id, associator_naturality_assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id]
    _ = (α_ A.X A.X K.X).hom ≫ (K.π ⊗ₘ (A.X ◁ K.ι ≫ μ[A.X] ≫ K.π)) := by
        rw [K.π_whiskerRight_mul_π]
    _ = (α_ A.X A.X K.X).hom ≫ (𝟙 A.X ⊗ₘ A.X ◁ K.ι) ≫ (𝟙 A.X ⊗ₘ μ[A.X]) ≫ (K.π ⊗ₘ K.π) := by
        simp only [tensorHom_comp_tensorHom, Category.id_comp]
    _ = (A.X ⊗ A.X) ◁ K.ι ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ (K.π ⊗ₘ K.π) := by
        simp

/-- `∑ π (a · e x e) ⊗ π y = ∑ π (a x) ⊗ π y` for `a` in the corner, before summing. -/
private theorem copairing_central_right :
    K.X ◁ (K.π ⊗ₘ K.π) ≫ (α_ K.X K.X K.X).inv ≫ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ▷ K.X =
      K.ι ▷ (A.X ⊗ A.X) ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X ≫ (K.π ⊗ₘ K.π) := by
  calc K.X ◁ (K.π ⊗ₘ K.π) ≫ (α_ K.X K.X K.X).inv ≫ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ▷ K.X
      = (α_ K.X A.X A.X).inv ≫ ((K.X ◁ K.π ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ⊗ₘ K.π) := by
        rw [← id_tensorHom, associator_inv_naturality_assoc, ← tensorHom_id,
          tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
    _ = (α_ K.X A.X A.X).inv ≫ ((K.ι ▷ A.X ≫ μ[A.X] ≫ K.π) ⊗ₘ K.π) := by
        rw [K.whiskerLeft_π_mul_π]
    _ = (α_ K.X A.X A.X).inv ≫ (K.ι ▷ A.X ⊗ₘ 𝟙 A.X) ≫ (μ[A.X] ⊗ₘ 𝟙 A.X) ≫ (K.π ⊗ₘ K.π) := by
        simp only [tensorHom_comp_tensorHom, Category.id_comp]
    _ = K.ι ▷ (A.X ⊗ A.X) ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X ≫ (K.π ⊗ₘ K.π) := by
        simp

/-- The element `∑ π x ⊗ π y` of the corner is central and normalised, in terms of the
product `π (ι a · ι b)` and the unit `π e` of the corner. -/
private theorem copairing_central_and_normalised (c : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hfull : c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] = K.e) :
    (λ_ K.X).inv ≫ (c ≫ (K.π ⊗ₘ K.π)) ▷ K.X ≫ (α_ K.X K.X K.X).hom ≫
        K.X ◁ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) =
      (ρ_ K.X).inv ≫ K.X ◁ (c ≫ (K.π ⊗ₘ K.π)) ≫ (α_ K.X K.X K.X).inv ≫
        ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ▷ K.X ∧
    (c ≫ (K.π ⊗ₘ K.π)) ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π = K.e ≫ K.π := by
  refine ⟨?_, ?_⟩
  · have hL : (λ_ K.X).inv ≫ (c ≫ (K.π ⊗ₘ K.π)) ▷ K.X ≫ (α_ K.X K.X K.X).hom ≫
        K.X ◁ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) =
        K.ι ≫ ((λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
          (K.π ⊗ₘ K.π) := by
      calc (λ_ K.X).inv ≫ (c ≫ (K.π ⊗ₘ K.π)) ▷ K.X ≫ (α_ K.X K.X K.X).hom ≫
            K.X ◁ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π)
          = (λ_ K.X).inv ≫ c ▷ K.X ≫ ((K.π ⊗ₘ K.π) ▷ K.X ≫ (α_ K.X K.X K.X).hom ≫
              K.X ◁ ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π)) := by
            simp only [comp_whiskerRight, Category.assoc]
        _ = (λ_ K.X).inv ≫ (c ▷ K.X ≫ (A.X ⊗ A.X) ◁ K.ι) ≫ (α_ A.X A.X A.X).hom ≫
              A.X ◁ μ[A.X] ≫ (K.π ⊗ₘ K.π) := by
            rw [K.copairing_central_left]; simp only [Category.assoc]
        _ = (λ_ K.X).inv ≫ (𝟙_ C ◁ K.ι ≫ c ▷ A.X) ≫ (α_ A.X A.X A.X).hom ≫
              A.X ◁ μ[A.X] ≫ (K.π ⊗ₘ K.π) := by
            rw [whisker_exchange]
        _ = K.ι ≫ ((λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
              (K.π ⊗ₘ K.π) := by
            simp
    have hR : (ρ_ K.X).inv ≫ K.X ◁ (c ≫ (K.π ⊗ₘ K.π)) ≫ (α_ K.X K.X K.X).inv ≫
        ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ▷ K.X =
        K.ι ≫ ((ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫
          (K.π ⊗ₘ K.π) := by
      calc (ρ_ K.X).inv ≫ K.X ◁ (c ≫ (K.π ⊗ₘ K.π)) ≫ (α_ K.X K.X K.X).inv ≫
            ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ▷ K.X
          = (ρ_ K.X).inv ≫ K.X ◁ c ≫ (K.X ◁ (K.π ⊗ₘ K.π) ≫ (α_ K.X K.X K.X).inv ≫
              ((K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π) ▷ K.X) := by
            simp only [whiskerLeft_comp, Category.assoc]
        _ = (ρ_ K.X).inv ≫ (K.X ◁ c ≫ K.ι ▷ (A.X ⊗ A.X)) ≫ (α_ A.X A.X A.X).inv ≫
              μ[A.X] ▷ A.X ≫ (K.π ⊗ₘ K.π) := by
            rw [K.copairing_central_right]; simp only [Category.assoc]
        _ = (ρ_ K.X).inv ≫ (K.ι ▷ 𝟙_ C ≫ A.X ◁ c) ≫ (α_ A.X A.X A.X).inv ≫
              μ[A.X] ▷ A.X ≫ (K.π ⊗ₘ K.π) := by
            rw [whisker_exchange]
        _ = K.ι ≫ ((ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫
              (K.π ⊗ₘ K.π) := by
            simp
    exact hL.trans ((congrArg (fun f => K.ι ≫ f ≫ (K.π ⊗ₘ K.π)) hc).trans hR.symm)
  · calc (c ≫ (K.π ⊗ₘ K.π)) ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π
        = c ≫ ((K.π ≫ K.ι) ⊗ₘ (K.π ≫ K.ι)) ≫ μ[A.X] ≫ K.π := by
          simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
      _ = c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫
            A.X ◁ (mulLeftElt A K.e ≫ mulRightElt A K.e) ≫ μ[A.X] ≫ K.π := by
          rw [K.π_ι, MonoidalCategory.tensorHom_def]; simp only [Category.assoc]
      _ = c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫
            μ[A.X] ≫ K.π := by
          rw [K.whiskerLeft_mulLeftElt_mulRightElt_mul_π]
          simp only [comp_whiskerRight, Category.assoc]
      _ = (c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X]) ≫ K.π := by
          rw [K.mulRightElt_idem]; simp only [Category.assoc]
      _ = K.e ≫ K.π := by rw [hfull]

/-- For a central element `c = ∑ x ⊗ y` of `A ⊗ A` with `∑ e x e y = e`, the
corner algebra has a central normalised copairing, `∑ e x e ⊗ e y e`. -/
theorem exists_copairing (c : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hfull : c ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ▷ A.X ≫ μ[A.X] = K.e) :
    ∃ b : 𝟙_ C ⟶ K.mon.X ⊗ K.mon.X,
      (λ_ K.mon.X).inv ≫ b ▷ K.mon.X ≫ (α_ K.mon.X K.mon.X K.mon.X).hom ≫
          K.mon.X ◁ μ[K.mon.X] =
        (ρ_ K.mon.X).inv ≫ K.mon.X ◁ b ≫ (α_ K.mon.X K.mon.X K.mon.X).inv ≫
          μ[K.mon.X] ▷ K.mon.X ∧
      b ≫ μ[K.mon.X] = η[K.mon.X] := by
  exact ⟨c ≫ (K.π ⊗ₘ K.π), K.copairing_central_and_normalised c hc hfull⟩

/-- The left action of an endomorphism `p` of the unit object on objects is natural. -/
private theorem leftAct_naturality (p : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    ((λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ f = f ≫ (λ_ Y).inv ≫ p ▷ Y ≫ (λ_ Y).hom := by
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- The right action of an endomorphism `p` of the unit object on objects is natural. -/
private theorem rightAct_naturality (p : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    ((ρ_ X).inv ≫ X ◁ p ≫ (ρ_ X).hom) ≫ f = f ≫ (ρ_ Y).inv ≫ Y ◁ p ≫ (ρ_ Y).hom := by
  rw [Category.assoc, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- If `p ≫ e = e`, the left action of `p` is absorbed by left multiplication by `e`. -/
private theorem leftAct_mulLeftElt (A : Mon C) (e : 𝟙_ C ⟶ A.X) (p : 𝟙_ C ⟶ 𝟙_ C)
    (hp : p ≫ e = e) :
    ((λ_ A.X).inv ≫ p ▷ A.X ≫ (λ_ A.X).hom) ≫ mulLeftElt A e = mulLeftElt A e := by
  simp only [mulLeftElt, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hp]

/-- If `p ≫ e = e`, the right action of `p` is absorbed by right multiplication by `e`. -/
private theorem rightAct_mulRightElt (A : Mon C) (e : 𝟙_ C ⟶ A.X) (p : 𝟙_ C ⟶ 𝟙_ C)
    (hp : p ≫ e = e) :
    ((ρ_ A.X).inv ≫ A.X ◁ p ≫ (ρ_ A.X).hom) ≫ mulRightElt A e = mulRightElt A e := by
  simp only [mulRightElt, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, hp]

/-- If every `e x e` is a scalar multiple of `e`, every element of the corner
algebra is a scalar multiple of its unit. -/
theorem exists_eq_smul_one (k : Type w) [Semiring k] [Preadditive C] [Linear k C]
    (hprim : ∀ x : 𝟙_ C ⟶ A.X, ∃ t : k, x ≫ mulLeftElt A K.e ≫ mulRightElt A K.e = t • K.e)
    (y : 𝟙_ C ⟶ K.mon.X) : ∃ t : k, y = t • η[K.mon.X] := by
  revert y
  change ∀ y : 𝟙_ C ⟶ K.X, ∃ t : k, y = t • (K.e ≫ K.π)
  intro y
  obtain ⟨t, ht⟩ := hprim (y ≫ K.ι)
  refine ⟨t, ?_⟩
  rw [Category.assoc, K.ι_mulLeftElt_mulRightElt] at ht
  have h : (y ≫ K.ι) ≫ K.π = y := by
    rw [Category.assoc, K.ι_π, Category.comp_id]
  rw [← h, ht, Linear.smul_comp]

/-- The unit of the corner algebra of a non-zero idempotent is not zero. -/
theorem one_ne_zero [Preadditive C] (he : K.e ≠ 0) : η[K.mon.X] ≠ 0 := by
  intro h
  apply he
  have h0 : K.e ≫ K.π = 0 := h
  have h1 : (K.e ≫ K.π) ≫ K.ι = 0 := by rw [h0, zero_comp]
  rw [Category.assoc, K.π_ι, ← Category.assoc, comp_mulLeftElt, K.idem, comp_mulRightElt,
    K.idem] at h1
  exact h1

/-- If an endomorphism `p` of the unit object fixes `e` (`p ≫ e = e`), the
corner algebra lies in the component of `p` on both sides. -/
theorem mon_mem_componentSubcategory (p : 𝟙_ C ⟶ 𝟙_ C) (hp : p ≫ K.e = K.e) :
    componentSubcategory p p K.mon.X := by
  have hl : (λ_ K.X).inv ≫ p ▷ K.X ≫ (λ_ K.X).hom = 𝟙 K.X := by
    have h0 : (mulLeftElt A K.e ≫ mulRightElt A K.e) ≫
        (λ_ A.X).inv ≫ p ▷ A.X ≫ (λ_ A.X).hom = mulLeftElt A K.e ≫ mulRightElt A K.e := by
      rw [← leftAct_naturality, ← Category.assoc _ (mulLeftElt A K.e) (mulRightElt A K.e),
        leftAct_mulLeftElt A K.e p hp]
    have h1 : K.ι ≫ (λ_ A.X).inv ≫ p ▷ A.X ≫ (λ_ A.X).hom = K.ι :=
      calc K.ι ≫ (λ_ A.X).inv ≫ p ▷ A.X ≫ (λ_ A.X).hom
          = (K.ι ≫ mulLeftElt A K.e ≫ mulRightElt A K.e) ≫
              (λ_ A.X).inv ≫ p ▷ A.X ≫ (λ_ A.X).hom := by rw [K.ι_mulLeftElt_mulRightElt]
        _ = K.ι ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ≫
              (λ_ A.X).inv ≫ p ▷ A.X ≫ (λ_ A.X).hom := by simp only [Category.assoc]
        _ = K.ι := by rw [h0, K.ι_mulLeftElt_mulRightElt]
    calc (λ_ K.X).inv ≫ p ▷ K.X ≫ (λ_ K.X).hom
        = ((λ_ K.X).inv ≫ p ▷ K.X ≫ (λ_ K.X).hom) ≫ K.ι ≫ K.π := by
          rw [K.ι_π, Category.comp_id]
      _ = (((λ_ K.X).inv ≫ p ▷ K.X ≫ (λ_ K.X).hom) ≫ K.ι) ≫ K.π :=
          (Category.assoc _ _ _).symm
      _ = 𝟙 K.X := by rw [leftAct_naturality, h1, K.ι_π]
  have hr : (ρ_ K.X).inv ≫ K.X ◁ p ≫ (ρ_ K.X).hom = 𝟙 K.X := by
    have h0 : (mulLeftElt A K.e ≫ mulRightElt A K.e) ≫
        (ρ_ A.X).inv ≫ A.X ◁ p ≫ (ρ_ A.X).hom = mulLeftElt A K.e ≫ mulRightElt A K.e := by
      rw [Category.assoc, ← rightAct_naturality, rightAct_mulRightElt A K.e p hp]
    have h1 : K.ι ≫ (ρ_ A.X).inv ≫ A.X ◁ p ≫ (ρ_ A.X).hom = K.ι :=
      calc K.ι ≫ (ρ_ A.X).inv ≫ A.X ◁ p ≫ (ρ_ A.X).hom
          = (K.ι ≫ mulLeftElt A K.e ≫ mulRightElt A K.e) ≫
              (ρ_ A.X).inv ≫ A.X ◁ p ≫ (ρ_ A.X).hom := by rw [K.ι_mulLeftElt_mulRightElt]
        _ = K.ι ≫ (mulLeftElt A K.e ≫ mulRightElt A K.e) ≫
              (ρ_ A.X).inv ≫ A.X ◁ p ≫ (ρ_ A.X).hom := by simp only [Category.assoc]
        _ = K.ι := by rw [h0, K.ι_mulLeftElt_mulRightElt]
    calc (ρ_ K.X).inv ≫ K.X ◁ p ≫ (ρ_ K.X).hom
        = ((ρ_ K.X).inv ≫ K.X ◁ p ≫ (ρ_ K.X).hom) ≫ K.ι ≫ K.π := by
          rw [K.ι_π, Category.comp_id]
      _ = (((ρ_ K.X).inv ≫ K.X ◁ p ≫ (ρ_ K.X).hom) ≫ K.ι) ≫ K.π :=
          (Category.assoc _ _ _).symm
      _ = 𝟙 K.X := by rw [rightAct_naturality, h1, K.ι_π]
  constructor
  · change p ▷ K.X = 𝟙 (𝟙_ C ⊗ K.X)
    have := congrArg (fun f => (λ_ K.X).hom ≫ f ≫ (λ_ K.X).inv) hl
    simpa using this
  · change K.X ◁ p = 𝟙 (K.X ⊗ 𝟙_ C)
    have := congrArg (fun f => (ρ_ K.X).hom ≫ f ≫ (ρ_ K.X).inv) hr
    simpa using this

end Corner

end TensorCat
