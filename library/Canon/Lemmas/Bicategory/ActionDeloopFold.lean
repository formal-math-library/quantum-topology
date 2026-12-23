import Canon.CategoryTheory.Bicategory.Semistrict.Fold
import Canon.Lemmas.Bicategory.ActionDeloopPlanar
import Mathlib.Tactic.Abel

/-!
# Folds and mates in the delooping of an action

In the semistrict monoidal 2-category `ActionDeloop.monoidal D` the composites of folds that
enter the definition of a pivotal structure are computed on elements: a 1-morphism by a sum in
`A` and a 2-morphism by a product in `K`.

## Main definitions and results

* `ActionDeloop.inv`, `ActionDeloop.coevHom`, `ActionDeloop.evHom`: for a group `Q`, the object
  of the inverse of the element of an object, and the 1-morphisms with a given element between
  the unit object and the tensor products of an object with its inverse.
* `ActionDeloop.cuspCOfUnit`, `ActionDeloop.cuspDOfUnit`: the 2-isomorphisms with a given
  element between the snakes of these 1-morphisms and identities.
* `ActionDeloop.snake_elt`, `ActionDeloop.dualSnake_elt`, `ActionDeloop.rightMate_elt`,
  `ActionDeloop.leftMate_elt`, `ActionDeloop.rightMateMap_elt`: the elements of the snakes and
  of the mates.
-/

open CategoryTheory Bicategory

namespace ActionDeloop

open SemistrictMonoidal

section Monoid

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Monoid Q] (D : TensorData Q A K)
  (d : Obj Q A K → Obj Q A K)
  (i : ∀ x : Obj Q A K, (monoidal D).tensorUnit ⟶ (monoidal D).tensorObj (d x) x)
  (e : ∀ x : Obj Q A K, (monoidal D).tensorObj x (d x) ⟶ (monoidal D).tensorUnit)

/-- The element of the snake `(e_x ⊠ x) ∘ (x ⊠ i_x)`. -/
@[simp]
theorem snake_elt (x : Obj Q A K) :
    Hom.elt (snake (monoidal D) d i e x) = D.act x.as (Hom.elt (i x)) + Hom.elt (e x) := by
  simp [snake]

/-- The element of the snake `(x# ⊠ e_x) ∘ (i_x ⊠ x#)`. -/
@[simp]
theorem dualSnake_elt (x : Obj Q A K) :
    Hom.elt (dualSnake (monoidal D) d i e x) =
      Hom.elt (i x) + D.act (d x).as (Hom.elt (e x)) := by
  simp [dualSnake]

/-- The element of the right mate of a 1-morphism. -/
@[simp]
theorem rightMate_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom.elt (rightMate (monoidal D) d i e f) =
      Hom.elt (i x) + (D.act (d x).as (Hom.elt f) + D.act (d x).as (Hom.elt (e y))) := by
  simp [rightMate]

/-- The element of the right mate of a 2-morphism. -/
@[simp]
theorem rightMateMap_elt {x y : Obj Q A K} {g h : x ⟶ y} (α : g ⟶ h) :
    Hom₂.elt (rightMateMap (monoidal D) d i e α) = D.twist (d y).as (Hom₂.elt α) :=
  rfl

/-- The element of the left mate of a 1-morphism. -/
@[simp]
theorem leftMate_elt (dd : ∀ x, d (d x) = x) {x y : Obj Q A K} (f : x ⟶ y) :
    Hom.elt (leftMate (monoidal D) d i e dd f) =
      D.act (d y).as (Hom.elt (i (d x))) + (D.act (d y).as (Hom.elt f) + Hom.elt (e (d y))) := by
  simp [leftMate]

end Monoid

section Group

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Group Q] (D : TensorData Q A K)

/-- The object of the inverse of the element of an object. -/
def inv (x : Obj Q A K) : Obj Q A K :=
  ⟨x.as⁻¹⟩

omit [AddCommGroup A] [CommMonoid K] in
/-- The element of `inv x` is the inverse of the element of `x`. -/
@[simp]
theorem inv_as (x : Obj Q A K) : (inv x).as = x.as⁻¹ :=
  rfl

/-- The 1-morphism with the element `a` from the unit object to `x⁻¹ ⊠ x`. -/
def coevHom (x : Obj Q A K) (a : A) : (monoidal D).tensorUnit ⟶ (monoidal D).tensorObj (inv x) x :=
  Hom.mk a (inv_mul_cancel x.as).symm

/-- The 1-morphism with the element `a` from `x ⊠ x⁻¹` to the unit object. -/
def evHom (x : Obj Q A K) (a : A) : (monoidal D).tensorObj x (inv x) ⟶ (monoidal D).tensorUnit :=
  Hom.mk a (mul_inv_cancel x.as)

/-- The element of `coevHom D x a` is `a`. -/
@[simp]
theorem coevHom_elt (x : Obj Q A K) (a : A) : Hom.elt (coevHom D x a) = a :=
  rfl

/-- The element of `evHom D x a` is `a`. -/
@[simp]
theorem evHom_elt (x : Obj Q A K) (a : A) : Hom.elt (evHom D x a) = a :=
  rfl

/-- The folds with the elements `0` satisfy the condition for the existence of cusps. -/
theorem act_zero_add_zero {Q : Type} [Monoid Q] (D : TensorData Q A K) (x : Q) :
    D.act x 0 + 0 = 0 := by
  rw [map_zero, add_zero]

variable (i e : Q → A) (hs : ∀ x, D.act x (i x) + e x = 0)

/-- The 2-isomorphism with the element `k` from the snake `(e_x ⊠ x) ∘ (x ⊠ i_x)` of the folds
with the elements `i x` and `e x` to the identity of `x`. -/
def cuspCOfUnit (x : Obj Q A K) (k : Kˣ) :
    snake (monoidal D) inv (fun x => coevHom D x (i x.as)) (fun x => evHom D x (e x.as)) x ≅ 𝟙 x :=
  isoOfUnit k (by rw [snake_elt, coevHom_elt, evHom_elt, id_elt₁]; exact hs x.as)

/-- The 2-isomorphism with the element `k` from the identity of `x⁻¹` to the snake
`(x⁻¹ ⊠ e_x) ∘ (i_x ⊠ x⁻¹)` of the folds with the elements `i x` and `e x`. -/
def cuspDOfUnit (x : Obj Q A K) (k : Kˣ) :
    𝟙 (inv x) ≅
      dualSnake (monoidal D) inv (fun x => coevHom D x (i x.as)) (fun x => evHom D x (e x.as)) x :=
  isoOfUnit k (by
    rw [dualSnake_elt, coevHom_elt, evHom_elt, id_elt₁, inv_as, ← D.act_inv_act x.as (i x.as),
      ← map_add, hs x.as, map_zero])

/-- The forward 2-morphism of `cuspCOfUnit D i e hs x k` has the element `k`. -/
@[simp]
theorem cuspCOfUnit_hom_elt (x : Obj Q A K) (k : Kˣ) :
    Hom₂.elt (cuspCOfUnit D i e hs x k).hom = k :=
  rfl

/-- The inverse 2-morphism of `cuspCOfUnit D i e hs x k` has the element `k⁻¹`. -/
@[simp]
theorem cuspCOfUnit_inv_elt (x : Obj Q A K) (k : Kˣ) :
    Hom₂.elt (cuspCOfUnit D i e hs x k).inv = (k⁻¹ : Kˣ) :=
  rfl

/-- The forward 2-morphism of `cuspDOfUnit D i e hs x k` has the element `k`. -/
@[simp]
theorem cuspDOfUnit_hom_elt (x : Obj Q A K) (k : Kˣ) :
    Hom₂.elt (cuspDOfUnit D i e hs x k).hom = k :=
  rfl

/-- The inverse 2-morphism of `cuspDOfUnit D i e hs x k` has the element `k⁻¹`. -/
@[simp]
theorem cuspDOfUnit_inv_elt (x : Obj Q A K) (k : Kˣ) :
    Hom₂.elt (cuspDOfUnit D i e hs x k).inv = (k⁻¹ : Kˣ) :=
  rfl

end Group

end ActionDeloop
