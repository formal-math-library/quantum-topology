import Canon.CategoryTheory.Monoidal.Center.Induction
import Mathlib.Algebra.Group.PUnit

namespace CategoryTheory.ExtendCentralAction

universe v u w₁ w₂

variable {C : Type u} [Category.{v} C] {A : Type w₁} {Z : Type w₂} [CommGroup A] [CommGroup Z]

/-- Composing the actions of `x` and `y` on `d` is the action of `y * x`. -/
private lemma app_comp_app (α : A →* End (𝟭 C)) (x y : A) (d : C) :
    (α x).app d ≫ (α y).app d = (α (y * x)).app d := by
  rw [map_mul, End.mul_def, NatTrans.comp_app]

/-- `f ≫ α(b) = (f ≫ α(a)) ≫ α(a⁻¹ b)`. -/
private lemma comp_app_eq (α : A →* End (𝟭 C)) {c d : C} (f : c ⟶ d) (a b : A) :
    f ≫ (α b).app d = (f ≫ (α a).app d) ≫ (α (a⁻¹ * b)).app d := by
  rw [Category.assoc, app_comp_app, mul_comm a⁻¹ b, inv_mul_cancel_right]

/-- The natural functor `C → C ⊗_A Z` is an `A`-functor: the action of `a ∈ A` on `c` goes to the
action of `φ a ∈ Z` on `c` in `C ⊗_A Z`. Catalogue:
rt-con-induced-z-category-c-tensor-z-universal-property. -/
theorem incl_map_app (α : A →* End (𝟭 C)) (φ : A →* Z) (a : A) (c : C) :
    (incl α φ).map ((α a).app c) = (action α φ (φ a)).app ((incl α φ).obj c) :=
  (Quot.sound ⟨a, Prod.ext (Category.id_comp _).symm (inv_mul_cancel _).symm⟩).symm

/-- Inducing along `φ = id : A → A` gives back `C`: the natural functor `C → C ⊗_A A` is
bijective on every morphism set. Catalogue:
rt-con-induced-z-category-c-tensor-z-universal-property. -/
theorem incl_map_bijective_id (α : A →* End (𝟭 C)) (c d : C) :
    Function.Bijective
      ((incl α (MonoidHom.id A)).map : (c ⟶ d) → ((incl α _).obj c ⟶ (incl α _).obj d)) := by
  let back : ((incl α (MonoidHom.id A)).obj c ⟶ (incl α _).obj d) → (c ⟶ d) :=
    Quot.lift (fun p => p.1 ≫ (α p.2).app d) (by
      rintro p q ⟨a, rfl⟩
      exact comp_app_eq α p.1 a p.2)
  have key (f : c ⟶ d) : back ((incl α _).map f) = f := by
    show f ≫ (α 1).app d = f
    rw [map_one, End.one_def, NatTrans.id_app]
    exact Category.comp_id f
  constructor
  · intro f g h
    rw [← key f, ← key g, h]
  · rintro ⟨p⟩
    refine ⟨p.1 ≫ (α p.2).app d, (Quot.sound ⟨p.2, Prod.ext rfl
      (by simp only [MonoidHom.id_apply, inv_mul_cancel])⟩).symm⟩

/-- For trivial `A` (so `Mor = Mor_C × Z`), the induced `Z`-structure is faithful: `z` acts as the
identity on an object only for `z = 1`. Catalogue:
rt-con-induced-z-category-c-tensor-z-universal-property. -/
theorem action_app_eq_id_of_trivial (α : PUnit.{w₁ + 1} →* End (𝟭 C))
    (φ : PUnit.{w₁ + 1} →* Z) (c : ExtendCentralAction α φ) (z : Z)
    (h : (action α φ z).app c = 𝟙 c) : z = 1 := by
  let snd : (c ⟶ c) → Z :=
    Quot.lift (fun p => p.2) (by
      rintro p q ⟨a, rfl⟩
      show p.2 = (φ a)⁻¹ * p.2
      rw [Subsingleton.elim a 1, map_one, inv_one, one_mul])
  exact congrArg snd h

end CategoryTheory.ExtendCentralAction
