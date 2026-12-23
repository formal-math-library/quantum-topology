/-
Words of morphisms of a category, with composition as multiplication.
-/
import Canon.CategoryTheory.Linear.ComposeTensor
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Words of morphisms

The morphisms of a category, with an adjoined one and an adjoined zero, form a monoid in which
two morphisms that do not compose have product zero.  Composites of chains become products of
lists, so that regrouping a chain is associativity.
-/

noncomputable section

namespace CategoryTheory

open Classical

variable {C : Type*} [Category C]

/-- A morphism, or one of the adjoined elements one and zero. -/
inductive ArrowWord (C : Type*) [Category C]
  | one
  | zero
  | of (f : Arrow C)

namespace ArrowWord

/-- The product: composition where defined, zero elsewhere, with one as unit. -/
def mul : ArrowWord C → ArrowWord C → ArrowWord C
  | one, w => w
  | w, one => w
  | zero, _ => zero
  | _, zero => zero
  | of f, of g => if h : f.right = g.left then of (Arrow.mk (f.hom ≫ eqToHom h ≫ g.hom)) else zero

theorem zero_mul' (w : ArrowWord C) : mul zero w = zero := by cases w <;> rfl

theorem mul_zero' (w : ArrowWord C) : mul w zero = zero := by cases w <;> rfl

theorem mul_one' (w : ArrowWord C) : mul w one = w := by cases w <;> rfl

instance : Monoid (ArrowWord C) where
  mul := mul
  one := one
  one_mul w := by cases w <;> rfl
  mul_one w := by cases w <;> rfl
  mul_assoc a b c := by
    show mul (mul a b) c = mul a (mul b c)
    match a, b, c with
    | one, _, _ => cases b <;> cases c <;> rfl
    | zero, _, _ => simp [zero_mul']
    | of f, one, _ => rfl
    | of f, zero, _ => simp [zero_mul', mul_zero']
    | of f, of g, one => simp [mul_one']
    | of f, of g, zero => simp [mul_zero']
    | of f, of g, of h =>
      by_cases hfg : f.right = g.left <;> by_cases hgh : g.right = h.left <;>
        simp [mul, hfg, hgh]

/-- The word of one morphism. -/
def mk {X Y : C} (f : X ⟶ Y) : ArrowWord C := of (Arrow.mk f)

/-- Words of composable morphisms multiply by composition. -/
theorem mk_mul_mk {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : mk f * mk g = mk (f ≫ g) := by
  show mul (of (Arrow.mk f)) (of (Arrow.mk g)) = _
  simp [mul, mk]

/-- Transporting along equalities of objects does not change the word. -/
@[simp]
theorem mk_eqToHom_comp_comp {X X' Y Y' : C} (h : X' = X) (f : X ⟶ Y) (h' : Y = Y') :
    mk (eqToHom h ≫ f ≫ eqToHom h') = mk f := by
  subst h h'; simp

@[simp]
theorem mk_eqToHom_comp {X X' Y : C} (h : X' = X) (f : X ⟶ Y) : mk (eqToHom h ≫ f) = mk f := by
  subst h; simp

@[simp]
theorem mk_comp_eqToHom {X Y Y' : C} (f : X ⟶ Y) (h : Y = Y') : mk (f ≫ eqToHom h) = mk f := by
  subst h; simp

/-- The word of a morphism determines it. -/
theorem mk_injective {X Y : C} : Function.Injective (mk : (X ⟶ Y) → ArrowWord C) := fun f g h => by
  simp only [mk, of.injEq] at h
  exact Arrow.mk_injective X Y h

/-- Equal words have equal source and target. -/
theorem eq_of_mk_eq {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (h : mk f = mk g) :
    X = X' ∧ Y = Y' := by
  simp only [mk, of.injEq] at h
  exact ⟨congrArg (fun a : Arrow C => a.left) h, congrArg (fun a : Arrow C => a.right) h⟩

/-- The composite of a chain is the product of its words, after the identity of the first
object. -/
theorem mk_chainComp : ∀ {r : ℕ} (o : Fin (r + 1) → C) (g : ∀ i : Fin r, o i.castSucc ⟶ o i.succ),
    mk (chainComp o g) = mk (𝟙 (o 0)) * (List.ofFn fun i => mk (g i)).prod
  | 0, o, _ => by simp [chainComp]
  | r + 1, o, g => by
    have ih := mk_chainComp (fun i => o i.succ) fun i => g i.succ
    simp only [chainComp, List.ofFn_succ, List.prod_cons, ← mul_assoc]
    erw [← mk_mul_mk, ih, ← mul_assoc, mk_mul_mk, mk_mul_mk]
    rw [show 𝟙 (o 0) ≫ g 0 = g 0 from Category.id_comp _]
    exact congrArg (fun f => mk f * _) (Category.comp_id (g 0))

end ArrowWord

end CategoryTheory
