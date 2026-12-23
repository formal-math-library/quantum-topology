/-
A centralizable rigid monoidal category that is not braided: periodic monotone maps.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Centralizer
import Mathlib.Algebra.Order.Group.Int

/-!
# Monotone maps of `ℤ` commuting with the translation by two

* `CategoryTheory.PeriodicMap`: these maps, ordered pointwise, with composition as tensor product;
  the dual of a map is its lower adjoint.
* `CategoryTheory.PeriodicMap.centralizer`: the coend of `v` is the least translation by an even
  integer that is above `v`.
-/

noncomputable section

namespace CategoryTheory

open MonoidalCategory Limits Opposite

/-- A monotone map `ℤ → ℤ` that commutes with the translation by two, given by its values at
zero and one. -/
@[ext]
structure PeriodicMap : Type where
  /-- The value at zero. -/
  a : ℤ
  /-- The value at one. -/
  b : ℤ
  le : a ≤ b
  le_add_two : b ≤ a + 2
  deriving DecidableEq

namespace PeriodicMap

/-- The value at an integer. -/
def app (f : PeriodicMap) (x : ℤ) : ℤ :=
  if x % 2 = 0 then f.a + x else f.b + x - 1

/-- The value at an integer is monotone in both variables. -/
theorem app_le_app {f g : PeriodicMap} {x y : ℤ} (ha : f.a ≤ g.a) (hb : f.b ≤ g.b)
    (h : x ≤ y) : f.app x ≤ g.app y := by
  have := f.le; have := f.le_add_two; have := g.le; have := g.le_add_two
  simp only [app]
  split_ifs <;> omega

/-- The maps form a category by the pointwise order. -/
instance category : Category PeriodicMap where
  Hom f g := PLift (f.a ≤ g.a ∧ f.b ≤ g.b)
  id f := ⟨le_refl f.a, le_refl f.b⟩
  comp h k := ⟨le_trans h.down.1 k.down.1, le_trans h.down.2 k.down.2⟩

/-- There is at most one morphism. -/
instance (f g : PeriodicMap) : Subsingleton (f ⟶ g) := inferInstanceAs (Subsingleton (PLift _))

/-- The composite of two maps. -/
def comp (f g : PeriodicMap) : PeriodicMap where
  a := f.app g.a
  b := f.app g.b
  le := app_le_app le_rfl le_rfl g.le
  le_add_two := by
    have := f.le; have := f.le_add_two; have := g.le; have := g.le_add_two
    simp only [app]
    split_ifs <;> omega

/-- The identity map. -/
def one : PeriodicMap := ⟨0, 1, by omega, by omega⟩

/-- The composite acts as the composed map. -/
theorem app_comp (f g : PeriodicMap) (x : ℤ) : (f.comp g).app x = f.app (g.app x) := by
  have := f.le; have := f.le_add_two; have := g.le; have := g.le_add_two
  simp only [app, comp]
  split_ifs <;> omega

/-- The tensor product is the composite. -/
instance monoidal : MonoidalCategory PeriodicMap where
  tensorObj := comp
  whiskerLeft f _ _ h := ⟨app_le_app le_rfl le_rfl h.down.1, app_le_app le_rfl le_rfl h.down.2⟩
  whiskerRight h g :=
    ⟨app_le_app h.down.1 h.down.2 le_rfl, app_le_app h.down.1 h.down.2 le_rfl⟩
  tensorHom h k :=
    ⟨app_le_app h.down.1 h.down.2 k.down.1, app_le_app h.down.1 h.down.2 k.down.2⟩
  tensorUnit := one
  associator f g h :=
    { hom := ⟨(app_comp f g h.a).le, (app_comp f g h.b).le⟩
      inv := ⟨(app_comp f g h.a).ge, (app_comp f g h.b).ge⟩ }
  leftUnitor f :=
    { hom := ⟨by simp only [comp, app, one]; split_ifs <;> omega,
        by simp only [comp, app, one]; split_ifs <;> omega⟩
      inv := ⟨by simp only [comp, app, one]; split_ifs <;> omega,
        by simp only [comp, app, one]; split_ifs <;> omega⟩ }
  rightUnitor f :=
    { hom := ⟨by simp [comp, app, one], by simp [comp, app, one]⟩
      inv := ⟨by simp [comp, app, one], by simp [comp, app, one]⟩ }

/-- The least integer that `f` maps to `y` or above. -/
def adjoint (f : PeriodicMap) (y : ℤ) : ℤ :=
  min (2 * ((y - f.a + 1) / 2)) (2 * ((y - f.b + 1) / 2) + 1)

/-- The lower adjoint, as a periodic map. -/
def dual (f : PeriodicMap) : PeriodicMap where
  a := f.adjoint 0
  b := f.adjoint 1
  le := by simp only [adjoint]; omega
  le_add_two := by simp only [adjoint]; omega

/-- The lower adjoint is a dual. -/
instance rigid : RightRigidCategory PeriodicMap where
  rightDual f :=
    { rightDual := f.dual
      exact :=
        { coevaluation' := ⟨by
            have := f.le; have := f.le_add_two
            show (0 : ℤ) ≤ f.app f.dual.a
            simp only [app, dual, adjoint]
            split_ifs <;> omega, by
            have := f.le; have := f.le_add_two
            show (1 : ℤ) ≤ f.app f.dual.b
            simp only [app, dual, adjoint]
            split_ifs <;> omega⟩
          evaluation' := ⟨by
            have := f.le; have := f.le_add_two
            show f.dual.app f.a ≤ 0
            simp only [app, dual, adjoint]
            split_ifs <;> omega, by
            have := f.le; have := f.le_add_two
            show f.dual.app f.b ≤ 1
            simp only [app, dual, adjoint]
            split_ifs <;> omega⟩ } }

/-- The translation by an integer. -/
def shift (n : ℤ) : PeriodicMap := ⟨n, n + 1, by omega, by omega⟩

/-- The least translation by an even integer above `v`. -/
def bound (v : PeriodicMap) : PeriodicMap :=
  shift (2 * ((max v.a (v.b - 1) + 1) / 2))

/-- Every conjugate of `v` is below the bound. -/
theorem conj_le_bound (v f : PeriodicMap) (x : ℤ) :
    (f.dual.comp v).app (f.app x) ≤ v.bound.app x := by
  have := f.le; have := f.le_add_two; have := v.le; have := v.le_add_two
  simp only [app, comp, dual, adjoint, bound, shift]
  split_ifs <;> omega

/-- The periodic maps are centralizable. -/
def centralizer : Centralizer PeriodicMap where
  cowedge v := Cowedge.mk (F := conjBifunctor v) v.bound
    (fun f => ⟨by
      show (f.dual.comp v).app f.a ≤ v.bound.a
      have h := conj_le_bound v f 0
      simp only [app, bound, shift, add_zero, Int.zero_emod, if_true] at h ⊢
      exact h, by
      show (f.dual.comp v).app f.b ≤ v.bound.b
      have h := conj_le_bound v f 1
      simp only [app, bound, shift, Int.one_emod_two, one_ne_zero, if_false] at h ⊢
      simpa using h⟩)
    fun _ _ _ => Subsingleton.elim _ _
  isColimit v := Multicofork.IsColimit.mk _
    (fun s => ⟨by
      have h₀ := (Multicofork.π s (⟨0, 0, by omega, by omega⟩ : PeriodicMap)).down.1
      have h₁ := (Multicofork.π s (⟨1, 1, by omega, by omega⟩ : PeriodicMap)).down.1
      change (PeriodicMap.comp (PeriodicMap.dual ⟨0, 0, by omega, by omega⟩) v).app 0 ≤ s.pt.a
        at h₀
      change (PeriodicMap.comp (PeriodicMap.dual ⟨1, 1, by omega, by omega⟩) v).app 1 ≤ s.pt.a
        at h₁
      show v.bound.a ≤ s.pt.a
      have := v.le; have := v.le_add_two
      simp only [app, comp, dual, adjoint, bound, shift] at h₀ h₁ ⊢
      split_ifs at h₀ h₁ <;> omega, by
      have h₀ := (Multicofork.π s (⟨0, 2, by omega, by omega⟩ : PeriodicMap)).down.2
      have h₁ := (Multicofork.π s (⟨1, 3, by omega, by omega⟩ : PeriodicMap)).down.2
      change (PeriodicMap.comp (PeriodicMap.dual ⟨0, 2, by omega, by omega⟩) v).app 2 ≤ s.pt.b
        at h₀
      change (PeriodicMap.comp (PeriodicMap.dual ⟨1, 3, by omega, by omega⟩) v).app 3 ≤ s.pt.b
        at h₁
      show v.bound.b ≤ s.pt.b
      have := v.le; have := v.le_add_two
      simp only [app, comp, dual, adjoint, bound, shift] at h₀ h₁ ⊢
      split_ifs at h₀ h₁ <;> omega⟩)
    (fun _ _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _

end PeriodicMap

end CategoryTheory

end
