import Canon.CategoryTheory.Functor.DiagramCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Order.Category.Preord

/-!
# Tests for the functor category

* Agreement with Mathlib: `functorCategory D C` is `Cat.of (D ⥤ C)`.
* Composition and identities are computed componentwise; a morphism is invertible exactly when
  all its components are.
* Diagrams on one point: evaluation at the point is a bijection on morphisms.
* Direction: over the ordered set `false < true` there is a morphism from the constant diagram
  `false` to the constant diagram `true` and none back.
* Naturality: between one-object categories on the integers, no morphism joins the identity
  functor to the constant functor, although each single component could be chosen; the
  endomorphisms of the identity functor are the integers.
-/

namespace CategoryTheory

universe v₂ u u₂

section Mathlib

variable (D : Type u) [SmallCategory D] (C : Type u₂) [Category.{v₂} C]

/-- The functor category is Mathlib's category of functors, bundled. -/
theorem functorCategory_eq_of : functorCategory D C = Cat.of (D ⥤ C) :=
  rfl

variable {D C}

/-- Composition in the functor category is computed componentwise. -/
theorem functorCategory_comp_app {F G H : functorCategory D C} (α : F ⟶ G) (β : G ⟶ H) (d : D) :
    NatTrans.app (α ≫ β) d = NatTrans.app α d ≫ NatTrans.app β d :=
  rfl

/-- The components of an identity of the functor category are identities. -/
theorem functorCategory_id_app (F : functorCategory D C) (d : D) :
    NatTrans.app (𝟙 F) d = 𝟙 (Functor.obj F d) :=
  rfl

/-- A morphism of the functor category is an isomorphism exactly when all its components are. -/
theorem functorCategory_isIso_iff {F G : functorCategory D C} (α : F ⟶ G) :
    IsIso α ↔ ∀ d, IsIso (NatTrans.app α d) :=
  NatTrans.isIso_iff_isIso_app (F := F) (G := G) α

end Mathlib

section OnePoint

variable {C : Type u₂} [Category.{v₂} C]

/-- For diagrams on one point, taking the component at the point is a bijection from the
morphisms of diagrams to the morphisms of `C`. -/
theorem functorCategory_punit_bijective (F G : functorCategory (Discrete PUnit.{u + 1}) C) :
    Function.Bijective
      (fun α : F ⟶ G => NatTrans.app α (Discrete.mk PUnit.unit)) := by
  constructor
  · intro α β h
    refine NatTrans.ext (funext fun d => ?_)
    obtain ⟨⟨⟩⟩ := d
    exact h
  · intro f
    refine ⟨Discrete.natTrans fun d => eqToHom (by cases d; rfl) ≫ f ≫ eqToHom (by cases d; rfl),
      ?_⟩
    simp [Discrete.natTrans]

end OnePoint

section Direction

/-- The constant diagram on one point with value `b`, in the ordered set of truth values. -/
def constBool (b : Bool) : functorCategory (Discrete PUnit.{1}) Bool :=
  (Functor.const (Discrete PUnit.{1})).obj b

/-- There is a morphism from the constant diagram `false` to the constant diagram `true`. -/
theorem nonempty_constBool_false_true : Nonempty (constBool false ⟶ constBool true) :=
  ⟨(Functor.const (Discrete PUnit.{1})).map (homOfLE (Bool.false_le true))⟩

/-- There is no morphism from the constant diagram `true` to the constant diagram `false`. -/
theorem isEmpty_constBool_true_false : IsEmpty (constBool true ⟶ constBool false) :=
  ⟨fun α => absurd (leOfHom (NatTrans.app α (Discrete.mk PUnit.unit))) (by decide)⟩

end Direction

section Naturality

/-- The identity functor of the integers under addition, seen as a one-object category. -/
def intIdDiagram :
    functorCategory (SingleObj (Multiplicative ℤ)) (SingleObj (Multiplicative ℤ)) :=
  (MonoidHom.id (Multiplicative ℤ)).toFunctor

/-- The functor of the trivial endomorphism of the integers under addition. -/
def intTrivialDiagram :
    functorCategory (SingleObj (Multiplicative ℤ)) (SingleObj (Multiplicative ℤ)) :=
  (1 : Multiplicative ℤ →* Multiplicative ℤ).toFunctor

/-- No morphism of the functor category goes from the identity functor of the integers to the
functor of the trivial endomorphism: naturality at `1` would give `n + 0 = 1 + n`. -/
theorem isEmpty_intIdDiagram_intTrivialDiagram : IsEmpty (intIdDiagram ⟶ intTrivialDiagram) := by
  refine ⟨fun α => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : Multiplicative ℤ, n = NatTrans.app α (SingleObj.star _) := ⟨_, rfl⟩
  have h : n * Multiplicative.ofAdd (1 : ℤ) = 1 * n := by
    rw [hn]
    exact NatTrans.naturality α
      (X := SingleObj.star (Multiplicative ℤ)) (Y := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd (1 : ℤ))
  have h' := congrArg Multiplicative.toAdd h
  simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at h'
  omega

/-- The endomorphisms of the identity functor of the integers are the integers: each element is
the component of exactly one natural transformation. -/
theorem intIdDiagram_end_bijective :
    Function.Bijective (fun α : intIdDiagram ⟶ intIdDiagram =>
      (NatTrans.app α (SingleObj.star (Multiplicative ℤ)) : Multiplicative ℤ)) := by
  constructor
  · intro α β h
    refine NatTrans.ext (funext fun d => ?_)
    exact h
  · intro (n : Multiplicative ℤ)
    have key : ∀ m : Multiplicative ℤ, n * m = m * n := fun m => mul_comm n m
    exact ⟨{ app := fun _ => n, naturality := fun _ _ m => key m }, rfl⟩

end Naturality

end CategoryTheory
