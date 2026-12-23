import Canon.CategoryTheory.FiberedCategory.Fibered
import Canon.CategoryTheory.FiberedCategory.CartesianMorphism.Sanity
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Order.Category.Preord

/-!
# Tests for fibered categories

* Agreement with Mathlib: `p.IsFiberedCategory` is `p.IsFibered`.
* Examples: the identity functor; the forgetful functor from the over category of an object
  (the Yoneda example of the source).
* Non-examples: the point over the top of `false < true` (an arrow with no lift); the point
  over the integers as a one-object category (an object over the source, but no lift of the arrow
  `1`); the order with two incomparable elements below a third, over `false < true` (lifts, none
  of them cartesian); the over category of `false`, which is fibered and has no lift of
  `false < true` starting at its object.
* First property: in a fibered category every object has a pullback along every arrow into its
  image.
-/

namespace CategoryTheory.Functor

open CartesianMorphismSanity

section Mathlib

variable {C F : Type*} [Category C] [Category F]

/-- A fibered category in the sense of this library is one in the sense of Mathlib. -/
theorem isFiberedCategory_iff_isFibered (p : F ⥤ C) : p.IsFiberedCategory ↔ p.IsFibered := by
  constructor
  · intro h
    refine IsFibered.of_exists_isStronglyCartesian fun a R f => ?_
    obtain ⟨ξ, φ, hξ, hφ, hf⟩ := h a f
    subst hξ
    rw [eqToHom_refl, Category.id_comp] at hf
    subst hf
    exact ⟨ξ, φ, (isCartesianMorphism_iff_isStronglyCartesian p φ).1 hφ⟩
  · intro h η U f
    obtain ⟨ξ, φ, hφ⟩ := IsPreFibered.exists_isCartesian' (p := p) f
    have hs : p.IsStronglyCartesian f φ := inferInstance
    have hξ : p.obj ξ = U := IsHomLift.domain_eq p f φ
    subst hξ
    have hf : p.map φ = f := by
      have := IsHomLift.fac p f φ
      simpa using this.symm
    subst hf
    exact ⟨ξ, φ, rfl, (isCartesianMorphism_iff_isStronglyCartesian p φ).2 hs, by simp⟩

/-- In a fibered category every object `η` has a pullback along every arrow into `p(η)`: an
object over the source with a cartesian arrow to `η`. -/
theorem IsFiberedCategory.exists_pullback {p : F ⥤ C} (h : p.IsFiberedCategory) (η : F) {U : C}
    (f : U ⟶ p.obj η) : ∃ (ξ : F) (φ : ξ ⟶ η), p.obj ξ = U ∧ p.IsCartesianMorphism φ := by
  obtain ⟨ξ, φ, hξ, hφ, -⟩ := h η f
  exact ⟨ξ, φ, hξ, hφ⟩

/-- The identity functor makes every category fibered over itself. -/
theorem isFiberedCategory_id : (𝟭 C).IsFiberedCategory :=
  fun _ U f => ⟨U, f, rfl, isCartesianMorphism_id_functor f, by simp⟩

end Mathlib

section Over

variable {C : Type*} [Category C]

/-- The forgetful functor from the over category of `X` makes it fibered over `C`. -/
theorem isFiberedCategory_over_forget (X : C) : (Over.forget X).IsFiberedCategory := by
  intro η U f
  change U ⟶ η.left at f
  refine ⟨Over.mk (f ≫ η.hom), Over.homMk f, rfl, ?_, (Category.id_comp f).symm⟩
  intro ζ ψ h hh
  change ζ.left ⟶ U at h
  have h1 : h ≫ f = ψ.left := hh
  refine ⟨Over.homMk h ?_, ⟨rfl, ?_⟩, ?_⟩
  · change h ≫ f ≫ η.hom = ζ.hom
    rw [← Category.assoc, h1, Over.w ψ]
  · ext
    exact hh
  · rintro θ ⟨h2, -⟩
    ext
    exact h2

/-- The over category of `false` in the ordered set `false < true` is fibered. -/
theorem isFiberedCategory_over_forget_false : (Over.forget (false : Bool)).IsFiberedCategory :=
  isFiberedCategory_over_forget _

/-- The object of the over category of `false` has no arrow over `false < true` starting at it:
the forgetful functor is not an opfibration. -/
theorem over_forget_false_no_pushforward (ξ : Over (false : Bool)) :
    (Over.forget (false : Bool)).obj ξ ≠ true := by
  intro h
  have h1 : ξ.left ≤ false := leOfHom ξ.hom
  have h2 : ξ.left = true := h
  rw [h2] at h1
  exact absurd h1 (by decide)

end Over

section NonExamples

/-- The one-point category over the ordered set `false < true`, with image `true`. -/
def pointOverTrue : Discrete PUnit.{1} ⥤ Bool :=
  (Functor.const (Discrete PUnit.{1})).obj true

/-- The point over `true` is not a fibered category: `false < true` has no lift. -/
theorem not_isFiberedCategory_pointOverTrue : ¬pointOverTrue.IsFiberedCategory := by
  intro h
  obtain ⟨ξ, -, hξ, -, -⟩ := h (Discrete.mk PUnit.unit) (U := false)
    (homOfLE (Bool.false_le true))
  exact absurd (show (true : Bool) = false from hξ) (by decide)

/-- The one-point category over the integers, seen as a one-object category. -/
def pointOverInt : Discrete PUnit.{1} ⥤ SingleObj (Multiplicative ℤ) :=
  (Functor.const (Discrete PUnit.{1})).obj (SingleObj.star (Multiplicative ℤ))

/-- The point over the integers is not a fibered category: its only arrow lies over `0`, so the
arrow `1` has no lift, although the point lies over the source of that arrow and its identity is
cartesian. -/
theorem not_isFiberedCategory_pointOverInt : ¬pointOverInt.IsFiberedCategory := by
  intro h
  obtain ⟨ξ, φ, hξ, -, hf⟩ := h (Discrete.mk PUnit.unit)
    (U := SingleObj.star (Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ))
  have h1 : pointOverInt.map φ = 𝟙 _ := rfl
  rw [h1, eqToHom_refl, Category.id_comp] at hf
  have h2 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) := hf
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

/-- An ordered set with two incomparable elements `left` and `right` below a third, `top`. -/
inductive Vee : Type
  | left
  | right
  | top
  deriving DecidableEq

/-- The order of `Vee`: `x ≤ y` when `x = y` or `y = top`. -/
instance Vee.instPreorder : Preorder Vee where
  le x y := x = y ∨ y = Vee.top
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hyz with rfl | rfl
    · exact hxy
    · exact Or.inr rfl

/-- The monotone map from `Vee` to `false < true` that sends `top` to `true`. -/
def Vee.toBool : Vee → Bool
  | Vee.top => true
  | _ => false

/-- `Vee` over the ordered set `false < true`. -/
def veeOverBool : Vee ⥤ Bool :=
  Monotone.functor (f := Vee.toBool) (by
    rintro x y (rfl | rfl)
    · exact le_rfl
    · exact Bool.le_true _)

/-- `Vee` is not a fibered category over `false < true`: the arrow `false < true` lifts to
`left < top` and to `right < top`, and neither lift is cartesian, because `left` and `right` are
incomparable. -/
theorem not_isFiberedCategory_veeOverBool : ¬veeOverBool.IsFiberedCategory := by
  intro h
  obtain ⟨ξ, φ, hξ, hφ, -⟩ := h Vee.top (U := false) (homOfLE (Bool.false_le true))
  have key : ∀ ζ : Vee, ζ ≤ Vee.top → veeOverBool.obj ζ = false → ζ ≤ ξ := by
    intro ζ hζ hζ'
    have e : veeOverBool.obj ζ ≤ veeOverBool.obj ξ := by rw [hζ', hξ]
    obtain ⟨θ, -, -⟩ := hφ (homOfLE hζ) (homOfLE e) (Subsingleton.elim _ _)
    exact leOfHom θ
  have h1 := key Vee.left (Or.inr rfl) rfl
  have h2 := key Vee.right (Or.inr rfl) rfl
  rcases h1 with rfl | rfl
  · rcases h2 with h2 | h2
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)
  · exact absurd hξ (by decide)

end NonExamples

end CategoryTheory.Functor
