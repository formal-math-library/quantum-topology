import Canon.CategoryTheory.Monoidal.Closed.CartesianClosed
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Tests for cartesian closed categories

Examples: types, the terminal category. Non-examples: abelian groups (finite products, a zero
object), the empty category (binary products, every functor a left adjoint, no terminal object).
Properties: the comparison with Mathlib's `MonoidalClosed` on a `CartesianMonoidalCategory`, the
currying bijection, the reduction of finite products to a terminal object and binary products, and
the triviality of a cartesian closed category with a zero object.
-/

namespace CartesianClosedSanity

open CategoryTheory Limits MonoidalCategory ZeroObject

universe v u

/-- The category of types is cartesian closed. -/
theorem isCartesianClosed_type : IsCartesianClosed (Type u) where
  exponentiable _ := inferInstance

/-- For a category with chosen finite products, being cartesian closed is the existence of a
`MonoidalClosed` structure for the cartesian monoidal structure. -/
theorem isCartesianClosed_iff_nonempty_monoidalClosed (𝒱 : Type u) [Category.{v} 𝒱]
    [CartesianMonoidalCategory 𝒱] : IsCartesianClosed 𝒱 ↔ Nonempty (MonoidalClosed 𝒱) := by
  constructor
  · intro h
    have hv := h.exponentiable
    exact ⟨⟨fun v => ⟨_, (Adjunction.ofIsLeftAdjoint (prod.functor.obj v)).ofNatIsoLeft
      (CartesianMonoidalCategory.tensorLeftIsoProd v).symm⟩⟩⟩
  · rintro ⟨h⟩
    let _ := h
    exact { exponentiable := fun v => inferInstance }

/-- Finite products amount to a terminal object and binary products. -/
theorem isCartesianClosed_iff_hasTerminal_and_hasBinaryProducts (𝒱 : Type u) [Category.{v} 𝒱] :
    IsCartesianClosed 𝒱 ↔
      HasTerminal 𝒱 ∧ ∃ _ : HasBinaryProducts 𝒱, ∀ v : 𝒱, (prod.functor.obj v).IsLeftAdjoint := by
  constructor
  · intro h
    exact ⟨inferInstance, inferInstance, h.exponentiable⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have := hasFiniteProducts_of_has_binary_and_terminal (C := 𝒱)
    exact { exponentiable := h₃ }

/-- Currying: in a cartesian closed category there is, for every `v`, a functor `(-)^v` with
bijections between the maps `v ⨯ w ⟶ x` and the maps `w ⟶ x^v`. -/
theorem exists_curry (𝒱 : Type u) [Category.{v} 𝒱] [IsCartesianClosed 𝒱] (v : 𝒱) :
    ∃ R : 𝒱 ⥤ 𝒱, ∀ w x : 𝒱, Nonempty ((v ⨯ w ⟶ x) ≃ (w ⟶ R.obj x)) :=
  have := IsCartesianClosed.exponentiable v
  ⟨_, fun w x => ⟨(Adjunction.ofIsLeftAdjoint (prod.functor.obj v)).homEquiv w x⟩⟩

/-- In the category of types the right adjoint of `A ⨯ -` sends `B` to the functions `A → B`. -/
theorem rightAdjoint_type (A B : Type u) :
    Nonempty ((Functor.rightAdjoint (prod.functor.obj A)).obj B ≃ (A → B)) := by
  have e : Functor.rightAdjoint (prod.functor.obj A) ≅ ihom A :=
    (Adjunction.ofIsLeftAdjoint (prod.functor.obj A)).rightAdjointUniq
      ((ihom.adjunction A).ofNatIsoLeft (CartesianMonoidalCategory.tensorLeftIsoProd A))
  exact ⟨(e.app B).toEquiv.trans TypeCat.homEquiv⟩

/-- In a cartesian closed category with a zero object every object is a zero object: `v ⨯ -`
preserves the initial object, so `v` is a retract of the zero object `v ⨯ 0`. -/
theorem isZero_of_isCartesianClosed (𝒱 : Type u) [Category.{v} 𝒱] [HasZeroMorphisms 𝒱]
    [HasZeroObject 𝒱] [IsCartesianClosed 𝒱] (X : 𝒱) : IsZero X := by
  have := IsCartesianClosed.exponentiable X
  have h0 : IsInitial ((prod.functor.obj X).obj (0 : 𝒱)) :=
    IsInitial.isInitialObj (prod.functor.obj X) _ HasZeroObject.zeroIsInitial
  have hz : IsZero (X ⨯ (0 : 𝒱)) := by
    exact (isZero_zero 𝒱).of_iso
      ⟨prod.snd, 0, h0.hom_ext _ _, (isZero_zero 𝒱).eq_of_src _ _⟩
  have : IsSplitMono (prod.lift (𝟙 X) (0 : X ⟶ (0 : 𝒱))) :=
    ⟨⟨⟨prod.fst, prod.lift_fst _ _⟩⟩⟩
  exact IsZero.of_mono (prod.lift (𝟙 X) (0 : X ⟶ (0 : 𝒱))) hz

/-- The category of abelian groups, which has finite products, is not cartesian closed. -/
theorem not_isCartesianClosed_addCommGrpCat : ¬ IsCartesianClosed AddCommGrpCat.{0} := by
  intro h
  have hz := isZero_of_isCartesianClosed AddCommGrpCat.{0} (AddCommGrpCat.of ℤ)
  have := AddCommGrpCat.subsingleton_of_isZero hz
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

/-- The empty category is not cartesian closed: it has no terminal object. -/
theorem not_isCartesianClosed_discrete_pempty : ¬ IsCartesianClosed (Discrete PEmpty.{1}) :=
  fun _ => (⊤_ (Discrete PEmpty.{1})).as.elim

end CartesianClosedSanity
