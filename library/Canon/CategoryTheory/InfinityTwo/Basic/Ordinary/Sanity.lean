import Canon.CategoryTheory.InfinityTwo.Basic.Ordinary
import Canon.CategoryTheory.InfinityTwo.Basic.Sanity
import Canon.Lemmas.InfinityTwo.ConstantTwoCocycles
import Canon.Lemmas.InfinityTwo.Suspension

/-!
# Tests for ordinary 2-categories

A partially ordered commutative monoid without units other than `1` gives a 2-category with one
object in the classical sense: its arrows are the elements and there is at most one 2-arrow between
two of them. It is ordinary. So is the 2-category with one object, one arrow and the group with two
elements as 2-arrows, the constant simplicial object at a model of `K(ℤ/2, 2)`, although its levels
are not nerves of categories.

For a quasicategory `X` there is an `(∞,2)`-category with two objects and `X` as the arrows from the
first to the second. It is ordinary exactly when `X` is, so not for the space `K(ℤ/2, 2)`.

The functor `S ↦ S^ordn` leaves the ordinary `(∞,2)`-categories unchanged. So it keeps the second
homotopy group of the space of objects of the last example, whose value is not equivalent to an
`(∞,2)`-category with the nerve of a category as its space of objects.
-/

namespace AdditionalLemmas

open CategoryTheory Simplicial SSet InfinityCat HigherCat SimplicialObject

universe u

/-- The strings of a partially ordered commutative monoid form an ordinary 2-category exactly when
they form an `(∞,2)`-category, when `1` is the only unit: the arrows of their one object are the
elements of the monoid with their order. -/
theorem isOrdinary_monoidChainNerve_iff (M : Type u) [CommMonoid M] [PartialOrder M]
    [MulLeftMono M] :
    (monoidChainNerve M).IsOrdinaryInfinityTwoCategory ↔ ∀ a : M, IsUnit a → a = 1 := by
  rw [IsOrdinaryInfinityTwoCategory, ← SSet.Sanity.isInfinityTwoCategory_monoidChainNerve_iff,
    and_iff_left]
  intro x y
  obtain ⟨i, hi⟩ := exists_isIso_homCategory (monoidChainNerve M)
    (subsingleton_monoidChainNerve_zero_obj M) x y
  have : ((monoidChainNerve M) _⦋1⦌).Quasicategory := monoidChainNerve_quasicategory M _
  have : ((monoidChainNerve M).homCategory x y).Quasicategory := quasicategory_of_iso (asIso i).symm
  exact ⟨this, isCategoricalEquivalence_unit_of_isEquivalence_nerve
    (D := Cat.of (MonoidChain M 1)) (f := i) (isEquivalence_of_isIso i)⟩

/-- The 2-category with one object, one arrow and the group with two elements as its 2-arrows is
ordinary, but its levels are not ordinary categories: they are the space `K(ℤ/2, 2)`. -/
theorem isOrdinary_const_twoCocycles :
    IsOrdinaryInfinityTwoCategory
        ((Functor.const SimplexCategoryᵒᵖ).obj (twoCocycles : SSet.{0})) ∧
      ¬ (twoCocycles : SSet.{0}).IsOrdinary :=
  have := kanComplex_twoCocycles
  ⟨⟨isInfinityTwoCategory_const _, isOrdinary_homCategory_twoCocycles⟩, not_isOrdinary_twoCocycles⟩

/-- A simplicial set isomorphic to an ordinary quasicategory is ordinary. -/
theorem isOrdinary_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (h : X.IsOrdinary) :
    Y.IsOrdinary :=
  have := h.1
  ⟨quasicategory_of_iso (asIso f), isCategoricalEquivalence_unit_of_isIso f h.2⟩

/-- The suspension of a quasicategory `X`, with two objects and `X` as the arrows from the first to
the second, is an `(∞,2)`-category. It is ordinary exactly when `X` is. -/
theorem isOrdinary_suspension_iff (X : SSet.{0}) [X.Quasicategory] :
    (suspension X).IsInfinityTwoCategory ∧
      ((suspension X).IsOrdinaryInfinityTwoCategory ↔ X.IsOrdinary) := by
  refine ⟨isInfinityTwoCategory_suspension X, fun h => ?_, fun h =>
    ⟨isInfinityTwoCategory_suspension X, fun x y => ?_⟩⟩
  · have hJ : suspension.Jumps (𝟙 ⦋1⦌) := ⟨(0 : Fin 2), (1 : Fin 2), by decide⟩
    obtain ⟨s, _⟩ := suspension.exists_isIso_homCategory (X := X) (𝟙 ⦋1⦌)
      ⟨SimplexCategory.δ 1 ≫ 𝟙 _, fun a => (suspension.not_jumps_zero _ a).elim⟩
      ⟨SimplexCategory.δ 0 ≫ 𝟙 _, fun a => (suspension.not_jumps_zero _ a).elim⟩ rfl rfl
    obtain ⟨c, _⟩ := exists_isIso_propPower (X := X) hJ
    exact isOrdinary_of_isIso (inv (c ≫ s)) (h.2 _ _)
  · obtain ⟨s, _⟩ | h' := suspension.homCategory_cases x y
    exacts [isOrdinary_of_isIso s h, h']

/-- Not every `(∞,2)`-category is ordinary: there is one with two objects and the space `K(ℤ/2, 2)`
as the arrows from the first to the second. -/
theorem not_isOrdinary_suspension_twoCocycles :
    (suspension twoCocycles).IsInfinityTwoCategory ∧
      ¬ (suspension twoCocycles).IsOrdinaryInfinityTwoCategory := by
  have := kanComplex_twoCocycles
  have : (twoCocycles : SSet.{0}).Quasicategory := inferInstance
  obtain ⟨h, h'⟩ := isOrdinary_suspension_iff twoCocycles
  exact ⟨h, fun h => not_isOrdinary_twoCocycles (h'.1 h)⟩

/-- An object of a full subcategory is sent to itself by the left adjoint of the inclusion. -/
theorem exists_partialLeftAdjoint_obj_iso {C : Type*} [Category C] {P : ObjectProperty C} {X : C}
    (hX : P X) : ∃ X' : P.ι.PartialLeftAdjointSource, X'.obj = X ∧
      Nonempty ((P.ι.partialLeftAdjoint.obj X').obj ≅ X) := by
  let e : (P.ι ⋙ coyoneda.obj (.op X)).CorepresentableBy (⟨X, hX⟩ : P.FullSubcategory) :=
    { homEquiv := P.fullyFaithfulι.homEquiv
      homEquiv_comp := fun _ _ => rfl }
  have := e.isCorepresentable
  exact ⟨⟨X, this⟩, rfl, ⟨P.ι.mapIso ((Functor.corepresentableBy _).uniqueUpToIso e)⟩⟩

/-- The functor `S ↦ S^ordn` is defined on the ordinary `(∞,2)`-categories and leaves them
unchanged. -/
theorem exists_ordnFunctor_obj_iso (S : InfinityTwoCat.{u})
    (hS : S.obj.IsOrdinaryInfinityTwoCategory) :
    ∃ X, X.obj = InfinityTwoCat.levelwiseEquiv.Q.obj S ∧
      Nonempty ((ordnFunctor.obj X).obj ≅ InfinityTwoCat.levelwiseEquiv.Q.obj S) :=
  exists_partialLeftAdjoint_obj_iso ⟨S, hS, ⟨Iso.refl _⟩⟩

/-- The space of objects of a value of `S ↦ S^ordn` may have a second homotopy group: some value is
not equivalent to an `(∞,2)`-category whose space of objects is an ordinary category. -/
theorem exists_ordnFunctor_obj_not_iso :
    ∃ X : ordinaryTwoCat.{0}.ι.PartialLeftAdjointSource, ∀ S : InfinityTwoCat.{0},
      (S.obj _⦋0⦌).IsOrdinary →
        IsEmpty ((ordnFunctor.obj X).obj ≅ InfinityTwoCat.levelwiseEquiv.Q.obj S) := by
  have h := isOrdinary_const_twoCocycles.1
  obtain ⟨X, -, ⟨i⟩⟩ := exists_ordnFunctor_obj_iso ⟨_, h.1⟩ h
  exact ⟨X, fun S hS => ⟨fun e => (isEmpty_iso_const_twoCocycles h.1 S hS).false (i.symm ≪≫ e)⟩⟩

end AdditionalLemmas
