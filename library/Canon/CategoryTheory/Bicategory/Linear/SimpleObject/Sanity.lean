import Canon.CategoryTheory.Bicategory.Linear.SimpleObject
import Canon.Lemmas.Bicategory.Presemisimple.NonnegGraded
import Canon.Lemmas.Bicategory.Presemisimple.PointedLineModel
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.Lemmas.Bicategory.Presemisimple.VectDeloop
import Canon.Lemmas.TwoVectorSpace.LocallyLinear

/-!
# Tests for simple objects of a linear 2-category

`CategoryTheory.Bicategory.IsSimpleObject k X` says that the object `X` of a linear 2-category
is not a zero object and that every fully faithful 1-morphism into `X` is an equivalence or has
a zero object as its source.

* A zero object is not simple; the object of the linear 2-category with one object, one
  1-morphism and one 2-morphism is a zero object, hence not simple.
* Simplicity is invariant under equivalence of objects.
* The notion agrees with `CategoryTheory.Bicategory.IsSimple`, which is stated for every
  bicategory and with adjoint equivalences.
* The one object of the 2-category of finite-dimensional vector spaces, whose 1-morphisms are
  the vector spaces composed by the tensor product, is simple: its fully faithful 1-morphisms
  are the lines, which are equivalences.
* In the 2-category of 2-vector spaces, which has a zero object, the object `1` is simple, though
  the zero 1-morphism into it from the zero object is fully faithful and not an equivalence, and
  the object `2` is not simple.
* In the pointed line model on a preordered set, where there is a line from `a` to `b` when
  `a ≤ b`, the simple objects are the minimal elements.  On the two-element chain the lower
  object is simple, and the upper one is a nonzero object that is not simple, the lower one
  being a proper nonzero subobject.
-/

namespace CategoryTheory.Bicategory

universe w w' v u

section General

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  [LocallyPointed B]

/-! ### First properties -/

/-- A zero object is not simple. -/
theorem not_isSimpleObject_of_isZeroObject {X : B} (h : IsZeroObject X) : ¬IsSimpleObject k X :=
  fun hX => hX.1 h

/-- The identity 1-morphism of a simple object is not a zero object of the category of
1-endomorphisms. -/
theorem not_isZero_id_of_isSimpleObject {X : B} (h : IsSimpleObject k X) :
    ¬Limits.IsZero (𝟙 X) := fun h0 =>
  h.1 ((isZeroObject_iff_isZero_id k X).2 h0)

/-- An object equivalent to a simple object is simple. -/
theorem isSimpleObject_of_equivalent {X Y : B} (hX : IsSimpleObject k X)
    (h : Equivalent B X Y) : IsSimpleObject k Y := by
  obtain ⟨e, he⟩ := h
  obtain ⟨g, hg, ⟨η⟩, ⟨ε⟩⟩ := he.exists_inverse
  refine ⟨fun hY => hX.1 (hY.of_equivalent k ⟨e, he⟩), fun A f hf => ?_⟩
  rcases hX.2 A (f ≫ g) (hf.comp hg.isFullyFaithful) with hA | hfg
  · exact Or.inl hA
  · exact Or.inr ((hfg.comp he).of_iso
      (α_ f g e ≪≫ whiskerLeftIso f ε ≪≫ ρ_ f))

/-- The notion agrees with `IsSimple`, which is stated for every bicategory: an object of a
linear 2-category is simple exactly when it is not a zero object and every fully faithful
1-morphism into it has a zero object as its source or is isomorphic to the 1-morphism of an
adjoint equivalence. -/
theorem isSimpleObject_iff_isSimple (X : B) : IsSimpleObject k X ↔ IsSimple X :=
  and_congr Iff.rfl (forall₃_congr fun _ f _ =>
    or_congr Iff.rfl (isEquivalence_iff_exists_equivalence f))

end General

section Terminal

/-! ### The linear 2-category with one object, one 1-morphism and one 2-morphism -/

attribute [local instance] LocallyDiscrete.preadditiveHom LocallyDiscrete.linearHom
  LocallyDiscrete.locallyLinear LocallyDiscrete.locallyPointed_punit

/-- The object of the linear 2-category with one object, one 1-morphism and one 2-morphism is a
zero object, and so it is not simple. -/
theorem not_isSimpleObject_terminal (a : LocallyDiscrete (Discrete PUnit.{1})) :
    IsZeroObject a ∧ ¬IsSimpleObject ℚ a :=
  ⟨LocallyDiscrete.isZeroObject a, fun h => h.1 (LocallyDiscrete.isZeroObject a)⟩

end Terminal

section Vect

/-! ### The 2-category of finite-dimensional vector spaces -/

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  DeloopVect.locallyLinear DeloopVect.locallyPointed

/-- The one object of the 2-category of finite-dimensional vector spaces over a field `K`, whose
1-morphisms are the vector spaces composed by the tensor product, is simple. -/
theorem isSimpleObject_deloopVect (K : Type u) [Field K] :
    IsSimpleObject K (MonoidalSingleObj.star (FGModuleCat.{u} K)) := by
  refine ⟨DeloopVect.not_isZeroObject K, fun A f hf => Or.inr ?_⟩
  cases A
  exact (DeloopVect.isEquivalence_iff_finrank_eq_one f).2
    (DeloopVect.finrank_eq_one_of_isFullyFaithful hf)

/-- The one object of the 2-category of finite-dimensional rational vector spaces is simple. -/
theorem isSimpleObject_deloopVect_rat :
    IsSimpleObject ℚ (MonoidalSingleObj.star (FGModuleCat.{0} ℚ)) :=
  isSimpleObject_deloopVect ℚ

end Vect

section TwoVectorSpace

/-! ### The 2-category of 2-vector spaces -/

attribute [local instance] KV2Vect.locallyLinear KV2Vect.locallyPointed

/-- The object `1` of the 2-category of rational 2-vector spaces is simple: a fully faithful
1-morphism into it has the zero object as its source or is an equivalence.  The object `2`, a
direct sum of two copies of `1`, is not simple. -/
theorem isSimpleObject_twoVect_one :
    IsSimpleObject ℚ (⟨1⟩ : KV2Vect ℚ) ∧ ¬IsSimpleObject ℚ (⟨2⟩ : KV2Vect ℚ) :=
  ⟨(isSimpleObject_iff_isSimple ℚ _).2 KV2Vect.isSimple_one,
    fun h => KV2Vect.not_isSimple_two ((isSimpleObject_iff_isSimple ℚ _).1 h)⟩

end TwoVectorSpace

section PointedLine

/-! ### The pointed line model -/

open Canon.PointedLineModel

attribute [local instance] Canon.PointedLineModel.locallyLinear
  Canon.PointedLineModel.locallyPointed

/-- In the pointed line model on a preordered set, an object is simple exactly when it is
minimal: everything below it is also above it. -/
theorem isSimpleObject_pointedLineModel_iff {K : Type u} [Field K] {P : Type v} [Preorder P]
    (a : Pt K P) : IsSimpleObject K a ↔ ∀ b : P, b ≤ a.pt → a.pt ≤ b := by
  constructor
  · intro h b hb
    rcases h.2 ⟨b⟩ (line hb) ((isFullyFaithful_iff _).2 rfl) with h0 | he
    · exact absurd h0 (not_isZeroObject _)
    · exact ((isEquivalence_iff _).1 he).2
  · intro h
    refine ⟨not_isZeroObject a, fun A f hf => Or.inr ?_⟩
    have hl := (isFullyFaithful_iff f).1 hf
    exact (isEquivalence_iff f).2 ⟨hl, h A.pt (Arr.le f hl)⟩

/-- On the two-element chain, the lower object of the pointed line model is simple. -/
theorem isSimpleObject_pointedLineModel_false :
    IsSimpleObject ℚ (⟨false⟩ : Pt ℚ Bool) :=
  (isSimpleObject_pointedLineModel_iff _).2 fun b _ => Bool.false_le b

/-- On the two-element chain, the upper object of the pointed line model is not a zero object
and is not simple: the line from the lower object is fully faithful, its source is not a zero
object and it is not an equivalence. -/
theorem not_isSimpleObject_pointedLineModel_true :
    ¬IsZeroObject (⟨true⟩ : Pt ℚ Bool) ∧ ¬IsSimpleObject ℚ (⟨true⟩ : Pt ℚ Bool) :=
  ⟨not_isZeroObject _, fun h =>
    absurd ((isSimpleObject_pointedLineModel_iff _).1 h false (Bool.false_le true)) (by decide)⟩

end PointedLine

section Graded

/-! ### The 2-category of non-negatively graded vector spaces -/

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  NonnegGraded.locallyLinear NonnegGraded.locallyPointed

/-- The one object of the 2-category of non-negatively graded finite-dimensional rational vector
spaces is not a zero object and is not simple: the line in degree one is a fully faithful
1-morphism into it and not an equivalence.  The source of that 1-morphism is the object itself, so
a subobject can be proper though its source is equivalent to the whole object. -/
theorem not_isSimpleObject_nonnegGraded :
    ¬IsZeroObject (MonoidalSingleObj.star NonnegGraded.isNonneg.FullSubcategory) ∧
      ¬IsSimpleObject ℚ (MonoidalSingleObj.star NonnegGraded.isNonneg.FullSubcategory) :=
  ⟨NonnegGraded.not_isZeroObject, fun h =>
    (h.2 _ _ NonnegGraded.isFullyFaithful_shift).elim NonnegGraded.not_isZeroObject
      NonnegGraded.not_isEquivalence_shift⟩

end Graded

end CategoryTheory.Bicategory
