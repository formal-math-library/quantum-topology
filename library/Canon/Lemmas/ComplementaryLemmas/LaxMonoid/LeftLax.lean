import Canon.AlgebraicTopology.Quasicategory.TwoCategory.LaxTransformation
import Canon.Lemmas.ComplementaryLemmas.LaxMonoid.Opposite
import Canon.Lemmas.ComplementaryLemmas.LaxMonoid.RightLax

/-!
# Left-lax functors between preordered monoids

The left-lax functors from a preordered monoid `M` to a partially ordered monoid `N`, which are
2-categories with one object, are the monotone functions `h : M → N` with `h 1 = 1` and
`h (a * b) ≤ h a * h b`. For the non-unital ones the condition at the unit is `h 1 ≤ 1`.

## Main definitions

* `ComplementaryLemmas.leftLaxFunctorEquiv`: left-lax functors and functions.
* `ComplementaryLemmas.nonUnitalLeftLaxFunctorEquiv`: non-unital left-lax functors and functions.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat SimplicialObject OrderDual

namespace ComplementaryLemmas

noncomputable section

variable {M N : Type u} [Monoid M] [Preorder M] [Monoid N] [PartialOrder N]

/-- The values of a lax functor between the 2-opposites of preordered monoids. -/
theorem app_opVertex {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop}
    (F : DeltaMap W (twoOpFunctor.obj (monoidChainNerve M)) (twoOpFunctor.obj (monoidChainNerve N)))
    (a : M) : (F.app (op ⦋1⦌)).app (op ⦋0⦌) (opVertex a) = opVertex (ofDual
      (laxValue (laxMapCongr (twoOpMonoidIso M) (twoOpMonoidIso N) F) (toDual a))) :=
  app_eq_of_laxMapOfIso (twoOpMonoidIso M) (twoOpMonoidIso N) F (twoOpMonoidIso_opVertex a)
    (twoOpMonoidIso_opVertex _) (app_vertex _ _)

variable [MulLeftMono N] [MulRightMono N]

/-- The left-lax functors from a preordered monoid `M` to a partially ordered monoid `N` are the
monotone functions `h` with `h 1 = 1` and `h (a * b) ≤ h a * h b`. -/
def leftLaxFunctorEquiv : LeftLaxFunctor (monoidChainNerve M) (monoidChainNerve N) ≃
    {h : M → N // Monotone h ∧ h 1 = 1 ∧ ∀ a b, h (a * b) ≤ h a * h b} :=
  (laxMapCongr (twoOpMonoidIso M) (twoOpMonoidIso N)).trans (rightLaxFunctorEquiv.trans
    (Equiv.subtypeEquiv (Equiv.arrowCongr ofDual ofDual) fun _ =>
      and_congr ⟨fun H _ _ => @H _ _, fun H _ _ => @H _ _⟩ Iff.rfl))

/-- The values of a left-lax functor are those of its function. -/
theorem app_leftLaxFunctorEquiv (F : LeftLaxFunctor (monoidChainNerve M) (monoidChainNerve N))
    (a : M) : (F.app (op ⦋1⦌)).app (op ⦋0⦌) (opVertex a) = opVertex ((leftLaxFunctorEquiv F).1 a) :=
  app_opVertex F a

/-- The non-unital left-lax functors from a preordered monoid `M` to a partially ordered monoid `N`
are the monotone functions `h` with `h 1 ≤ 1` and `h (a * b) ≤ h a * h b`. -/
def nonUnitalLeftLaxFunctorEquiv :
    NonUnitalLeftLaxFunctor (monoidChainNerve M) (monoidChainNerve N) ≃
      {h : M → N // Monotone h ∧ h 1 ≤ 1 ∧ ∀ a b, h (a * b) ≤ h a * h b} :=
  (laxMapCongr (twoOpMonoidIso M) (twoOpMonoidIso N)).trans (nonUnitalRightLaxFunctorEquiv.trans
    (Equiv.subtypeEquiv (Equiv.arrowCongr ofDual ofDual) fun _ =>
      and_congr ⟨fun H _ _ => @H _ _, fun H _ _ => @H _ _⟩ Iff.rfl))

/-- The values of a non-unital left-lax functor are those of its function. -/
theorem app_nonUnitalLeftLaxFunctorEquiv
    (F : NonUnitalLeftLaxFunctor (monoidChainNerve M) (monoidChainNerve N)) (a : M) :
    (F.app (op ⦋1⦌)).app (op ⦋0⦌) (opVertex a) =
      opVertex ((nonUnitalLeftLaxFunctorEquiv F).1 a) :=
  app_opVertex F a

end

end ComplementaryLemmas
