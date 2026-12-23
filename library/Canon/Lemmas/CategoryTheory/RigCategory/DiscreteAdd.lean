import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The discrete category of a commutative additive monoid

The discrete category of a commutative additive monoid `A`, with the sum as monoidal structure,
is symmetric.  A map `f : A → A` that preserves sums and zero gives a symmetric monoidal
endofunctor of it, and every natural transformation between functors into it is monoidal.
These are the models in which a structure of categories reduces to the equations between its
objects.
-/

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {A : Type u} [AddCommMonoid A]

variable (A) in
/-- The symmetry of the discrete category of a commutative additive monoid, with the sum as
monoidal structure. -/
@[instance_reducible]
def Discrete.addSymmetric : SymmetricCategory (Discrete A) :=
  @SymmetricCategory.mk (Discrete A) _ _
    (@BraidedCategory.mk (Discrete A) _ _
      (fun a b => Discrete.eqToIso (add_comm a.as b.as))
      (by intros; exact Subsingleton.elim _ _) (by intros; exact Subsingleton.elim _ _)
      (by intros; exact Subsingleton.elim _ _) (by intros; exact Subsingleton.elim _ _))
    (by intros; exact Subsingleton.elim _ _)

attribute [local instance] Discrete.addSymmetric

/-- The endofunctor of the discrete category of `A` given by a map `f : A → A`. -/
def Discrete.addFunctor (f : A → A) : Discrete A ⥤ Discrete A :=
  Discrete.functor fun a => ⟨f a⟩

/-- If `f` preserves sums and zero, the endofunctor of the discrete category of `A` given by
`f` is symmetric monoidal for the sum. -/
@[instance_reducible]
def Discrete.addFunctorBraided (f : A → A) (h₁ : ∀ a b, f (a + b) = f a + f b)
    (h₂ : f 0 = 0) : (Discrete.addFunctor f).Braided :=
  letI : (Discrete.addFunctor f).Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Discrete.eqToIso h₂.symm
      μIso := fun a b => Discrete.eqToIso (h₁ a.as b.as).symm
      μIso_hom_natural_left := by intros; exact Subsingleton.elim _ _
      μIso_hom_natural_right := by intros; exact Subsingleton.elim _ _
      associativity := by intros; exact Subsingleton.elim _ _
      left_unitality := by intros; exact Subsingleton.elim _ _
      right_unitality := by intros; exact Subsingleton.elim _ _ }
  { braided := by intros; exact Subsingleton.elim _ _ }

/-- Between functors to a discrete category every natural transformation is monoidal. -/
theorem NatTrans.isMonoidal_discrete {C : Type*} [Category* C] [MonoidalCategory C]
    {F G : C ⥤ Discrete A} [F.LaxMonoidal] [G.LaxMonoidal] (τ : F ⟶ G) :
    NatTrans.IsMonoidal τ :=
  ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

end CategoryTheory
