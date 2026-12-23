/-
Quasi-isomorphic differential graded symmetric monoidal categories.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.QuasiEquivalence

/-!
# Quasi-isomorphic categories

## Main definitions

* `FurtherNotions.OpenCategory.IsQuasiIsomorphism`: quasi-isomorphisms of differential graded symmetric
  monoidal categories.
* `FurtherNotions.OpenCategory.QuasiIsomorphic`: categories joined by a chain of quasi-isomorphisms.
* `FurtherNotions.OpenCategory.QuasiIsomorphicOver`: the same for categories with named objects, which
  the quasi-isomorphisms respect.
-/

open CategoryTheory ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenCategory

/-- A differential graded symmetric monoidal category over `K` in Costello's sense: it may or may
not have a unit for the tensor product, and functors need not preserve one. -/
structure DGCat (K : Type u) [CommRing K] : Type (u + 1) where
  /-- The objects. -/
  carrier : Type u
  [category : Category.{u} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear K carrier]
  [chainDGCategory : ChainDGCategory K carrier]
  [symmetricMonoidal : DGSymmetricMonoidalCategory K carrier]

variable {K : Type u} [CommRing K]

instance (A : DGCat K) : Category.{u} A.carrier := A.category

instance (A : DGCat K) : Preadditive A.carrier := A.preadditive

instance (A : DGCat K) : Linear K A.carrier := A.linear

instance (A : DGCat K) : ChainDGCategory K A.carrier := A.chainDGCategory

instance (A : DGCat K) : DGSymmetricMonoidalCategory K A.carrier := A.symmetricMonoidal

/-- A monoidal functor with invertible comparison maps is a quasi-isomorphism if it is bijective on
objects and an isomorphism on the homology of the complexes of morphisms. -/
def IsQuasiIsomorphism {A B : DGCat K}
    (f : DGSymmetricMonoidalFunctor K A.carrier B.carrier) : Prop :=
  Function.Bijective f.obj ∧ IsQuasiFullyFaithful f ∧ Nonempty (DerivedExtension.Splitting f)

/-- Two categories are quasi-isomorphic if a finite chain of quasi-isomorphisms, in either
direction, joins them. -/
def QuasiIsomorphic : DGCat K → DGCat K → Prop :=
  Relation.EqvGen fun A B => ∃ f : DGSymmetricMonoidalFunctor K A.carrier B.carrier,
    IsQuasiIsomorphism f

/-- Two categories with objects named by the elements of `S` are quasi-isomorphic over `S` if a
finite chain of quasi-isomorphisms, in either direction, joins them that take the object of each
name to the object of the same name. -/
def QuasiIsomorphicOver {S : Type u} :
    (Σ A : DGCat K, S → A.carrier) → (Σ A : DGCat K, S → A.carrier) → Prop :=
  Relation.EqvGen fun A B => ∃ f : DGSymmetricMonoidalFunctor K A.1.carrier B.1.carrier,
    IsQuasiIsomorphism f ∧ ∀ s, f.obj (A.2 s) = B.2 s

/-- Categories that are quasi-isomorphic over a set are quasi-isomorphic. -/
theorem QuasiIsomorphicOver.quasiIsomorphic {S : Type u} {A B : Σ A : DGCat K, S → A.carrier}
    (h : QuasiIsomorphicOver A B) : QuasiIsomorphic A.1 B.1 := by
  induction h with
  | rel A B h => exact .rel _ _ (h.imp fun _ h => h.1)
  | refl A => exact .refl _
  | symm A B _ h => exact .symm _ _ h
  | trans A B C _ _ h h' => exact .trans _ _ _ h h'

/-- Other names for the same objects. -/
theorem QuasiIsomorphicOver.comp {S T : Type u} {A B : Σ A : DGCat K, S → A.carrier}
    (h : QuasiIsomorphicOver A B) (g : T → S) :
    QuasiIsomorphicOver ⟨A.1, A.2 ∘ g⟩ ⟨B.1, B.2 ∘ g⟩ := by
  induction h with
  | rel A B h => exact .rel _ _ (h.imp fun _ h => ⟨h.1, fun t => h.2 (g t)⟩)
  | refl A => exact .refl _
  | symm A B _ h => exact .symm _ _ h
  | trans A B C _ _ h h' => exact .trans _ _ _ h h'

end FurtherNotions.OpenCategory

end
