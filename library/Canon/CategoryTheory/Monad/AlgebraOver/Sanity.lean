import Canon.CategoryTheory.Monad.AlgebraOver
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Data.List.Monad
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Tests for the category `CategoryTheory.Monad.Alg.eilenbergMoore` of algebras over a monad

* The category of algebras is equivalent to Mathlib's Eilenberg–Moore category
  `CategoryTheory.Monad.Algebra`, by functors that change neither the object nor the structure
  morphism.
* Free algebras `(C X, μ_X)`; the structure morphism of an algebra is a morphism of algebras from
  the free algebra on its object.
* Over the identity monad the structure morphism of an algebra is the identity.
* The list monad on types: every monoid is an algebra by the product of a list, and every
  algebra is a monoid under `x * y = ξ [x, y]` with unit `ξ []`, the structure map being the
  product of a list for that monoid.
* Non-examples over the list monad: a constant map and the length of a list (the unit condition
  fails), the first entry of a list (the associativity condition fails).
* Morphisms over the list monad: the morphisms between the algebras of two monoids are the
  homomorphisms of monoids; squaring is an endomorphism of the natural numbers under
  multiplication, a constant map and `n ↦ n + 1` are not.
-/

namespace CategoryTheory.Monad.Alg

universe v u

open CategoryTheory

section General

variable {J : Type u} [Category.{v} J] {C : Monad J}

/-- The identity morphism of an algebra is the identity of its object. -/
theorem id_f (A : Alg C) : Hom.f (𝟙 A) = 𝟙 A.X :=
  rfl

/-- Morphisms of algebras are composed as in `J`. -/
theorem comp_f {A B D : Alg C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    Hom.f (φ ≫ ψ) = Hom.f φ ≫ Hom.f ψ :=
  rfl

/-- The free algebra `(C X, μ_X)` on an object `X`. -/
def free (C : Monad J) (X : J) : Alg C where
  X := (C : J ⥤ J).obj X
  ξ := C.μ.app X
  unit := C.left_unit X
  assoc := C.assoc X

/-- The structure morphism of an algebra `(X, ξ)` is a morphism of algebras from the free
algebra on `X`: this is the associativity condition. -/
def structureHom (A : Alg C) : free C A.X ⟶ A :=
  ⟨A.ξ, A.assoc.symm⟩

/-- The structure morphism is a retraction of the unit `η_X`. -/
theorem η_comp_structureHom (A : Alg C) : C.η.app A.X ≫ Hom.f (structureHom A) = 𝟙 A.X :=
  A.unit

/-- From algebras over `C` to Mathlib's Eilenberg–Moore algebras: same object, same structure
morphism. -/
def toAlgebra : Alg C ⥤ C.Algebra where
  obj A := { A := A.X, a := A.ξ, unit := A.unit, assoc := A.assoc.symm }
  map φ := { f := φ.f, h := φ.comm.symm }

/-- From Mathlib's Eilenberg–Moore algebras to algebras over `C`. -/
def ofAlgebra : C.Algebra ⥤ Alg C where
  obj A := ⟨A.A, A.a, A.unit, A.assoc.symm⟩
  map φ := ⟨φ.f, φ.h.symm⟩

/-- The two functors are mutually inverse on objects, on the nose. -/
theorem ofAlgebra_toAlgebra_obj (A : Alg C) : ofAlgebra.obj (toAlgebra.obj A) = A :=
  rfl

/-- The two functors are mutually inverse on objects, on the nose. -/
theorem toAlgebra_ofAlgebra_obj (A : C.Algebra) : toAlgebra.obj (ofAlgebra.obj A) = A :=
  rfl

/-- The category of algebras over `C` is equivalent to Mathlib's Eilenberg–Moore category. -/
def equivalenceAlgebra : Alg C ≌ C.Algebra where
  functor := toAlgebra
  inverse := ofAlgebra
  unitIso := NatIso.ofComponents (fun A => Iso.refl A) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents (fun A => Iso.refl A) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  functor_unitIso_comp A := (Category.comp_id _).trans (toAlgebra.map_id A)

/-- The equivalence keeps the underlying object and the structure morphism. -/
theorem equivalenceAlgebra_functor_obj (A : Alg C) :
    (equivalenceAlgebra.functor.obj A).A = A.X ∧ (equivalenceAlgebra.functor.obj A).a = A.ξ :=
  ⟨rfl, rfl⟩

/-- Over the identity monad the structure morphism of an algebra is the identity, so that an
algebra is just an object. -/
theorem ξ_eq_id (A : Alg (Monad.id J)) : A.ξ = 𝟙 A.X :=
  (Category.id_comp A.ξ).symm.trans A.unit

/-- Over the identity monad every morphism of `J` between the objects of two algebras is a
morphism of algebras. -/
theorem comm_of_id (A B : Alg (Monad.id J)) (f : A.X ⟶ B.X) :
    A.ξ ≫ f = ((Monad.id J : Monad J) : J ⥤ J).map f ≫ B.ξ := by
  rw [ξ_eq_id A, ξ_eq_id B]
  exact (Category.id_comp f).trans (Category.comp_id f).symm

end General

/-! ### The list monad -/

section List

/-- The multiplication of the list monad is the concatenation of a list of lists. -/
theorem joinM_eq_flatten {α : Type u} (L : List (List α)) : joinM L = L.flatten := by
  simp [joinM]

/-- The product of the products of the lists in a list of lists is the product of their
concatenation. -/
theorem prod_map_prod {M : Type u} [Monoid M] (L : List (List M)) :
    (L.map List.prod).prod = (joinM L).prod := by
  rw [joinM_eq_flatten, List.prod_flatten]

/-- The structure map of an algebra over the list monad, as a function on lists. -/
def listEval (A : Alg (ofTypeMonad.{u} List)) (l : List A.X) : A.X :=
  ConcreteCategory.hom A.ξ l

/-- A monoid is an algebra over the list monad: the structure map is the product of a list. -/
abbrev ofMonoid (M : Type u) [Monoid M] : Alg (ofTypeMonad List) where
  X := M
  ξ := ↾(List.prod : List M → M)
  unit := by
    ext x
    exact List.prod_singleton
  assoc := by
    ext L
    exact prod_map_prod L

/-- The structure map of the algebra of a monoid is the product of a list. -/
theorem listEval_ofMonoid (M : Type u) [Monoid M] (l : List M) :
    listEval (ofMonoid M) l = l.prod :=
  rfl

/-- The natural numbers under multiplication: the structure map sends `[2, 3, 4]` to `24`. -/
theorem listEval_ofMonoid_nat : listEval (ofMonoid ℕ) ([2, 3, 4] : List ℕ) = (24 : ℕ) :=
  rfl

variable (A : Alg (ofTypeMonad.{u} List))

/-- The unit condition over the list monad: a list with one entry is sent to that entry. -/
theorem listEval_singleton (x : A.X) : listEval A [x] = x :=
  ConcreteCategory.congr_hom A.unit x

/-- The associativity condition over the list monad: evaluating each list of a list of lists and
then the list of results is the same as evaluating the concatenation. -/
theorem listEval_map_listEval (L : List (List A.X)) :
    listEval A (L.map (listEval A)) = listEval A L.flatten := by
  rw [← joinM_eq_flatten]
  exact ConcreteCategory.congr_hom A.assoc L

/-- An algebra over the list monad is a monoid: the operation `x * y = ξ [x, y]` is
associative. -/
theorem listEval_pair_assoc (x y z : A.X) :
    listEval A [listEval A [x, y], z] = listEval A [x, listEval A [y, z]] := by
  have h1 := listEval_map_listEval A [[x, y], [z]]
  have h2 := listEval_map_listEval A [[x], [y, z]]
  simp only [List.map_cons, List.map_nil, listEval_singleton, List.flatten_cons,
    List.flatten_nil, List.cons_append, List.nil_append, List.append_nil] at h1 h2
  rw [h1, h2]

/-- An algebra over the list monad is a monoid: `ξ []` is a left unit. -/
theorem listEval_nil_pair (y : A.X) : listEval A [listEval A [], y] = y := by
  have h := listEval_map_listEval A [[], [y]]
  simpa [listEval_singleton] using h

/-- An algebra over the list monad is a monoid: `ξ []` is a right unit. -/
theorem listEval_pair_nil (x : A.X) : listEval A [x, listEval A []] = x := by
  have h := listEval_map_listEval A [[x], []]
  simpa [listEval_singleton] using h

/-- The structure map is the product of a list for that monoid structure. -/
theorem listEval_cons (x : A.X) (l : List A.X) :
    listEval A (x :: l) = listEval A [x, listEval A l] := by
  have h := listEval_map_listEval A [[x], l]
  simpa [listEval_singleton] using h.symm

/-- The natural numbers are an algebra over the list monad with the product of a list as
structure map. -/
theorem exists_prod :
    ∃ (B : Alg (ofTypeMonad.{0} List)) (e : B.X ≃ ℕ),
      ∀ l : List B.X, e (listEval B l) = (l.map e).prod :=
  ⟨ofMonoid ℕ, Equiv.refl ℕ, fun l => by
    rw [listEval_ofMonoid]
    exact congrArg List.prod (List.map_id l).symm⟩

/-- No algebra over the list monad on a set in bijection with `ℕ` has a constant structure map:
the associativity condition holds and the unit condition fails. -/
theorem not_exists_const :
    ¬ ∃ (B : Alg (ofTypeMonad.{0} List)) (e : B.X ≃ ℕ),
      ∀ l : List B.X, e (listEval B l) = 0 := by
  rintro ⟨B, e, h⟩
  have h1 := h [e.symm 1]
  rw [listEval_singleton, Equiv.apply_symm_apply] at h1
  exact absurd h1 (by decide)

/-- No algebra over the list monad on a set in bijection with `ℕ` has the length of a list as
its structure map: the unit condition fails. -/
theorem not_exists_length :
    ¬ ∃ (B : Alg (ofTypeMonad.{0} List)) (e : B.X ≃ ℕ),
      ∀ l : List B.X, e (listEval B l) = l.length := by
  rintro ⟨B, e, h⟩
  have h1 := h [e.symm 0]
  rw [listEval_singleton, Equiv.apply_symm_apply] at h1
  simp at h1

/-- No algebra over the list monad on a set in bijection with `ℕ` sends a list to its first
entry, and the empty list to `0`: the unit condition holds and the associativity condition
fails. -/
theorem not_exists_head :
    ¬ ∃ (B : Alg (ofTypeMonad.{0} List)) (e : B.X ≃ ℕ),
      ∀ l : List B.X, e (listEval B l) = (l.map e).headD 0 := by
  rintro ⟨B, e, h⟩
  have h1 := h [listEval B [], e.symm 1]
  rw [listEval_nil_pair, Equiv.apply_symm_apply] at h1
  have h2 := h []
  simp [h2] at h1

/-! ### Morphisms of algebras over the list monad -/

/-- A morphism of algebras over the list monad commutes with the structure maps: the image of
the value of a list is the value of the list of images. -/
theorem hom_listEval {A B : Alg (ofTypeMonad.{u} List)} (φ : A ⟶ B) (l : List A.X) :
    ConcreteCategory.hom φ.f (listEval A l) = listEval B (l.map (ConcreteCategory.hom φ.f)) :=
  ConcreteCategory.congr_hom φ.comm l

/-- A homomorphism of monoids is a morphism of the algebras of the two monoids. -/
def ofMonoidHom {M N : Type u} [Monoid M] [Monoid N] (g : M →* N) : ofMonoid M ⟶ ofMonoid N :=
  ⟨↾g, by
    ext l
    exact map_list_prod g l⟩

/-- The underlying map of the morphism of a homomorphism of monoids is the homomorphism. -/
theorem ofMonoidHom_f {M N : Type u} [Monoid M] [Monoid N] (g : M →* N) (x : M) :
    ConcreteCategory.hom (ofMonoidHom g).f x = g x :=
  rfl

/-- Conversely a morphism between the algebras of two monoids preserves products. -/
theorem hom_ofMonoid_mul {M N : Type u} [Monoid M] [Monoid N] (φ : ofMonoid M ⟶ ofMonoid N)
    (x y : M) :
    ConcreteCategory.hom φ.f (x * y) = ConcreteCategory.hom φ.f x * ConcreteCategory.hom φ.f y := by
  have h := hom_listEval φ [x, y]
  simpa [listEval_ofMonoid] using h

/-- And it preserves the unit element. -/
theorem hom_ofMonoid_one {M N : Type u} [Monoid M] [Monoid N] (φ : ofMonoid M ⟶ ofMonoid N) :
    ConcreteCategory.hom φ.f (1 : M) = 1 := by
  have h := hom_listEval φ []
  simpa [listEval_ofMonoid] using h

/-- Squaring is an endomorphism of the algebra of the natural numbers under multiplication. -/
theorem exists_hom_sq :
    ∃ φ : ofMonoid ℕ ⟶ ofMonoid ℕ, ∀ n : ℕ, ConcreteCategory.hom φ.f n = n ^ 2 :=
  ⟨ofMonoidHom (powMonoidHom 2), fun _ => rfl⟩

/-- The constant map `0` is no endomorphism of the algebra of the natural numbers under
multiplication: a morphism of algebras sends `1`, the value of the empty list, to `1`. -/
theorem not_exists_hom_const :
    ¬ ∃ φ : ofMonoid ℕ ⟶ ofMonoid ℕ, ∀ n : ℕ, ConcreteCategory.hom φ.f n = 0 := by
  rintro ⟨φ, h⟩
  have h1 := hom_ofMonoid_one φ
  rw [h] at h1
  exact absurd h1 (by decide)

/-- The map `n ↦ n + 1` is no endomorphism of that algebra either. -/
theorem not_exists_hom_succ :
    ¬ ∃ φ : ofMonoid ℕ ⟶ ofMonoid ℕ, ∀ n : ℕ, ConcreteCategory.hom φ.f n = n + 1 := by
  rintro ⟨φ, h⟩
  have h1 := hom_ofMonoid_one φ
  rw [h] at h1
  exact absurd h1 (by decide)

end List

end CategoryTheory.Monad.Alg
