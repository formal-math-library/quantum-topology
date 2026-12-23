import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingProduct
import Mathlib.CategoryTheory.Category.Cat

/-!
# The category `ᵗˢA` as a category

The natural numbers as objects and the top-substantial series as morphisms form a category for
the composition by gluing in all ways. The juxtaposition is added in
`Canon.FiniteTypeFoundations.JacobiCategory.Category`.

## Main definitions

* `TsACat.category`: the category structure on the natural numbers, in the guise of `TsAObj k`.
* `TsACat k`: the category, bundled with its objects.
-/

noncomputable section

namespace FiniteTypeFoundations

open CategoryTheory

universe u

/-- The objects of the category `ᵗˢA` over `k`: the natural numbers, kept apart from `ℕ` so that
the category does not sit on it. -/
def TsAObj (k : Type u) [CommRing k] [Algebra ℚ k] : Type :=
  ℕ

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The object with the number `n`. -/
abbrev TsAObj.of (n : ℕ) : TsAObj k :=
  n

/-- The number of an object. -/
abbrev TsAObj.genus (a : TsAObj k) : ℕ :=
  a

/-- Objects with equal numbers are equal. -/
theorem TsAObj.ext {a b : TsAObj k} (h : a.genus = b.genus) : a = b :=
  h

/-- The category `ᵗˢA` of top-substantial Jacobi diagrams: the objects are the natural numbers, the
morphisms from `g` to `f` are the top-substantial series `TsA k g f`, two of them are composed by
gluing in all ways, and the identity of `g` is the exponential of the struts from `i⁺` to `i⁻`.

See more: chm-functorial-lmo-invariant p.21
Convention: the objects are natural numbers, kept as a type of their own; the composite `x ∘ y` of the source is `y ≫ x`; the coefficients contain the rational numbers. -/
abbrev TsACat.category : Category.{max 1 u} (TsAObj k) where
  Hom a b := TsA k a.genus b.genus
  id a := TsA.id k a.genus
  comp y x := TsA.comp x y
  id_comp x := TsA.comp_id x
  comp_id x := TsA.id_comp x
  assoc z y x := (TsA.comp_assoc x y z).symm

instance TsAObj.instCategory : Category.{max 1 u} (TsAObj k) :=
  TsACat.category

/-- **The category `ᵗˢA`** of top-substantial Jacobi diagrams over `k`: the natural numbers with
the series `TsA k g f` as morphisms from `g` to `f`, as in `TsACat.category`.

See more: chm-functorial-lmo-invariant p.21
Convention: bundled with its objects, so that functors to it can be named; `x ∘ y` is `y ≫ x`. -/
def TsACat (k : Type u) [CommRing k] [Algebra ℚ k] : Cat.{max 1 u, 0} :=
  @Cat.of (TsAObj k) TsACat.category

end FiniteTypeFoundations

end
