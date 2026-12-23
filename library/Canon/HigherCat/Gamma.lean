import Canon.HigherCat.NFold
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Symmetric monoidal n-fold Segal spaces as Γ-objects

Segal's category `Γ` of the finite pointed sets `⟨m⟩ = {0, …, m}`, and symmetric monoidal n-fold
Segal spaces as functors out of `Γ` whose Segal maps are levelwise weak equivalences.

## Main definitions

* `HigherCat.SegalGamma`: Segal's category `Γ`.
* `HigherCat.SegalGamma.segalMorphism m β`: the Segal morphism `γ_β : ⟨m⟩ ⟶ ⟨1⟩`.
* `HigherCat.IsSymmetricMonoidal A`: a functor from `Γ` to n-uple simplicial spaces is a
  symmetric monoidal n-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

/-- Segal's category `Γ`: the full subcategory of pointed sets on the sets
`⟨m⟩ = {0, …, m}` pointed at `0`, one for each natural number `m`. An object is a natural
number `m`; a morphism from `m` to `k` is a function `Fin (m + 1) → Fin (k + 1)` sending `0`
to `0`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.21
Convention: the object `m` stands for the pointed set `⟨m⟩ = {0, …, m}` with base point `0`, carried by `Fin (m + 1)`; a morphism is a base-point-preserving function between these sets. -/
@[implicit_reducible]
def SegalGamma : Type :=
  InducedCategory Pointed.{0} fun m : ℕ => (⟨Fin (m + 1), 0⟩ : Pointed)
deriving Category

/-- The Segal morphism `γ_β : ⟨m⟩ ⟶ ⟨1⟩` for `1 ≤ β ≤ m`: it sends `β` to `1` and every other
element to the base point `0`. The index `β : Fin m` stands for the element `β + 1` of `⟨m⟩`. -/
def SegalGamma.segalMorphism (m : ℕ) (β : Fin m) :
    @Quiver.Hom SegalGamma _ m (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j => (if j.val = β.succ.val then 1 else 0 : Fin _)
      map_point := if_neg (Nat.succ_ne_zero β.val).symm }

variable {n : ℕ}

/-- A functor `A` from Segal's category `Γ` to n-uple simplicial spaces is a symmetric monoidal
n-fold Segal space when every value `A⟨m⟩` is an n-fold Segal space and, for every `m`, the map
from `A⟨m⟩` to the `m`-fold product of `A⟨1⟩` with itself induced by the `m` Segal morphisms
is a levelwise weak homotopy equivalence. The n-fold Segal space underlying `A` is `A⟨1⟩`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: Definition 3.3 with values only asked to be n-fold Segal spaces (Remark 3.5); the Segal maps are levelwise weak equivalences, as for complete n-fold Segal spaces (Remark 2.13); for values that are not complete this is stricter than Dwyer–Kan equivalence; completeness is `IsCompleteNFoldSegal`. -/
def IsSymmetricMonoidal (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  (∀ m : SegalGamma, IsNFoldSegal (A.obj m)) ∧
    ∀ (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsWeakEquivalence
        (Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app k)

end HigherCat
