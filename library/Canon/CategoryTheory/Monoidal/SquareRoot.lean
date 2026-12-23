import Mathlib.CategoryTheory.Monoidal.Rigid.Basic


universe v u

namespace CategoryTheory

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A square root of the object `K` of a monoidal category: an object `root` together with an
isomorphism `iso` from the tensor square `root ⊗ root` to `K`.

See more: standard textbooks -/
structure SquareRoot (K : C) where
  root : C
  iso : root ⊗ root ≅ K

namespace SquareRoot

variable {K : C}

def threeHalves (θ : SquareRoot K) : C :=
  θ.root ⊗ (θ.root ⊗ θ.root)

def negHalf (θ : SquareRoot K) [HasRightDual θ.root] : C :=
  (θ.root)ᘁ

/-- The square root `(𝟙, λ)` of the unit object of a monoidal category.

See more: standard textbooks
Convention: a fact about monoidal categories only; no curve or canonical bundle is involved. -/
def unit : SquareRoot (𝟙_ C) where
  root := 𝟙_ C
  iso := λ_ (𝟙_ C)

/-- A square root of `K` carried along an isomorphism `K ≅ K'` to a square root of `K'` with the
same underlying object.

See more: standard textbooks
Convention: a fact about monoidal categories only; no curve or canonical bundle is involved. -/
def ofIso {K' : C} (θ : SquareRoot K) (e : K ≅ K') : SquareRoot K' where
  root := θ.root
  iso := θ.iso ≪≫ e



@[simp]
lemma threeHalves_def (θ : SquareRoot K) : θ.threeHalves = θ.root ⊗ (θ.root ⊗ θ.root) := rfl

@[simp]
lemma negHalf_def (θ : SquareRoot K) [HasRightDual θ.root] : θ.negHalf = (θ.root)ᘁ := rfl

end SquareRoot

end MonoidalCategory

end CategoryTheory
