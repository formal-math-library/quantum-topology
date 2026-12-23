import Mathlib.Algebra.Group.Hom.Instances

/-!
# Graded modules over the Frobenius algebra of Khovanov homology

The Frobenius algebra `A` of Khovanov homology is the free module of rank two over the
polynomial ring `ℤ[c]` with basis `1`, `X`, where `1` is the unit and `X² = 0`.  With `X` in
degree `-2` and `c` in degree `2`, a graded module over `A` is a family of abelian groups `Mᵢ`
indexed by the integers on which `X` lowers the degree by two and `c` raises it by two.

## Main definitions

* `Khovanov.GradedFrobeniusModule`: the graded `A`-modules.
-/

universe u

namespace Khovanov

/-- A graded `A`-module, for the Frobenius algebra `A` of Khovanov homology: a `ℤ`-graded
abelian group `M = ⊕ᵢ Mᵢ` with, for every integer `i`, homomorphisms `X : Mᵢ → Mᵢ₋₂` and
`c : Mᵢ → Mᵢ₊₂` of abelian groups such that `X c = c X` and `X X = 0`.

The graded abelian group is given by its components `Mᵢ`.  The degrees are recorded by proofs:
`X h` maps `Mᵢ` to `Mⱼ` when `h : j + 2 = i`, and `c h` maps `Mᵢ` to `Mⱼ` when `h : i + 2 = j`.

See more: standard textbooks -/
structure GradedFrobeniusModule where
  /-- The component `Mᵢ` of degree `i`. -/
  component : ℤ → Type u
  /-- Each component is an abelian group. -/
  [addCommGroup : ∀ i, AddCommGroup (component i)]
  /-- The action of `X`, from degree `i` to degree `i - 2`. -/
  X : ∀ {i j : ℤ}, j + 2 = i → component i →+ component j
  /-- The action of `c`, from degree `i` to degree `i + 2`. -/
  c : ∀ {i j : ℤ}, i + 2 = j → component i →+ component j
  /-- `X` and `c` commute: on `Mᵢ`, going up by `c` and down by `X` is going down by `X` and up
  by `c`. -/
  X_comp_c : ∀ {i j k : ℤ} (hj : i + 2 = j) (hk : k + 2 = i),
    (X hj).comp (c hj) = (c hk).comp (X hk)
  /-- `X` composed with itself is zero. -/
  X_comp_X : ∀ {i j k : ℤ} (hj : j + 2 = i) (hk : k + 2 = j), (X hk).comp (X hj) = 0

/-- The components of a graded `A`-module are abelian groups. -/
instance GradedFrobeniusModule.instAddCommGroupComponent (M : GradedFrobeniusModule.{u}) (i : ℤ) :
    AddCommGroup (M.component i) :=
  M.addCommGroup i

end Khovanov
