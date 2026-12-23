import Canon.AlgebraicGeometry.Spectral.Pi0Algebra

/-!
# The ring of path components of an algebra over an ordinary ring

The path components of an algebra over an ordinary commutative ring `k` among the `E∞` ring spaces
are a commutative algebra over `k`, since `k` is the ring of its own path components.

## Main definitions

* `ComplementaryLemmas.Spectral.pi0Ring`: the ring `π₀B` of an algebra `B` over `k`.
* `ComplementaryLemmas.Spectral.pi0Algebra P k`: the functor from the algebras over `k` among the `E∞` ring
  spaces to the ordinary ones, `B ↦ π₀B`.
-/

universe u

open CategoryTheory EInfinityRingSpace

noncomputable section

namespace ComplementaryLemmas.Spectral

variable {P : Operad.EInfinityPair.{u}} {k : Type u} [CommRing k] (B : Under (ofCommRing P k))

/-- The path components of an algebra over `k`. -/
abbrev Components : Type u := PathComponents (discretePi0 P k) B

instance : Algebra k (Components B) :=
  ((pathComponentsFunctor (discretePi0 P k)).obj B).algebra

/-- **The ring `π₀B`** of an algebra `B` over an ordinary ring. -/
def pi0Ring : B.right.Pi0Ring where
  ring := .of (Components B)
  equiv := Equiv.refl _
  map_add _ _ := rfl
  map_mul _ _ := rfl

variable (P k) in
/-- **The functor `π₀`** from the algebras over an ordinary ring `k` to the ordinary algebras. -/
abbrev pi0Algebra : Under (ofCommRing P k) ⥤ CommAlgCat.{u} k :=
  pathComponentsFunctor (discretePi0 P k)

variable {B} in
/-- A map of algebras over `k`, on path components. -/
def componentsMap {B' : Under (ofCommRing P k)} (f : B ⟶ B') : Components B →ₐ[k] Components B' :=
  ((pi0Algebra P k).map f).hom

end ComplementaryLemmas.Spectral
