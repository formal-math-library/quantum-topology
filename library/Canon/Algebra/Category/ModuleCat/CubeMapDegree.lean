/-
Graded maps of cubes of graded modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# Graded maps of cubes of graded modules

For a set `I`, an `I`-cube of modules over a ring `R` is a functor from the finite subsets of
`I`, ordered by inclusion, to `R`-modules.  It is a cube over the graded `R`-modules when every
module at a vertex is graded by the integers and every structure map is a graded map.  A map of
such cubes can raise the degree by a fixed integer at every vertex.

## Main definitions

* `ModuleCat.IsGradedCube`: a cube of modules, with a family of submodules of each of its values,
  is a cube over the graded modules.
* `ModuleCat.IsCubeMapOfDegree`: a map of cubes over the graded modules is graded of degree `i`.
-/

open CategoryTheory

universe u v w

namespace ModuleCat

variable {R : Type u} [Ring R] {I : Type v}

/-- The cube `V` of `R`-modules, with the submodules `𝓥 L n` of its values, is an `I`-cube over
the graded `R`-modules and their graded maps: every module `V(L)` is the direct sum of the
submodules `𝓥 L n`, its homogeneous parts, and every structure map `V(L) → V(L')` is a graded
map, that is, for one integer `d` it carries the homogeneous part of degree `n` of `V(L)` into
the homogeneous part of degree `n + d` of `V(L')`, for every `n`. -/
def IsGradedCube (V : Finset I ⥤ ModuleCat.{w} R) (𝓥 : ∀ L, ℤ → Submodule R (V.obj L)) : Prop :=
  (∀ L, DirectSum.IsInternal (𝓥 L)) ∧
    ∀ {L L' : Finset I} (f : L ⟶ L'), ∃ d : ℤ, ∀ (n : ℤ) (x : V.obj L),
      x ∈ 𝓥 L n → (V.map f).hom x ∈ 𝓥 L' (n + d)

/-- A map of `I`-cubes over the graded `R`-modules is graded of degree `i`.

Here an `I`-cube `V` is a functor from the finite subsets `L` of `I` to `R`-modules, the module
`V(L)` is graded by the integers with `𝓥 L n` its homogeneous part of degree `n`, and the
structure maps of the cube are graded maps (`ModuleCat.IsGradedCube`); likewise for `W`.  A map
of cubes `ψ : V ⟶ W` is a natural transformation: an `R`-linear map `ψ(L) : V(L) → W(L)` for
every `L`, compatible with the structure maps.  It is graded of degree `i` when, for every `L`,
the component `ψ(L)` has degree `i`, that is, it carries the homogeneous part of degree `n` of
`V(L)` into the homogeneous part of degree `n + i` of `W(L)`, for every integer `n`.

Convention: a graded map raises degrees by one fixed integer, as the morphisms of the source's `R`-mod do; `I` need not be finite (the vertices are its finite subsets); for families that are not gradings with graded structure maps, a case outside the source, the proposition is false.

See more: standard textbooks -/
def IsCubeMapOfDegree {V W : Finset I ⥤ ModuleCat.{w} R}
    (𝓥 : ∀ L, ℤ → Submodule R (V.obj L)) (𝓦 : ∀ L, ℤ → Submodule R (W.obj L)) (ψ : V ⟶ W)
    (i : ℤ) : Prop :=
  IsGradedCube V 𝓥 ∧ IsGradedCube W 𝓦 ∧
    ∀ (L : Finset I) (n : ℤ) (x : V.obj L), x ∈ 𝓥 L n → (ψ.app L).hom x ∈ 𝓦 L (n + i)

end ModuleCat
