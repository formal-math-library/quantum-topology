import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Graded fibre functors

For a functor `ω` to `k`-modules: gradings natural in the object, monoidal structures that add
degrees, natural endomorphisms that are derivations for a monoidal structure, and the conditions
under which a braided functor makes its source a neutral Tannakian category.
-/

universe u v w t

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C] (ω : C ⥤ ModuleCat.{u} k)

/-- A *grading* by `ι` of a functor `ω` to `k`-modules: for each object `X` submodules
`part X i`, `i : ι`, whose internal direct sum is `ω X`, preserved by the map of every morphism.
Such are the cohomological grading of `H(A) = ⊕ⱼ Hʲ(A)` and its grading by weights.

See more: zhu-intro-affine-grassmannians p.70 -/
structure Grading (ι : Type t) where
  /-- The part of degree `i` of `ω X`. -/
  part (X : C) : ι → Submodule k (ω.obj X)
  /-- The parts are independent. -/
  independent (X : C) : iSupIndep (part X)
  /-- The parts span. -/
  iSup_eq_top (X : C) : iSup (part X) = ⊤
  /-- The map of a morphism preserves each part. -/
  map_mem {X Y : C} (f : X ⟶ Y) {i : ι} {x : ω.obj X} (hx : x ∈ part X i) :
    (ω.map f).hom x ∈ part Y i

variable [MonoidalCategory C] [ω.Monoidal]

/-- The monoidal structure of `ω` *adds degrees* of a grading: the unit of `k` goes to degree `0`
and the product of elements of degrees `i` and `j` has degree `i + j`.

See more: zhu-intro-affine-grassmannians p.70 -/
structure Grading.IsMonoidal {ω : C ⥤ ModuleCat.{u} k} [ω.Monoidal] {ι : Type t} [AddMonoid ι]
    (g : Grading ω ι) : Prop where
  /-- The unit has degree zero. -/
  ε_mem : (LaxMonoidal.ε ω).hom (1 : k) ∈ g.part (𝟙_ C) 0
  /-- Degrees add in products. -/
  μ_mem {X Y : C} {i j : ι} {x : ω.obj X} {y : ω.obj Y} (hx : x ∈ g.part X i)
    (hy : y ∈ g.part Y j) :
    (LaxMonoidal.μ ω X Y).hom (x ⊗ₜ[k] y) ∈ g.part (X ⊗ Y) (i + j)

/-- A natural endomorphism `c` of a monoidal functor `ω` to `k`-modules is a *derivation* when it
kills the unit and `c (x · y) = c x · y + x · c y` for the product `ω X ⊗ ω Y → ω (X ⊗ Y)`.
On a fibre functor these are the elements of the Lie algebra of its automorphism group.

See more: standard notion (Deligne–Milne, Tannakian categories, the Lie algebra of a Tannakian group) -/
structure IsMonoidalDerivation (c : ω ⟶ ω) : Prop where
  /-- The unit is killed. -/
  app_unit : (c.app (𝟙_ C)).hom ((LaxMonoidal.ε ω).hom (1 : k)) = 0
  /-- The Leibniz rule. -/
  app_μ (X Y : C) (x : ω.obj X) (y : ω.obj Y) :
    (c.app (X ⊗ Y)).hom ((LaxMonoidal.μ ω X Y).hom (x ⊗ₜ[k] y)) =
      (LaxMonoidal.μ ω X Y).hom ((c.app X).hom x ⊗ₜ[k] y) +
        (LaxMonoidal.μ ω X Y).hom (x ⊗ₜ[k] (c.app Y).hom y)

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable (k : Type u) [Field k] {C : Type w} [Category.{v} C] [Abelian C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- `ω` makes the `k`-linear abelian category `C`, with its tensor product and commutativity
constraint, a *neutral Tannakian category* over the field `k`: the constraint is symmetric, the
tensor product is `k`-bilinear, every object has a dual, `End 𝟙 = k`, and the symmetric monoidal
functor `ω` to vector spaces is `k`-linear, exact and faithful, with finite-dimensional values.

See more: standard notion (Deligne–Milne, Tannakian categories, Definition 2.19) -/
structure IsNeutralTannakian (ω : C ⥤ ModuleCat.{u} k) [ω.Braided] : Prop where
  /-- The commutativity constraint is symmetric. -/
  symmetry (X Y : C) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)
  /-- The tensor product is additive in each variable. -/
  monoidalPreadditive : MonoidalPreadditive C
  /-- The tensor product is `k`-linear in each variable. -/
  monoidalLinear : letI := monoidalPreadditive; MonoidalLinear k C
  /-- Every object has a dual; as the constraint is symmetric, left and right duals agree. -/
  exists_dual (X : C) : ∃ Y : C, Nonempty (ExactPairing X Y)
  /-- The endomorphisms of the unit are the scalars. -/
  bijective_smul_id_unit : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)
  /-- `ω` is additive. -/
  additive : ω.Additive
  /-- `ω` is `k`-linear. -/
  linear : ω.Linear k
  /-- `ω` is left exact. -/
  preservesFiniteLimits : PreservesFiniteLimits ω
  /-- `ω` is right exact. -/
  preservesFiniteColimits : PreservesFiniteColimits ω
  /-- `ω` is faithful. -/
  faithful : ω.Faithful
  /-- The values of `ω` are finite-dimensional. -/
  finite (X : C) : _root_.Module.Finite k (ω.obj X)

end CategoryTheory.Functor
