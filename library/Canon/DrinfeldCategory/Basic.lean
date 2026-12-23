import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Canon.Lemmas.FormalHom.Coordinates

/-!
# Topologically free modules of a Lie algebra over `k[[ℏ]]`

A module of a Lie algebra `g` over `k[[ℏ]]` is a `k[[ℏ]]`-module on which `g` acts by
`k[[ℏ]]`-linear endomorphisms, a bracket as a commutator.  It is topologically free when the
underlying `k[[ℏ]]`-module is, up to isomorphism, the module `V[[ℏ]]` of formal series with
coefficients in a free `k`-module `V`.  This file defines these modules in that form, and their
category.

A `k[[ℏ]]`-linear map from `V[[ℏ]]` to `W[[ℏ]]` is a series `∑ fₙ ℏⁿ` of `k`-linear maps
`fₙ : V → W`; in particular the `k[[ℏ]]`-linear endomorphisms of `V[[ℏ]]` form the ring of power
series over the endomorphism ring of `V`.  The action of an element `x` of `g` is in this way a
power series `ρ x` of endomorphisms of `V`, and the module is determined by `V` and the Lie
algebra homomorphism `ρ`.

## Main definitions

* `TopologicallyFreeLieModule k g`: the type of such modules.
* `TopologicallyFreeLieModule.ρ`: the action of `g`, as power series of endomorphisms of `V`.
* `TopologicallyFreeLieModule.Hom`: the `g`-equivariant series of `k`-linear maps.
* the category structure, in which composition is the Cauchy product of series.
-/

universe u

open CategoryTheory

attribute [local instance] LieRing.ofAssociativeRing

/-- A module of the Lie algebra `g` over `k[[ℏ]]` that is topologically free as a
`k[[ℏ]]`-module: the module `V[[ℏ]]` of formal series with coefficients in a free `k`-module
`V`, with an action of `g` by `k[[ℏ]]`-linear endomorphisms that is `k`-linear in the element of
`g` and sends a bracket to the commutator.

Convention: `k` is a commutative ring, over a field any module `V` is free; a topologically free `k[[ℏ]]`-module is taken in its standard form `V[[ℏ]]`, to which each one is isomorphic.

See more: egno-tensor-categories p.285 -/
structure TopologicallyFreeLieModule (k : Type u) [CommRing k] (g : Type u) [LieRing g]
    [LieAlgebra k g] where
  /-- The `k`-module of coefficients; the underlying `k[[ℏ]]`-module is `V[[ℏ]]`. -/
  V : Type u
  /-- `V` is an additive group. -/
  [addCommGroup : AddCommGroup V]
  /-- `V` is a `k`-module. -/
  [module : Module k V]
  /-- `V` is free over `k`. -/
  [free : Module.Free k V]
  /-- The action of `g` on `V[[ℏ]]` by `k[[ℏ]]`-linear endomorphisms. -/
  toEnd : g →+ Module.End (PowerSeries k) (FormalHom.Series V)
  /-- The action is homogeneous: `c • x` acts as `c` times the action of `x`. -/
  toEnd_smul : ∀ (c : k) (x : g), toEnd (c • x) = (PowerSeries.C c : PowerSeries k) • toEnd x
  /-- A bracket acts as the commutator. -/
  toEnd_lie : ∀ x y : g, toEnd ⁅x, y⁆ = toEnd x * toEnd y - toEnd y * toEnd x

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

instance instAddCommGroup (X : TopologicallyFreeLieModule k g) : AddCommGroup X.V :=
  X.addCommGroup

instance instModule (X : TopologicallyFreeLieModule k g) : Module k X.V :=
  X.module

instance instFree (X : TopologicallyFreeLieModule k g) : Module.Free k X.V :=
  X.free

/-- The action of the Lie algebra `g` on `V[[ℏ]]`, as power series of endomorphisms of `V`: the
series `ρ x = ∑ aₙ ℏⁿ` is the one whose `k[[ℏ]]`-linear endomorphism of `V[[ℏ]]`, which sends
`v` in `V` to `∑ aₙ(v) ℏⁿ`, is the action of `x`. -/
noncomputable def ρ (X : TopologicallyFreeLieModule k g) :
    g →ₗ⁅k⁆ PowerSeries (Module.End k X.V) where
  toFun x := FormalHom.Series.endEquiv.symm (X.toEnd x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by
    rw [X.toEnd_smul, RingHom.id_apply, RingEquiv.symm_apply_eq,
      FormalHom.Series.endEquiv_smul, RingEquiv.apply_symm_apply]
  map_lie' {x y} := by
    rw [X.toEnd_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]

theorem ρ_apply (X : TopologicallyFreeLieModule k g) (x : g) :
    X.ρ x = FormalHom.Series.endEquiv.symm (X.toEnd x) :=
  rfl

/-- A series `f` of `k`-linear maps from `V` to `W` is equivariant: it intertwines the actions of
every element of `g`. -/
def IsEquivariant (X Y : TopologicallyFreeLieModule k g) (f : ℕ → (X.V →ₗ[k] Y.V)) : Prop :=
  ∀ x : g, FormalHom.comp f (FormalHom.ofSeries (X.ρ x)) =
    FormalHom.comp (FormalHom.ofSeries (Y.ρ x)) f

theorem isEquivariant_id (X : TopologicallyFreeLieModule k g) :
    IsEquivariant X X (FormalHom.const LinearMap.id) := fun x => by
  rw [FormalHom.const_id_comp, FormalHom.comp_const_id]

theorem isEquivariant_comp {X Y Z : TopologicallyFreeLieModule k g}
    {f : ℕ → (X.V →ₗ[k] Y.V)} {f' : ℕ → (Y.V →ₗ[k] Z.V)} (hf : IsEquivariant X Y f)
    (hf' : IsEquivariant Y Z f') : IsEquivariant X Z (FormalHom.comp f' f) := fun x => by
  rw [FormalHom.comp_assoc, hf x, ← FormalHom.comp_assoc, hf' x, FormalHom.comp_assoc]

/-- The morphisms of topologically free `g`-modules from `V[[ℏ]]` to `W[[ℏ]]`: the series
`∑ fₙ ℏⁿ` of `k`-linear maps `fₙ : V → W` that intertwine the actions of `g`. -/
def Hom (X Y : TopologicallyFreeLieModule k g) : Type u :=
  {f : ℕ → (X.V →ₗ[k] Y.V) // IsEquivariant X Y f}

/-- The category of topologically free `g`-modules: the identity is the constant series of the
identity map and composition is the Cauchy product of series. -/
instance category : Category.{u} (TopologicallyFreeLieModule k g) where
  Hom X Y := Hom X Y
  id X := ⟨FormalHom.const LinearMap.id, isEquivariant_id X⟩
  comp f f' := ⟨FormalHom.comp f'.1 f.1, isEquivariant_comp f.2 f'.2⟩
  id_comp f := Subtype.ext (FormalHom.comp_const_id f.1)
  comp_id f := Subtype.ext (FormalHom.const_id_comp f.1)
  assoc f f' f'' := Subtype.ext (FormalHom.comp_assoc f''.1 f'.1 f.1).symm

end TopologicallyFreeLieModule
