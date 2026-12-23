/-
Local Lagrangian classical field theories: fields and an action, both local under gluing.
-/
import Canon.FieldTheory.FieldAssignment
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Classical field theories

A classical field theory, in the form of a local Lagrangian theory, has a space of fields and a
complex-valued action for every spacetime, a space of fields for every closed manifold of one
dimension less, and for a bordism the restrictions of its fields to the incoming and the outgoing
boundary.  Both are local: the fields on a bordism glued from two pieces are the fibre product of
the fields on the pieces, and the action of a field on the glued bordism is the sum of the actions
of its two restrictions.

## Main definitions

* `BordismB.ClassicalFieldTheory 𝒢 J`: a classical field theory on the spacetimes of the class `𝒢`,
  whose spaces of fields are stacks for the topology `J`.
-/

universe v' u' v u w

open CategoryTheory Limits
open FurtherNotions (SpacetimeClass mapFiber)

namespace BordismB

set_option linter.checkUnivs false in
/-- A **classical field theory** in dimension `m + 1`, as a local Lagrangian theory, on a class `𝒢`
of spacetimes: an assignment of fields (`BordismB.FieldAssignment`), which gives a stack of fields
to every spacetime and to every closed manifold of dimension `m` in the class, with the restrictions
of the fields on a bordism to its incoming and outgoing boundary, the fields on a glued bordism
being the fibre product of the fields on its two pieces; and for every spacetime `X` the
**classical action** `action X`, a complex-valued function of the fields on `X`, with the same value
on isomorphic fields.  The action is local: for a bordism `Z` glued from `X` and `X'` and every
field `Φ` on `Z`,

`action Z Φ = action X (r Φ) + action X' (r' Φ)`,

where `r Φ` and `r' Φ` are the restrictions of `Φ` to `X` and to `X'`, the two projections of the
fibre product.  No action is given to the closed manifolds of dimension `m`.

Structure on the spacetimes, such as a metric, belongs to the class `𝒢` and does not count among the
fields.  A composite of `X` and `X'` is any bordism glued from them, and both locality laws hold for
each.  The action is a function of single fields: nothing is asked of it on families of fields.  The
dimension `0` is left out.

See more: freed-remarks-chern-simons p.8
See more: freed-remarks-chern-simons p.9
Convention: `n = m + 1`, so `n ≥ 1`. Manifolds are smooth, and the collars of a bordism give the arrows of time. A field on `X` is an object of the stack `fields X` over one point, the terminal object of the site; objects over `U` are families of fields. The action is constant on isomorphism classes. -/
structure ClassicalFieldTheory {m : ℕ} (𝒢 : SpacetimeClass.{w} m) {𝒮 : Type u} [Category.{v} 𝒮]
    [HasTerminal 𝒮] (J : GrothendieckTopology 𝒮) extends FieldAssignment.{v', u'} 𝒢 J where
  /-- The classical action of a field on a spacetime. -/
  action (X : 𝒢.Spacetime) : (fields X).p.Fiber (⊤_ 𝒮) → ℂ
  /-- Isomorphic fields have the same action. -/
  action_eq_of_hom (X : 𝒢.Spacetime) {Φ Ψ : (fields X).p.Fiber (⊤_ 𝒮)} :
    (Φ ⟶ Ψ) → action X Φ = action X Ψ
  /-- Locality of the action: the action of a field on a glued bordism is the sum of the actions of
  its restrictions to the two pieces. -/
  action_gluing {Y₀ Y₁ Y₂ : 𝒢.Boundary} {X : 𝒢.Bordism Y₀ Y₁} {X' : 𝒢.Bordism Y₁ Y₂}
    {Z : 𝒢.Bordism Y₀ Y₂} (g : 𝒢.Gluing X X' Z) (Φ : (fields (𝒢.spacetime Z)).p.Fiber (⊤_ 𝒮)) :
    action (𝒢.spacetime Z) Φ =
      action (𝒢.spacetime X) ((mapFiber (restrictLeft g) _).obj Φ) +
        action (𝒢.spacetime X') ((mapFiber (restrictRight g) _).obj Φ)

end BordismB
