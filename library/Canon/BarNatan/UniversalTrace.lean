/-
Universal traces on preadditive categories.
-/
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace

/-!
# Universal traces

All traces on a preadditive category factor through one trace, the universal one, whose values form
the trace group of the category.

## Main definitions

* `CategoryTheory.Preadditive.Trace.IsUniversal`: a trace is universal.
-/

universe w v u

namespace CategoryTheory.Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type w} [AddCommGroup A]

/-- A trace `τ` with values in `A` on a preadditive category is **universal** when every trace on
the category factors through `τ`, by exactly one additive map.  Then `A` is the trace group of the
category: the direct sum of the groups of endomorphisms, modulo the trace relation.

See more: bar-natan-tangles-cobordisms p.46 -/
def Trace.IsUniversal (τ : Trace C A) : Prop :=
  ∀ (B : Type w) [AddCommGroup B] (τ' : Trace C B),
    ∃! σ : A →+ B, ∀ (X : C) (f : X ⟶ X), τ'.toFun X f = σ (τ.toFun X f)

end CategoryTheory.Preadditive
