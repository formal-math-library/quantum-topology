/-
The first Pontryagin class of a real vector bundle.
-/
import Canon.FurtherNotions.Complexification
import Canon.FurtherNotions.IntegralChernClass
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.VectorBundle.Hom

/-!
# The first Pontryagin class

The first Pontryagin class of a real vector bundle `E` over a space `B` is
`p₁(E) = -c₂(E ⊗ ℂ)`, a class of `H^4(B; ℤ)`.

## Main definition

* `ComparisonTheorems.FramingNumber.IsFirstPontryaginClass`: the first Pontryagin class of a real vector
  bundle.
-/

open AlgebraicTopology Bundle

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- A class `p` of `H^4(B; ℤ)` is the **first Pontryagin class** `p₁(E)` of the real vector bundle
`E` over `B`: it is minus the second Chern class of the complexification `E ⊗ ℂ`.

See more: standard textbooks
Convention: `p₁(E) = -c₂(E ⊗ ℂ)`, as in Milnor and Stasheff; the fibre `E_b ⊗ ℂ` is the space of the real linear maps from the dual of `E_b` to `ℂ`; a relation, as existence and uniqueness are theorems. -/
def IsFirstPontryaginClass {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] (p : singularCohomologyB ℤ B ℤ 4) : Prop :=
  IsChernClass (Complexified F) (fun b => Complexified (E b)) 2 (-p)

end ComparisonTheorems.FramingNumber
