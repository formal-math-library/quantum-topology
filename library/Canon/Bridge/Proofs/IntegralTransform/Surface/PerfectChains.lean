import Canon.Bridge.Proofs.IntegralTransform.Surface.ChainPerfect

/-!
# Chains of simplices of bordisms in perfect stacks over the base

The perfect stacks over a stack `S` form a full subcategory of the stacks over `S`, and
for perfect `X` and `S` the mapping stacks of a chain of simplices of bordisms lie in it.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Corollary 6.8.

## Main definitions

* `DerivedGeometry.SurfaceTFT.PerfectOver S`, `DerivedGeometry.SurfaceTFT.perfectStacks`.
-/

universe u w

open CategoryTheory Opposite InfinityCat IntegralTransform.Surface

noncomputable section

namespace DerivedGeometry.SurfaceTFT

open Prestack

variable {k : Type u} [CommRing k]

/-- The perfect stacks over `S`. -/
def isPerfectOver (S : Prestack k) : ObjectProperty (Over S) := fun Y => IsPerfectQC Y.left

/-- The category of perfect stacks over `S`. -/
abbrev PerfectOver (S : Prestack k) := (isPerfectOver S).FullSubcategory

/-- The stack under a perfect stack over `S`. -/
abbrev PerfectOver.forget (S : Prestack k) : PerfectOver S ⥤ Prestack k :=
  (isPerfectOver S).ι ⋙ Over.forget S

/-- The values of the forgetful functor are perfect. -/
theorem PerfectOver.isPerfectQC {S : Prestack k} (Y : PerfectOver S) :
    IsPerfectQC ((PerfectOver.forget S).obj Y) :=
  Y.property

variable {X S : Prestack k} (f : X ⟶ S) (hX : IsPerfectQC X)
  (hS : IsPerfectQC S) {n N M : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{w}}
  (C : BordChain n V)

/-- **The mapping stacks of a chain, as perfect stacks over the base.** -/
def perfectStacks : (ChainEntry V)ᵒᵖ ⥤ PerfectOver S :=
  (isPerfectOver S).lift (chainStacks f C) (isPerfectQC_chainStacks f hX hS C)

/-- Selection of simplices selects the perfect stacks. -/
theorem perfectStacks_select (h : Fin (M + 1) →o Fin (N + 1)) :
    perfectStacks f hX hS (C.select h) =
      (ChainEntry.select h).monotone.functor.op ⋙ perfectStacks f hX hS C :=
  rfl

end DerivedGeometry.SurfaceTFT
