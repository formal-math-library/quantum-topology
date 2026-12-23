/-
Pairs of complex Lagrangians with spin structures.
-/
import Canon.FurtherTheory.LagrangianFloer.SpinLagrangian

/-!
# Pairs of complex Lagrangians

## Main definitions

* `FurtherTheory.LagrangianFloer.LagrangianPair n`: the pairs of complex Lagrangians with spin
  structures in a complex symplectic manifold of dimension `2n`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- Two complex Lagrangians `L₀` and `L₁` with spin structures in a complex symplectic manifold
`(M, σ)` of dimension `2n`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.25 -/
structure LagrangianPair (n : ℕ) where
  /-- The manifold `M`. -/
  {ambient : Type}
  [topologicalSpace : TopologicalSpace ambient]
  [t2Space : T2Space ambient]
  [chartedSpace : ChartedSpace (Coord n × Coord n) ambient]
  [isManifold : IsManifold 𝓘(ℂ, Coord n × Coord n) ω ambient]
  /-- The symplectic form `σ`. -/
  {form : (x : ambient) → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}
  {isSymplectic : Manifold.IsHolomorphicSymplecticForm form}
  /-- The Lagrangian `L₀`. -/
  fst : SpinLagrangian isSymplectic
  /-- The Lagrangian `L₁`. -/
  snd : SpinLagrangian isSymplectic

namespace LagrangianPair

variable {n : ℕ} (L : LagrangianPair n)

instance : TopologicalSpace L.ambient := L.topologicalSpace
instance : T2Space L.ambient := L.t2Space
instance : ChartedSpace (Coord n × Coord n) L.ambient := L.chartedSpace
instance : IsManifold 𝓘(ℂ, Coord n × Coord n) ω L.ambient := L.isManifold

end LagrangianPair

end FurtherTheory.LagrangianFloer

end
