import Canon.Geometry.Manifold.Diffeomorph.SmaleConjecture
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set Metric Topology
open scoped UniformConvergence

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- Degenerate case: the Smale conjecture holds in dimension `0`, where `Diff(D^0, ∂)` is the
trivial group. -/
theorem smaleConjectureFor_zero : SmaleConjectureFor 0 := by
  have : Subsingleton (diffDiskBoundary 0) :=
    ⟨fun σ τ => Subtype.ext (Equiv.ext fun x => PiLp.ext fun i => i.elim0)⟩
  unfold SmaleConjectureFor
  infer_instance

/-- For every `k`, the `k`-th derivative `σ ↦ D^k σ` is continuous from `Diff(D^d, ∂)` to maps
`ℝ^d → L^k(ℝ^d; ℝ^d)` with uniform convergence on compact sets. -/
theorem diffDiskBoundary.continuous_iteratedFDeriv (d k : ℕ) :
    Continuous fun σ : diffDiskBoundary d =>
      UniformOnFun.ofFun {K : Set (𝔼 d) | IsCompact K}
        (iteratedFDeriv ℝ k ⇑(σ : Equiv.Perm (𝔼 d))) :=
  continuous_iInf_dom (i := k) continuous_induced_dom

/-- The `C^∞` topology on `Diff(D^d, ∂)` is Hausdorff. -/
theorem diffDiskBoundary.t2Space (d : ℕ) : T2Space (diffDiskBoundary d) := by
  have : T2Space (𝔼 d →ᵤ[{K : Set (𝔼 d) | IsCompact K}]
      ContinuousMultilinearMap ℝ (fun _ : Fin 0 => 𝔼 d) (𝔼 d)) :=
    UniformOnFun.t2Space_of_covering
      (eq_univ_of_forall fun x => ⟨{x}, isCompact_singleton, rfl⟩)
  refine T2Space.of_injective_continuous (f := fun σ : diffDiskBoundary d =>
    UniformOnFun.ofFun {K : Set (𝔼 d) | IsCompact K}
      (iteratedFDeriv ℝ 0 ⇑(σ : Equiv.Perm (𝔼 d)))) ?_
    (continuous_iInf_dom (i := 0) continuous_induced_dom)
  intro σ τ h
  refine Subtype.ext (Equiv.ext fun x => ?_)
  have hx := congrFun (congrArg (UniformOnFun.toFun _) h) x
  simpa only [UniformOnFun.toFun_ofFun, iteratedFDeriv_zero_apply] using
    congrArg (fun L => L (fun i : Fin 0 => i.elim0)) hx

/-- The Smale conjecture in dimension `d` implies that `Diff(D^d, ∂)` is simply connected:
`π₀` and `π₁` vanish, not only `π₀`. -/
theorem SmaleConjectureFor.simplyConnectedSpace {d : ℕ} (h : SmaleConjectureFor d) :
    SimplyConnectedSpace (diffDiskBoundary d) :=
  @SimplyConnectedSpace.ofContractible _ _ h
