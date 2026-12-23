import Canon.Published2.Morse.GradientLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.ODE.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.FiberBundle.Basic

/-!
# Fibrewise Morse functions and their gradients

Gradient-like fields of a Morse function on a manifold, and of a function on the total space of a
fibre bundle whose restrictions to the fibres are Morse functions. For a field along the fibres we
define descending and ascending manifolds, the space of its trajectories between two critical loci,
and Watanabe's standing assumptions on the function and the field.

## Main definitions

* `Manifold.IsHGradient J h η`: the field `η` is an h-gradient with the Morse function `h`;
* `Bundle.IsVGradient J f ξ`: the field `ξ` along the fibres is a v-gradient of `f`;
* `Bundle.IsFiberwiseMorseSmale J f ξ`: the standing assumptions on `f` and `ξ`.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)

def secondDerivInChart (h : B → ℝ) (b : B) : EB →L[ℝ] EB →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (h ∘ (extChartAt J b).symm)) (extChartAt J b b)

def HasBijectiveCriticalHessian (h : B → ℝ) : Prop :=
  ContMDiff J 𝓘(ℝ) ∞ h ∧ ∀ b, mfderiv J 𝓘(ℝ) h b = 0 → Function.Bijective (secondDerivInChart J h b)

def morseIndex (h : B → ℝ) (b : B) : ℕ :=
  sSup {n | ∃ V : Submodule ℝ EB, Module.finrank ℝ V = n ∧
    ∀ v ∈ V, v ≠ 0 → secondDerivInChart J h b v v < 0}

/-- An **h-gradient** `η` on the manifold `B`: there is a Morse function `h` with exactly one
critical point of index `0` and exactly one of index `dim B` on each path component, and `η` is a
gradient-like vector field of `h` in Milnor's sense. So `h` increases along `η` off its critical
points, and each critical point has coordinates in which at once `h` is its value there plus a sum
of squares with signs and `η` is the linear field with the same signs. By this normal form the
critical points of `h` are non-degenerate.

See more: watanabe-smale-conjecture-disproof p.17 -/
def IsHGradient [IsManifold J ∞ B] (h : B → ℝ) (η : (b : B) → TangentSpace J b) : Prop :=
  Published2.Morse.IsGradientLike J h η ∧ ∀ b (i : ℕ), (i = 0 ∨ i = Module.finrank ℝ EB) →
    ∃! c, c ∈ pathComponent b ∧ IsCriticalPoint J h c ∧ morseIndexB J h c = i

def IsHBasePoint (h : B → ℝ) (b₀ : B) : Prop := ∀ b ∈ pathComponent b₀, h b ≤ h b₀

end Manifold

namespace Bundle

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

def fiberPoint (b : B) (w : F) : TotalSpace F E :=
  (trivializationAt F E b).toOpenPartialHomeomorph.symm (b, w)

def trivializationCoord (x : TotalSpace F E) : F := (trivializationAt F E x.proj x).2

def fiberRep (f : TotalSpace F E → ℝ) (b : B) : F → ℝ := fun w ↦ f (fiberPoint b w)

def HasFibrewiseBijectiveHessian (f : TotalSpace F E → ℝ) : Prop :=
  ContMDiff (J.prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞ f ∧
    ∀ b, Manifold.HasBijectiveCriticalHessian 𝓘(ℝ, F) (fiberRep f b)

def fiberwiseCriticalSet (f : TotalSpace F E → ℝ) : Set (TotalSpace F E) :=
  {x | fderiv ℝ (fiberRep f x.proj) (trivializationCoord x) = 0}

def IsCriticalLocus (f : TotalSpace F E → ℝ) (p : Set (TotalSpace F E)) : Prop :=
  ∃ x ∈ fiberwiseCriticalSet f, p = connectedComponentIn (fiberwiseCriticalSet f) x

/-- A **v-gradient** of the function `f` on the total space of the fibre bundle `E`: a smooth field
`ξ` of vectors tangent to the fibres that is on every fibre gradient-like, in Milnor's sense, for
the restriction of `f` to that fibre. So `f` increases along `ξ` at each point that is not critical
for this restriction, and each critical point has coordinates of the fibre in which at once the
restriction is its value there plus a sum of squares with signs and `ξ` is the linear field with the
same signs.

The value `ξ x` is read in the preferred trivialisation at `x.proj`, and the restriction to the
fibre over `b` in that at `b`. The last condition says that `ξ` is smooth on the total space: so are
its components in each preferred trivialisation.

See more: watanabe-smale-conjecture-disproof p.17 -/
def IsVGradient (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) : Prop :=
  (∀ b, Published2.Morse.IsGradientLike 𝓘(ℝ, F) (fiberRep f b) fun w ↦ ξ (fiberPoint b w)) ∧
    ∀ b, let e := trivializationAt F E b
      ContMDiffOn (J.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
        (fun z ↦ let x := e.toOpenPartialHomeomorph.symm z
          fderiv ℝ ((trivializationAt F E x.proj).coordChange e x.proj) (trivializationCoord x)
            (ξ x))
        e.target

abbrev IsVerticalTrajectory (ξ : TotalSpace F E → F) (b : B) (γ : ℝ → F) : Prop :=
  IsIntegralCurve γ fun _ w ↦ -ξ (fiberPoint b w)

def descendingManifold (ξ : TotalSpace F E → F) (p : Set (TotalSpace F E)) :
    Set (TotalSpace F E) :=
  {x | ∃ γ, IsVerticalTrajectory ξ x.proj γ ∧ γ 0 = trivializationCoord x ∧
    ∃ y ∈ p, Tendsto (fun t ↦ fiberPoint x.proj (γ t)) atBot (𝓝 y)}

def ascendingManifold (ξ : TotalSpace F E → F) (p : Set (TotalSpace F E)) :
    Set (TotalSpace F E) :=
  {x | ∃ γ, IsVerticalTrajectory ξ x.proj γ ∧ γ 0 = trivializationCoord x ∧
    ∃ y ∈ p, Tendsto (fun t ↦ fiberPoint x.proj (γ t)) atTop (𝓝 y)}

def IsIndexIntersection (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (i l : ℕ)
    (S : Set (TotalSpace F E)) : Prop :=
  ∃ p q, IsCriticalLocus f p ∧ IsCriticalLocus f q ∧
    (∀ x ∈ p, Manifold.morseIndex 𝓘(ℝ, F) (fiberRep f x.proj) (trivializationCoord x) = i) ∧
    (∀ x ∈ q, Manifold.morseIndex 𝓘(ℝ, F) (fiberRep f x.proj) (trivializationCoord x) = i + l) ∧
    S = descendingManifold ξ p ∩ ascendingManifold ξ q

def TrajectoryRel (ξ : TotalSpace F E → F) (S : Set (TotalSpace F E)) (x y : S) : Prop :=
  ∃ γ, IsVerticalTrajectory ξ x.1.proj γ ∧ γ 0 = trivializationCoord x.1 ∧
    ∃ T, fiberPoint x.1.proj (γ T) = y.1

abbrev TrajectorySpace (ξ : TotalSpace F E → F) (p q : Set (TotalSpace F E)) : Type _ :=
  Quot (TrajectoryRel ξ (descendingManifold ξ p ∩ ascendingManifold ξ q))

def TrajectorySpace.proj (ξ : TotalSpace F E → F) (p q : Set (TotalSpace F E)) :
    TrajectorySpace ξ p q → B :=
  Quot.lift (fun x ↦ x.1.proj) fun x _ ⟨_, _, _, _, hT⟩ ↦ hT ▸
    ((trivializationAt F E x.1.proj).proj_symm_apply' (mem_baseSet_trivializationAt F E _)).symm

def IsTransverseAt (S T : Set (TotalSpace F E)) (x : TotalSpace F E) : Prop :=
  let φ := extChartAt (J.prod 𝓘(ℝ, F)) x
  Submodule.span ℝ (tangentConeAt ℝ (φ '' (S ∩ φ.source)) (φ x)) ⊔
    Submodule.span ℝ (tangentConeAt ℝ (φ '' (T ∩ φ.source)) (φ x)) = ⊤

def IsFiberwiseOrientableAlong (S p : Set (TotalSpace F E)) : Prop :=
  let V : TotalSpace F E → Submodule ℝ F := fun x ↦
    Submodule.span ℝ (tangentConeAt ℝ {w | fiberPoint x.proj w ∈ S} (trivializationCoord x))
  let τ : TotalSpace F E → TotalSpace F E → F →L[ℝ] F := fun x y ↦
    fderiv ℝ ((trivializationAt F E y.proj).coordChange (trivializationAt F E x.proj) y.proj)
      (trivializationCoord y)
  ∃ (k : ℕ) (σ : TotalSpace F E → F [⋀^Fin k]→ₗ[ℝ] ℝ), ∀ x ∈ p,
    Module.finrank ℝ (V x) = k ∧ (∃ v : Fin k → F, (∀ i, v i ∈ V x) ∧ σ x v ≠ 0) ∧
    ∃ θ : F [⋀^Fin k]→ₗ[ℝ] ℝ, ∀ᶠ y in 𝓝[p] x, ∀ v : Fin k → F, (∀ i, v i ∈ V y) →
      (0 < σ y v ↔ 0 < θ (τ x y ∘ v))

structure IsFiberwiseMorseSmale (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) : Prop where
  isFiberwiseMorse : HasFibrewiseBijectiveHessian J f
  isVGradient : IsVGradient J f ξ
  morseSmale : ∀ p q, IsCriticalLocus f p → IsCriticalLocus f q →
    ∀ x ∈ descendingManifold ξ p ∩ ascendingManifold ξ q,
      IsTransverseAt J (descendingManifold ξ p) (ascendingManifold ξ q) x
  orientable : ∀ p, IsCriticalLocus f p → IsFiberwiseOrientableAlong (descendingManifold ξ p) p
  noIndexIntersection : ∀ i l S, 1 ≤ l → IsIndexIntersection f ξ i l S → S = ∅
  standard : ∃ (L : F →L[ℝ] ℝ) (v : F), ∀ b w, 1 < ‖w‖ →
    fiberRep f b w = L w ∧ ξ (fiberPoint b w) = v

end Bundle
