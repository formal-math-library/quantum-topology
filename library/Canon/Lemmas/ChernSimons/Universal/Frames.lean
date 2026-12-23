/-
Frames in a Hilbert space, their polar normalisation and their connection form.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Frames in a Hilbert space

For a finite-dimensional complex inner product space `V` and a Hilbert space `K` the frames are
the injective maps `V → K`, an open set of the Banach space of linear maps.  A unitary
representation of a group on `V` acts on them from the right.  The polar normalisation
`N F = F (F^* F)^{-1/2}` commutes with the action, and for a projection `p` of the operators of
`V` to the Lie algebra the form `p (N^* dN)` is a connection.
-/

open ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The separable Hilbert space `ℓ²(ℕ, ℂ)` of the universal frames. -/
abbrev EllTwo : Type := lp (fun _ : ℕ => ℂ) 2

/-- The Gram operator `F^* F` of a map `F`. -/
def gram (F : V →L[ℂ] K) : V →L[ℂ] V :=
  adjoint F ∘L F

variable (V K) in
/-- The frames: the maps with invertible Gram operator, an open set. -/
def frames : TopologicalSpace.Opens (V →L[ℂ] K) :=
  ⟨{F | IsUnit (gram F)}, by
    have hc : Continuous fun F : V →L[ℂ] K => gram F :=
      ((adjoint (𝕜 := ℂ) (E := V) (F := K)).continuous).clm_comp continuous_id
    exact Units.isOpen.preimage hc⟩

/-- The polar normalisation `F (F^* F)^{-1/2}`. -/
def normalise (F : V →L[ℂ] K) : V →L[ℂ] K :=
  F ∘L Ring.inverse (CFC.sqrt (gram F))

/-- The connection form `p (N^* dN)` of the frames, on the tangent vector `v` at `F`. -/
def frameForm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : (V →L[ℂ] V) →L[ℝ] E)
    (F v : V →L[ℂ] K) : E :=
  p (adjoint (normalise F) ∘L fderiv ℝ (normalise (V := V) (K := K)) F v)

end ChernSimons.Universal
