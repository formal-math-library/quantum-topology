/-
Sums with projective planes are connected.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.Neck
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Sums with projective planes are connected

## Main results

* `BordismB.connectedSpace_projectivePlane`
* `BordismB.connectedSpace_projectivePlaneModel`
* `BordismB.IsProjectivePlaneSum.exists_sumData`
* `BordismB.IsProjectivePlaneSum.connectedSpace`
* `BordismB.IsProjectivePlaneSums.connectedSpace`
-/

open Set Function CategoryTheory MonoidalCategory Functor.LaxMonoidal Metric
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

open Manifold.CircleSurgery

/-- The projective plane is connected. -/
theorem connectedSpace_projectivePlane : ConnectedSpace Kirby.ProjectivePlane := by
  have : ConnectedSpace { v : Fin 3 → ℂ // v ≠ 0 } := Subtype.connectedSpace
    (isConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (R := ℝ) (by
        rw [Module.finrank_pi_fintype]
        simp [Complex.finrank_real_complex])) 0)
  exact Kirby.ProjectivePlane.surjective_mk.connectedSpace Kirby.ProjectivePlane.continuous_mk

/-- The models of the projective plane are connected. -/
theorem connectedSpace_projectivePlaneModel
    (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane) :
    ConnectedSpace (projectivePlaneModel o).carrier :=
  have := connectedSpace_projectivePlane
  (projectivePlaneModelDiffeo o).toHomeomorph.symm.surjective.connectedSpace
    (projectivePlaneModelDiffeo o).toHomeomorph.symm.continuous

variable {A B : ClosedOrientedManifold 3}

/-- A sum with a projective plane is a sum with its model. -/
theorem IsProjectivePlaneSum.exists_sumData
    {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane} {W W' : BordismB A B}
    (h : IsProjectivePlaneSum o W W') :
    ∃ i₁ i₂ j₁ j₂, IsSumData stdOrientation (projectivePlaneModel o) W W' i₁ i₂ j₁ j₂ := by
  obtain ⟨S, ψ, hψ, hs⟩ := h
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := hs.exists_euclidean
  exact ⟨_, _, _, _, hd.map_summand (ψ.trans (projectivePlaneModelDiffeo o).symm) fun x =>
    Manifold.Orientation.PreservesAt.comp (f := ⇑ψ)
      (g := ⇑(projectivePlaneModelDiffeo o).symm)
      ((preserves_projectivePlaneModelDiffeo o).diffeomorph_symm _) (hψ x)
      ((projectivePlaneModelDiffeo o).symm.contMDiff.mdifferentiableAt (by simp))
      (ψ.contMDiff.mdifferentiableAt (by simp))⟩

/-- A sum of a connected bordism with a projective plane is connected. -/
theorem IsProjectivePlaneSum.connectedSpace
    {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane} {W W' : BordismB A B}
    [ConnectedSpace W.carrier] (h : IsProjectivePlaneSum o W W') :
    ConnectedSpace W'.carrier := by
  have := connectedSpace_projectivePlaneModel o
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  exact hd.isInteriorSum.connectedSpace

/-- Iterated sums of a connected bordism with projective planes are connected. -/
theorem IsProjectivePlaneSums.connectedSpace
    {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane} :
    ∀ {n : ℕ} {W U : BordismB A B} [ConnectedSpace W.carrier],
      IsProjectivePlaneSums o n W U → ConnectedSpace U.carrier
  | 0, W, U, _, h => by
    obtain ⟨φ, -, -, -⟩ := exists_boundary_fix (show W.Equiv U from h)
    exact φ.toHomeomorph.surjective.connectedSpace φ.toHomeomorph.continuous
  | _ + 1, _, _, _, ⟨_, hX, hs⟩ =>
    have := IsProjectivePlaneSums.connectedSpace hX
    hs.connectedSpace

end BordismB
