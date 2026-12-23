/-
Coordinates along a surgery tube inside a bordism.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.DGGPR.Proofs.Spanning.Compression.CarrySurgery
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# Coordinates along a tube

An oriented tube among the inner points of a bordism, read on its `toOther` copy, gives smooth
orientation preserving coordinates on the bordism: the angle along the core and two coordinates
across it.

## Main definitions

* `SkeinStructure.GraphBasis.tubeCoord`.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Function

noncomputable section

namespace SkeinStructure.GraphBasis

variable {M N : ClosedOrientedManifold 2} {V : BordismB M N} {τ : Circle × ℂ → V.toOther.carrier}

/-- The point at the angle `p.1` along the tube and with the coordinates `p.2` across it. -/
def tubeCoord (τ : Circle × ℂ → V.toOther.carrier) (p : ℝ × ℝ × ℝ) : V.carrier :=
  V.toOtherPoint.symm (τ (Circle.exp p.1, ⟨p.2.1, p.2.2⟩))

/-- The coordinates along a tube through those of the solid torus. -/
theorem tubeCoord_eq_comp (τ : Circle × ℂ → V.toOther.carrier) :
    tubeCoord τ = V.toOtherDiffeomorph.symm ∘ (τ ∘ Canon.solidTorusCoord) ∘ Skein.ofCoords3 := by
  funext p
  simp only [tubeCoord, comp_apply, Canon.solidTorusCoord, Skein.ofCoords3_apply]
  rfl

variable (hτ : Canon.IsOrientedTube V.toOther.orientation (Canon.coreCircle τ) τ)
include hτ

/-- The coordinates are smooth. -/
theorem contMDiff_tubeCoord :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (tubeCoord τ) := by
  rw [tubeCoord_eq_comp]
  exact V.toOtherDiffeomorph.symm.contMDiff.comp
    ((hτ.isLocalDiffeomorph.contMDiff.comp
      Canon.TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff).comp
        Skein.ofCoords3.contMDiff)

/-- The coordinates preserve the orientations. -/
theorem preservesAt_tubeCoord (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      V.orientation (tubeCoord τ) p := by
  rw [tubeCoord_eq_comp]
  set f : EuclideanSpace ℝ (Fin 3) → V.toOther.carrier := τ ∘ Canon.solidTorusCoord
  set x := Skein.ofCoords3 p
  have h1 : (Manifold.Orientation.euclidean 3).PreservesAt
      (OverCollarModel.orientation V.carrier V.orientation) f x := by
    refine (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ?_
    have h := hτ.preservesOrientationAt_coord x
    rw [← Manifold.Orientation.toOther_euclidean] at h
    exact h
  have hw : V.orientation.PreservesAt (OverCollarModel.orientation V.carrier V.orientation)
      V.toOtherDiffeomorph (V.toOtherDiffeomorph.symm (f x)) :=
    Manifold.ModelChange.preserves_equiv (contMDiffOn_collarHomeomorph_symm 1)
      (contMDiffOn_collarHomeomorph_symm_symm 1) V.orientation _
  have hsymm : (OverCollarModel.orientation V.carrier V.orientation).PreservesAt V.orientation
      V.toOtherDiffeomorph.symm (f x) := by
    have h := Manifold.Orientation.PreservesAt.of_comp_right (j := V.toOtherDiffeomorph)
      (ψ := V.toOtherDiffeomorph.symm) (w := V.toOtherDiffeomorph.symm (f x)) hw
      ((V.orientation.preservesAt_id _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => (V.toOtherDiffeomorph.symm_apply_apply y).symm))
      (by rw [V.toOtherDiffeomorph.apply_symm_apply]
          exact V.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
      (V.toOtherDiffeomorph.mdifferentiable (by simp) _)
    rwa [V.toOtherDiffeomorph.apply_symm_apply] at h
  have hf : MDifferentiableAt (𝓡 3) (Canon.collarModel 2) f x := hτ.mdifferentiableAt_coord x
  exact Manifold.Orientation.PreservesAt.comp (g := V.toOtherDiffeomorph.symm ∘ f)
    (f := Skein.ofCoords3)
    (hsymm.comp h1 (V.toOtherDiffeomorph.symm.mdifferentiable (by simp) _) hf)
    (RibbonGraphB.preserves_ofCoords3 p)
    ((V.toOtherDiffeomorph.symm.mdifferentiable (by simp) _).comp _ hf)
    Skein.ofCoords3.differentiableAt.mdifferentiableAt

/-- Two triples of coordinates of one point differ by full turns along the core. -/
theorem tubeCoord_eq_iff {p q : ℝ × ℝ × ℝ} :
    tubeCoord τ p = tubeCoord τ q ↔ (p.1 : Real.Angle) = q.1 ∧ p.2 = q.2 := by
  rw [tubeCoord, tubeCoord, V.toOtherPoint.symm.injective.eq_iff,
    hτ.isOpenEmbedding.injective.eq_iff, Prod.mk.injEq, Complex.mk.injEq, Circle.exp_eq_exp,
    Real.Angle.angle_eq_iff_two_pi_dvd_sub, Prod.ext_iff (x := p.2)]
  refine and_congr_left' ⟨fun ⟨m, hm⟩ => ⟨m, by linarith⟩, fun ⟨m, hm⟩ => ⟨m, by linarith⟩⟩

end SkeinStructure.GraphBasis

end
