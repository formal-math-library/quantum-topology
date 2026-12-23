/-
Maps of surfaces whose energy is bounded by their symplectic area.
-/
import Canon.Lemmas.BareCurves.Area
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SurfaceForms

/-!
# Tame maps

Holomorphic curves for almost complex structures that are only close to a given one are tame: their
area bounds their energy.  With a primitive of the symplectic form that vanishes on the Lagrangian
this gives monotonicity, and with it all bounds that the compactness of curves needs.

## Main definitions

* `BareCurves.areaDensity σ u`: the density of the area of a bare map.
* `BareCurves.IsTameMap σ u w C`: the area bounds the energy.
* `BareCurves.HasPrimitiveNear σ L w C r x`: primitives that vanish on `L`.
-/

open Manifold SkeinCount
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (σ : SymplecticForm 𝓘(ℝ, E) X) {L : Set X} (u : BareMap L)

/-- **The density** of the area of the bare map `u`: the value of `u^*σ` on the frame. -/
def areaDensity (p : u.carrier) : ℝ :=
  pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun p
    ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)]

/-- The bare map `u` is smooth and **tame**: in the coordinates `w` its energy is at most `C` times
its area. -/
structure IsTameMap (w : X → V) (C : ℝ) : Prop where
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun
  density_nonneg : ∀ p, 0 ≤ areaDensity σ u p
  sq_norm_le : ∀ p, ‖partialDeriv (w ∘ u.toFun) 0 p‖ ^ 2 + ‖partialDeriv (w ∘ u.toFun) 1 p‖ ^ 2 ≤
    C * areaDensity σ u p

/-- Where `w` is closer than `r` to `w x`, the form `σ` has the primitive `κ · dw`, where `κ` is a
Lipschitz function of `w` that vanishes on `L`. -/
def HasPrimitiveNear (L : Set X) (w : X → V) (C r : ℝ) (x : X) : Prop :=
  ∃ κ : X → V →L[ℝ] ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ ∧
    (∀ y, ‖w y - w x‖ < r → ∀ v v', σ.toFun y ![v, v'] =
      (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ y v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v') -
        (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ y v')
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v)) ∧
    (∀ y y', ‖w y - w x‖ < r → ‖w y' - w x‖ < r → ‖κ y - κ y'‖ ≤ C * ‖w y - w y'‖) ∧
    ∀ y ∈ L, ‖w y - w x‖ < r → κ y = 0

end BareCurves
