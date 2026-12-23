/-
The orientation of the meridian circle added to an oriented link in an oriented 3-manifold.
-/
import Canon.InstantonFloer.Meridian
import Canon.Manifold.Orientation

/-!
# The orientation of the meridian circle

A link in this library is a family of parametrized circles, so its components are oriented.  The
link `K♮ = K ⊔ L` of a meridian disk `D` of `K` therefore carries an orientation of the meridian
circle `L`: the direction in which the parametrization of `D` runs through its boundary.  When the
3-manifold is oriented, one of the two directions is distinguished: the one for which `L` has
linking number `1` with `K` in a ball around the basepoint.  This file defines the link `K♮` with
its arc and with that orientation of `L`.

## Main definitions

* `SingularInstanton.MeridianDisk.conj`: the disk `w ↦ D (conj w)`, which is `D` with its boundary
  circle run through in the other direction.
* `SingularInstanton.MeridianDisk.IsPositive`: the disk, oriented by its parametrization, crosses
  the link positively.
* `SingularInstanton.MeridianDisk.orientedArcLink`: the link `K ⊔ L` with its arc, the circle `L`
  being oriented so that its linking number with `K` around the basepoint is `1`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace SingularInstanton

namespace MeridianDisk

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- The differential of the map `w ↦ D (conj w)` at `w₀` sends `u` to the image of `conj u` under
the differential of `D` at `conj w₀`. -/
theorem mfderiv_comp_conj_apply (D : MeridianDisk K i t v) (w₀ u : ℂ) {w₁ : ℂ}
    (hw : starRingEnd ℂ w₀ = w₁) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => D (starRingEnd ℂ w)) w₀ u =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w₁ (starRingEnd ℂ u) := by
  subst hw
  have h : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => D (Complex.conjCLE w)) w₀ =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D (Complex.conjCLE w₀)).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    Knot.Link.mfderiv_comp_map_of_hasFDerivAt (D.mdifferentiableAt _)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  exact congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u) h

/-- The mirror image of a meridian disk `D` in its real axis: the disk `w ↦ D (conj w)`.  It has
the same points, the same centre, the same radius along the positive real axis and the same
normal vector as `D`, and its boundary circle is that of `D` run through in the opposite
direction. -/
def conj (D : MeridianDisk K i t v) : MeridianDisk K i t v where
  toFun w := D (starRingEnd ℂ w)
  contMDiff' := D.contMDiff.comp Complex.conjCLE.contDiff.contMDiff
  mfderiv_injective' w hw := by
    intro u u' e
    rw [D.mfderiv_comp_conj_apply w u rfl, D.mfderiv_comp_conj_apply w u' rfl] at e
    exact (starRingEnd ℂ).injective
      (D.mfderiv_injective (w := starRingEnd ℂ w) (by rwa [RCLike.norm_conj]) e)
  injOn' w hw w' hw' e :=
    (starRingEnd ℂ).injective
      (D.injOn (by rwa [mem_closedBall_zero_iff, RCLike.norm_conj, ← mem_closedBall_zero_iff])
        (by rwa [mem_closedBall_zero_iff, RCLike.norm_conj, ← mem_closedBall_zero_iff]) e)
  apply_zero' := by
    rw [map_zero]
    exact D.apply_zero
  eq_zero_of_apply_eq' w hw j s h := by
    have h0 := D.eq_zero_of_apply_eq (w := starRingEnd ℂ w) (by rwa [RCLike.norm_conj]) h
    exact (map_eq_zero (starRingEnd ℂ)).1 h0
  mfderiv_ne' w := by
    rw [D.mfderiv_comp_conj_apply 0 w (map_zero _)]
    exact D.mfderiv_ne _
  mfderiv_one' := by
    rw [D.mfderiv_comp_conj_apply 0 1 (map_zero _), map_one]
    exact D.mfderiv_one

/-- The points of the mirror image of a meridian disk. -/
@[simp] theorem conj_apply (D : MeridianDisk K i t v) (w : ℂ) :
    D.conj w = D (starRingEnd ℂ w) := rfl

variable [IsManifold (𝓡 3) 1 M]

/-- The meridian disk `D`, oriented by its parametrization, crosses the link positively for the
orientation `o` of the 3-manifold: the velocities of `D` at its centre in the directions `1` and
`i`, followed by the velocity of the link at the basepoint, form a positively oriented basis of
the tangent space there.  The boundary circle `θ ↦ D (e^{iθ})` is then the boundary of the
oriented disk, which the link crosses once, positively. -/
def IsPositive (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v) : Prop :=
  ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (K i t)),
    b.orientation = o.toFun (K i t) ∧
      ∀ j, b j = ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 Complex.I,
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)] (Fin.cast finrank_euclideanSpace_fin j)

/-- The oriented link `K♮ = K ⊔ L` with its arc, for a meridian disk `D` of the oriented link `K`
at a basepoint in the 3-manifold `M` with orientation `o`: every component of `K` keeps its
orientation, and the meridian circle `L`, the boundary circle of the disk, is run through in the
direction in which its linking number with `K` in a ball around the basepoint is `1`.  That is the
direction `θ ↦ D (e^{iθ})` when the disk crosses the link positively, and the opposite direction
`θ ↦ D (e^{-iθ})` otherwise.  The arc is the radius `s ↦ D s` of the disk in both cases.  A link
is a family of parametrized circles, which is how its components are oriented.

See more: kronheimer-mrowka-unknot-detector p.57
See more: kronheimer-mrowka-unknot-detector p.57
Convention: the linking number of `L` with `K` in a ball about the basepoint is the intersection number of `K` with the disk oriented so that `L` is its boundary: `1` exactly when a positive basis of the disk followed by the velocity of `K` is positive; the disk is an argument, and `D.conj` gives the same link. -/
def orientedArcLink (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v) :
    ArcLink M (n + 1) :=
  open Classical in if D.IsPositive o then D.arcLink else D.conj.arcLink

end MeridianDisk

end SingularInstanton
