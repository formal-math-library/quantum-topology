/-
The Lagrangians of a framed knot in the resolved conifold.
-/
import Canon.Braid.Closure
import Canon.Geometry.Conifold.SolidTorus
import Canon.Homfly.FramedAnnulus.SkeinCount.Thickening
import Canon.Knot.Stereographic
import Canon.Lemmas.FurtherProofs.OoguriVafa.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Canon.Lemmas.Homfly.AnnulusStack

/-!
# The Lagrangian of a framed knot

The conifold transition attaches to a knot of the three-sphere a Lagrangian solid torus in the
resolved conifold.  A framing of the knot identifies it with the thickened annulus.

## Main definitions

* `SkeinCount.torusPoint`: the thickened annulus as a solid torus `S¹ × ℝ²`.
* `SkeinCount.spherePoint`: three-space in the three-sphere.
* `SkeinCount.IsShiftedConormal γ j`: the conormal of a knot, shifted off the sphere.
* `SkeinCount.IsConormalDeformation η γ δ C F`: its deformations to a Lagrangian for `η`.
* `SkeinCount.IsKnotLagrangian η γ w i`: the Lagrangians of a framed knot.
-/

open Real
open scoped ContDiff

noncomputable section

namespace SkeinCount

open ConifoldTransition

/-- The thickened annulus as a solid torus `S¹ × ℝ²`: the point `(t, v)` has the angle `t` about the
axis, the height `v.re`, and a distance from the axis that grows with `v.im`. -/
def torusPoint (p : ℝ × ℂ) : thickening Homfly.Annulus.region :=
  ⟨Braid.ClosedBraid.cyl (1 + sigmoid p.2.im, p.2.re) p.1,
    FurtherProofs.OoguriVafa.cyl_mem_thickening_region (by linarith [sigmoid_pos p.2.im])
      (by linarith [sigmoid_lt_one p.2.im]) p.1⟩

/-- The inverse stereographic projection `ℝ³ → S³` from the pole `(1, 0)` of the unit sphere in
`ℝ ⊕ ℝ³`: the point `(|x|² - 1, 2x) / (|x|² + 1)`, for a point `x` of three-space.  A knot of
three-space is taken to the sphere by it.

The small resolution of the library, with `ℂP¹` of positive area, belongs to the orientation of the
sphere opposite to that of the outward normal, because a reflection exchanges the two small
resolutions.

See more: standard textbooks
See more: schwede-global-homotopy-theory p.609
Convention: the pole is `(1, 0, 0, 0)`, so the map reverses the orientation if the sphere has its outward normal; the small resolution, with `ℂP¹` of positive area, belongs to the opposite orientation of the sphere: with this pole the counts for a knot are about the knot itself, not its mirror image. In full: the projection is from `(1, 0, 0, 0)`, so this map reverses the orientation when the sphere is oriented by its outward normal; a knot of three-space is taken to the sphere by it; the small resolution of the library, with `ℂP¹` of positive area, belongs to the opposite orientation of the sphere (a reflection exchanges the two small resolutions), so with this pole the counts for a knot are about the knot itself and not about its mirror image. -/
def spherePoint (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let y : EuclideanSpace ℝ (Fin 4) := Knot.stereoInv x
  !₂[y 3, y 0, y 1, y 2]

/-- The map `j` of `S¹ × ℝ²` to `T^*S³` is the **shifted conormal** of the knot `γ` in the
three-sphere: the conormal, moved a positive distance `s` along the one-form dual to the unit
tangent vector `T` of the knot.  Over the point `γ t` it is parametrised by
`(t, v) ↦ s T + v.re N + v.im N'`, where `(T, N, N')` is a positive orthonormal frame of the sphere.

These coordinates orient the conormal.  Multiplication by `i` in both normal directions takes the
plane normal to the knot to the fibre of the conormal, and changes the sign of a holomorphic volume
form.  So this form has the same sign on the conormal as on the sphere if the frame is negative for
the orientation of the sphere.  That orientation is the one that `SkeinCount.spherePoint` takes from
three-space, opposite to that of the outward normal, and so the frame is positive for the outward
normal.  With this sign the formula of Ooguri and Vafa is proved for all knots
(`FurtherProofs.ooguriVafa_knot`).

See more: ekholm-shende-skeins-branes p.4
Convention: covectors are tangent vectors by the round metric; the sphere is oriented so that the outward normal and a positive frame are a positive frame of ℝ⁴; the framing `(N, N')` only chooses the coordinates in the normal planes. -/
structure IsShiftedConormal (γ : ℝ → EuclideanSpace ℝ (Fin 4))
    (j : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : Prop where
  /-- The knot is a smooth curve. -/
  contDiff_knot : ContDiff ℝ ∞ γ
  /-- The knot closes up after `2π`. -/
  periodic_knot : Function.Periodic γ (2 * π)
  /-- The knot passes through each of its points once in this period. -/
  injective_knot : ∀ t t' : ℝ, γ t = γ t' → ∃ n : ℤ, t - t' = n * (2 * π)
  contDiff : ContDiff ℝ ∞ j
  periodic : ∀ t v, j (t + 2 * π, v) = j (t, v)
  exists_frame : ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, ∃ T N N' : EuclideanSpace ℝ (Fin 4),
    Orthonormal ℝ ![γ t, T, N, N'] ∧
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ t, T, N, N'] ∧
    (∃ r : ℝ, 0 < r ∧ deriv γ t = r • T) ∧
    ∀ v : ℂ, j (t, v) = (γ t, s • T + v.re • N + v.im • N')

/-- The solid tori `F u`, `0 ≤ u ≤ 1`, in `T^*S³` **deform the shifted conormal** of the knot `γ` to
a Lagrangian for the Kähler form `η` of the resolved conifold: a Lagrangian isotopy that follows the
symplectic forms of the conifold transition and is asymptotic to the shifted conormal at infinity.

The conifold transition removes the zero section of `T^*S³`, deforms the form `ω₀` through the forms
`ω₀ + u β` to the pullback `ω₀ + β` of `η`, and puts `ℂP¹` in the place of the sphere.  The torus
`F 0` is the shifted conormal, which is Lagrangian for `ω₀`.  Each `F u` avoids the sphere and is
Lagrangian for `ω₀ + u β`.  In the symplectisation coordinate `s = log |v|`, its difference from
`F 0`, scaled back by the Liouville flow, and the `k`-th derivatives of it are at most
`C k exp (-δ s)`.

See more: ekholm-shende-skeins-branes p.4
See more: ekholm-shende-skeins-branes p.44
See more: ekholm-shende-skeins-branes p.15
Convention: the source only says that `L_K` is a Lagrangian of the conifold that is close to the conormal at infinity; the isotopy that makes it one is written out: it follows the forms between ω₀ and ω₀ + β, all of them Kähler, need not be small and has the same bounds for all `u`; every knot has one. In full: the isotopy that makes the transferred conormal Lagrangian is followed through the forms between ω₀ and ω₀ + β; it need not be small; the bounds are the same for all `u`; the source only says that `L_K` is a Lagrangian of the conifold that is close to the conormal at infinity, and the isotopy that makes it one is written out. -/
structure IsConormalDeformation
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (δ : ℝ) (C : ℕ → ℝ)
    (F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : Prop where
  rate_pos : 0 < δ
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => F p.1 p.2
  isShiftedConormal : IsShiftedConormal γ (F 0)
  isProperSolidTorus : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsProperSolidTorus (F u)
  mem_cotangentSphere : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x, F u x ∈ cotangentSphere ∧ (F u x).2 ≠ 0
  isLagrangianImmersion : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsLagrangianImmersion cotangentSphereTangent
    (canonicalForm + u • conifoldDiscrepancy η) (F u)
  norm_le : ∀ k, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ φ s : ℝ, 0 ≤ s →
    ‖iteratedFDeriv ℝ k (fun x : ℝ × ℝ × ℝ =>
        liouvilleFlow (-x.2.2) (F u (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
          F 0 (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) (θ, φ, s)‖ ≤ C k * exp (-δ * s)

/-- The map `i` of the thickened annulus is a **Lagrangian `L_K`** in the resolved conifold with the
Kähler form `η`, where `K` is the knot `γ` of the three-sphere with the framing `w`: it is the image
under the conifold transition of the last torus of a deformation of the shifted conormal of `K`.
The first normal vector of the coordinates of the conormal has the direction of the normal part of
the framing.

See more: ekholm-shende-skeins-branes p.4
See more: ekholm-shende-skeins-branes p.44
See more: ekholm-shende-skeins-branes p.15
Convention: the source does not say how `L_K` becomes Lagrangian in the conifold: here by a deformation, one torus for each; the shift is any positive one; η is asymptotic to the form of the cone; the framing only chooses the coordinates in the normal planes: as a subset `L_K` is the same for all. In full: the shift is any positive one; η is asymptotic to the form of the cone; the framing only chooses the coordinates in the normal planes, and as a subset `L_K` is the same for all framings; there are several such tori, one for each deformation. -/
def IsKnotLagrangian
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (γ w : ℝ → EuclideanSpace ℝ (Fin 4))
    (i : thickening Homfly.Annulus.region → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : Prop :=
  IsKahlerForm η ∧ IsAsymptoticToConeForm η ∧ ∃ δ C F, IsConormalDeformation η γ δ C F ∧
    (∀ t, ∃ r b : ℝ, 0 < r ∧ w t = r • ((F 0 (t, 1)).2 - (F 0 (t, 0)).2) + b • deriv γ t) ∧
    ∀ x, conifoldMap (F 1 x) = i (torusPoint x)

end SkeinCount
