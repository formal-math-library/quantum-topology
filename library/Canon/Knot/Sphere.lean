/-
Links in the 3-sphere: a constructor from curves in `ℝ⁴`, and the passage from links in `ℝ³` to
links in `S³`.
-/
import Canon.Knot.Basic
import Canon.Knot.Stereographic
import Canon.Lemmas.Knot.Stereographic

/-!
# Links in the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴ = EuclideanSpace ℝ (Fin 4)`, with Mathlib's manifold
structure modelled on `ℝ³`; a link with `n` components in it has type
`Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n`.

## Main definitions

* `Knot.Link.ofSphereCurve`: a link in `S³` from smooth periodic curves in `ℝ⁴` that lie on the
  unit sphere.
* `Knot.Link.toSphere`: a link in `ℝ³` seen as a link in `S³ = ℝ³ ∪ {∞}`, through the inverse
  stereographic projection `Knot.stereoInv`.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- A link in the 3-sphere from a family of smooth periodic curves in `ℝ⁴` that lie on the unit
sphere, have nowhere vanishing velocity, are injective modulo the period and have pairwise
disjoint images. -/
def ofSphereCurve (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 4)) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hmem : ∀ i t, γ i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n where
  toFun i t := ⟨γ i t, hmem i t⟩
  contMDiff' i := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact Manifold.contMDiff_sphere_of_contDiff (hγ i) (hmem i)
  periodic' i t := Subtype.ext (hper i t)
  mfderiv_ne_zero' i t := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
      ((Manifold.contMDiff_sphere_of_contDiff (hγ i) (hmem i)).mdifferentiableAt (by simp))
      (hderiv i t)
  injective' i j s t h := hinj i j s t (congrArg Subtype.val h)

@[simp] theorem ofSphereCurve_apply (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 4))
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hmem : ∀ i t, γ i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) (i : Fin n)
    (t : ℝ) : (ofSphereCurve γ hγ hmem hper hderiv hinj i t : EuclideanSpace ℝ (Fin 4)) = γ i t :=
  rfl

/-- A link in `ℝ³` seen as a link in the 3-sphere `S³ = ℝ³ ∪ {∞}`: every component is composed
with the inverse stereographic projection `stereoInv`, under which `ℝ³` is the complement in `S³`
of the pole `(0, 0, 0, 1)`.  Labels and orientations of the components are kept.

See more: standard textbooks
Convention: the 3-sphere is the unit sphere of `ℝ⁴` and `ℝ³` is the complement of the pole `(0, 0, 0, 1)`, through the inverse stereographic projection `Knot.stereoInv`; a rotation of the sphere that moves the pole gives an isotopic link. -/
noncomputable def toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
  L.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective

@[simp] theorem toSphere_apply (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    L.toSphere i t = stereoInv (L i t) := rfl

end Link

end Knot
