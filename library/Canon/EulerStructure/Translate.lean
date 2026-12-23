/-
The action of first homology on smooth Euler structures of a three-manifold.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.EulerStructure.Smooth
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The action of first homology on smooth Euler structures

First homology acts on the classes of fields without zeros of a compact three-manifold, which may
have boundary and need not be orientable.  The class of an oriented simple closed curve `l` carries
the class of a field that runs against `l` on a regular neighbourhood to the class of the field
turned over inside the neighbourhood so as to run along `l` (Reeb's turbulisation).  The
neighbourhood is a solid torus, or a solid Klein bottle if the manifold turns its orientation over
along `l`.

On a closed connected orientable three-manifold the action is free and transitive, and for the
spin-c structures of the fields the first Chern class grows by twice the Poincaré dual of the curve.

## Main definitions

* `SmoothEulerStructure.IsRegularNeighborhood I V`: the map `V` gives a regular neighbourhood of an
  oriented simple closed curve its coordinates.
* `SmoothEulerStructure.IsTranslate h s t`: `t` is the translate `s + h`.
-/

universe u

open scoped Manifold ContDiff
open Set AlgebraicTopology

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `V` gives a regular neighbourhood of an oriented simple closed curve in the interior of
a 3-manifold its coordinates: `V (θ, r)` is the point with the coordinate `θ`, modulo `2π`, along
the curve and the coordinate `r` in the discs transversal to it.  The curve is `θ ↦ V (θ, 0)` and
the neighbourhood is `‖r‖ ≤ 1`, inside the larger open one that is the image of `V`.  After one turn
along the curve the discs come back to themselves by `τ`: the identity, for a solid torus, or the
reflection `r ↦ r̄`, for a solid Klein bottle, about a curve along which the orientation turns
over. -/
def IsRegularNeighborhood (V : ℝ × ℂ → M) : Prop :=
  IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V ∧
    ∃ τ : ℂ ≃ₗᵢ[ℝ] ℂ, (τ = 1 ∨ τ = Complex.conjLIE) ∧
      ∀ p q, V p = V q ↔ ∃ k : ℤ, q = (p.1 + k * (2 * Real.pi), (τ ^ k) p.2)

variable {I} [IsManifold I ∞ M]

/-- The class `t` is the *translate* `s + h` of the class `s` by `h ∈ H₁(M; ℤ)`, written `h s` in
multiplicative notation and `s + PD(h)` for spin-c structures: an oriented simple closed curve `l`
of class `h` has a regular neighbourhood `V`, with the coordinates `(θ, r)`, such that `s` is the
class of a field `u` which is `-∂/∂θ` on `V` and `t` is the class of the field `v` which is
`cos (π|r|) ∂/∂θ + sin (π|r|) ∂/∂r` on `V` and `u` on the rest of `M`.

See more: turaev-surgery-formula-torsions-sw p.4
Convention: homology is singular and written additively, the class of `l` is that of the singular simplex running once along it; as in the source `h` is the class of one curve, which every class is if `M` is connected; `M` need not be compact. -/
def IsTranslate
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (s t : SmoothEulerStructure I M) : Prop :=
  ∃ (V : ℝ × ℂ → M) (l : C(stdSimplex ℝ (Fin 2), M)) (u v : ∀ x : M, TangentSpace I x)
    (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v),
    IsRegularNeighborhood I V ∧
      (∀ x, l x = V (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0)) ∧
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 l) = h ∧
      (∀ (θ : ℝ) (r : ℂ), ‖r‖ ≤ 1 →
        u (V (θ, r)) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V (θ, r) (-1, 0) ∧
        v (V (θ, r)) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V (θ, r)
          (Real.cos (Real.pi * ‖r‖), ((Real.sin (Real.pi * ‖r‖) / ‖r‖ : ℝ) : ℂ) * r)) ∧
      (∀ x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → v x = u x) ∧ mk u hu = s ∧ mk v hv = t

end SmoothEulerStructure
