/-
The deformed hyperbolic structures on the complement of the figure-eight knot and their
completions.
-/
import Canon.Hyperbolic.Completion
import Canon.Hyperbolic.DeformationSpace
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Knot.FigureEight
import Canon.Knot.PeripheralPair
import Canon.Knot.Sphere
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# The deformed hyperbolic structures of the figure-eight knot

The complement of the figure-eight knot `E` in the 3-sphere has a complete hyperbolic structure.
Its holonomy, lifted to `SL(2, ℂ)`, deforms in a family `ρ_u` of homomorphisms of the knot group,
parametrised by a complex number `u` near `0`: the meridian `μ` is sent to an upper triangular
matrix with diagonal entries `exp (u / 2)` and `exp (-u / 2)`, and then the longitude `λ` is sent
to an upper triangular matrix with diagonal entries `exp (v / 2)` and `exp (-v / 2)`, where
`v = v_λ(u)` depends analytically on `u` and is `2 π i` at `u = 0`. The derivative of `v_λ` at
`0` is the shape of the cusp, the ratio of the translations of `λ` and `μ` in the complete
structure; it lies in the upper half plane, which fixes the orientation of the structure. The
complete structure deforms with its holonomy: `ρ_u` is the holonomy of a hyperbolic structure on
the complement, reached from the complete structure along a path of hyperbolic structures with
the holonomies `ρ_{t u}`. For `u ≠ 0` it need not be complete, and `E_u` is its completion: the
generalized hyperbolic Dehn filling of the complement with the coefficient `(p, q)`, where
`p u + q (v_λ(u) - 2 π i) = 2 π i`.

The family is taken on an open set of parameters that is star-shaped about `0`, so that `ρ_u` is
reached from `ρ_0` along the segment from `0` to `u`. Continued around a singular parameter, the
family can come back to a small `u` on another branch, with another value of `v_λ(u)`; this is
not the deformation of the source, and star-shaped domains exclude it.

## Main definitions

* `Hyperbolic.IsDeformedFigureEight.deck S p`: the isomorphism from the fundamental group of a
  space with a complete hyperbolic structure onto its group of covering transformations.
* `Hyperbolic.IsDeformedFigureEight.IsHolonomyDeformation S m l U ρ v`: the family `ρ` of
  homomorphisms to `SL(2, ℂ)`, parametrised by the neighbourhood `U` of `0`, star-shaped about
  `0`, deforms the holonomy of the complete structure `S`, with the eigenvalue of `m` as
  parameter and the function `v` for the eigenvalue of `l`.
* `Hyperbolic.IsDeformedFigureEight.IsDeformedStructure S m l u v P`: the hyperbolic structure
  `P` is obtained from the complete structure `S` by the deformation with parameter `u`, in which
  `l` has the parameter `v`.
* `Hyperbolic.IsDeformedFigureEight u d f`: the space with distance `d` that receives the
  complement of the figure-eight knot by `f` is the deformed hyperbolic structure `E_u`.
-/

open Complex
open scoped ENNReal Manifold

noncomputable section

namespace Hyperbolic

namespace IsDeformedFigureEight

variable {X : Type*} [TopologicalSpace X]

/-- The isomorphism from the fundamental group of the space `X` with the complete hyperbolic
structure `S`, at the image of the point `p` of `H³`, onto the group `Γ` of covering
transformations of `S`. A loop at the image of `p` lifts to a path in `H³` that starts at `p`;
one covering transformation `g` carries `p` to the end of this path, and the class of the loop
is sent to the inverse of `g`. Concatenation of loops, in the order of the multiplication of
Mathlib's fundamental group, goes to the product of the transformations. -/
def deck (S : CompleteStructure X) (p : UpperHalfSpace) :
    FundamentalGroup X (S.proj p) ≃* S.Γ :=
  (S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨p, rfl⟩).trans (MulEquiv.inv' S.Γ).symm

/-- The family `ρ w`, `w ∈ U`, of homomorphisms from the group `Γ` of the complete hyperbolic
structure `S` to `SL(2, ℂ)` is a deformation of the holonomy of `S`, normalised at the elements
`m` and `l` of `Γ`, with the function `v` for `l`:

* `U` is an open subset of `ℂ` that is star-shaped about `0`: it contains `0` and, with each of
  its points `w`, the segment from `0` to `w`;
* `ρ 0` lifts the holonomy of the complete structure: the Möbius transformation of the matrix
  `ρ 0 γ` is the isometry `γ` itself, for every `γ` in `Γ`;
* the family is analytic: each entry of the matrix `ρ w γ` is an analytic function of `w` on `U`;
* for every `w` in `U` the matrix `ρ w m` is upper triangular with the diagonal entries
  `exp (w / 2)` and `exp (-w / 2)`;
* the function `v` is analytic on `U` and `v 0 = 2 π i`;
* the derivative of `v` at `0` has positive imaginary part;
* for every `w` in `U` the matrix `ρ w l` is upper triangular with the diagonal entries
  `exp (v w / 2)` and `exp (-v w / 2)`, so that `ρ 0 l` has the eigenvalue `-1`.

The second diagonal entries are the inverses of the first, since the matrices have determinant
`1`. On the set `U` the function `v` is determined by the family `ρ`, and the values of both at
a point `w` of `U` are the analytic continuations of their germs at `0` along the segment from
`0` to `w`: deformations that agree near `0` agree wherever both are defined. A domain that is
only connected could wind around a singular parameter and come back near `0` on another branch
of the family; this is excluded. When `m` and `l`
are the translations by `a` and `b`, the derivative of `v` at `0` is `b / a`, the shape of the
cusp, so the condition says that `b / a` lies in the upper half plane: this fixes the
orientation, since the mirror image of the structure, with the translations by the complex
conjugates of `a` and `b`, does not satisfy it. -/
def IsHolonomyDeformation (S : CompleteStructure X) (m l : S.Γ) (U : Set ℂ)
    (ρ : ℂ → S.Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : ℂ → ℂ) : Prop :=
  IsOpen U ∧ StarConvex ℝ (0 : ℂ) U ∧ (0 : ℂ) ∈ U ∧
    (∀ γ : S.Γ, moebius (ρ 0 γ) = γ) ∧
    (∀ (γ : S.Γ) (i j : Fin 2), AnalyticOnNhd ℂ (fun w => ρ w γ i j) U) ∧
    (∀ w ∈ U, ρ w m 1 0 = 0 ∧ ρ w m 0 0 = exp (w / 2)) ∧
    AnalyticOnNhd ℂ v U ∧ v 0 = 2 * Real.pi * I ∧ 0 < (deriv v 0).im ∧
    ∀ w ∈ U, ρ w l 1 0 = 0 ∧ ρ w l 0 0 = exp (v w / 2)

/-- The hyperbolic structure with developing pair `P` on the space `X`, which has the complete
hyperbolic structure `S`, is the deformed structure with parameter `u`, with respect to the
covering transformations `m` and `l`, and `v` is the parameter of `l`:

* some deformation `ρ` of the holonomy of `S`, normalised at `m` and `l`, has `u` in its domain,
  which is star-shaped about `0`, and the value `v` of its function for `l` at `u`: so `ρ u m`
  and `ρ u l` are upper triangular with first diagonal entries `exp (u / 2)` and `exp (v / 2)`,
  and `ρ u` is joined to `ρ 0` by the homomorphisms `ρ (t u)`, `0 ≤ t ≤ 1`;
* `P` is obtained by deforming `S`: a path of hyperbolic structures on `X` leads from `S` to `P`,
  and its structure at each time `t` has the holonomy `ρ (t u)`, so that the holonomy of each `γ`
  is the Möbius transformation of the matrix `ρ (t u) γ`; at `t = 1` this is the holonomy `ρ u`
  of `P`;
* the end with group generated by `m` and `l` has, for `P` and some direction of its axis, a
  complex length with the values `u` at `m` and `v - 2 π i` at `l`, and it is a cusp of `P` or a
  tube end along this axis with this lifted holonomy: for `u ≠ 0` it has the form required for
  generalized Dehn surgery, with these lifted holonomies of `m` and `l`, and for `u = 0` it is a
  cusp and `v = 2 π i`;
* for `u = 0` the structure `P` is complete. -/
def IsDeformedStructure (S : CompleteStructure X) (m l : S.Γ) (u v : ℂ)
    (P : DevelopingPair S.homeomorph) : Prop :=
  (∃ (U : Set ℂ) (ρ : ℂ → S.Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (vf : ℂ → ℂ)
      (c : Path S.developingPair P),
      IsHolonomyDeformation S m l U ρ vf ∧ u ∈ U ∧ vf u = v ∧
        ∀ (t : unitInterval) (γ : S.Γ), (c t).hol γ = moebius (ρ ((t : ℝ) * u) γ)) ∧
    (∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
      P.IsComplexLength m l g L ∧ (P.IsCuspEnd m l ∨ P.IsTubeEndAlong m l g L) ∧
        L (1, 0) = u ∧ L (0, 1) = v - 2 * Real.pi * I) ∧
    (u = 0 → P.IsComplete)

end IsDeformedFigureEight

/-- The set `Z` with the distance function `d`, which receives the complement of the figure-eight
knot `E` in the 3-sphere by the map `f`, is the *deformed hyperbolic structure* `E_u` of
hyperbolic Dehn surgery: the completion of the hyperbolic structure on the complement that is
obtained from the complete structure by the deformation `ρ_u` of its holonomy.

In detail, there are a complete hyperbolic structure `S` on the complement, so that `H³` is its
universal cover; a meridian `μ` and the longitude `λ` of the knot, a peripheral pair in the
fundamental group of the complement, with covering transformations `m` and `l`; a complex number
`v`, the value `v_λ(u)`; and a hyperbolic structure `P` on the complement, such that

* a path of hyperbolic structures on the complement leads from `S` to `P`, with the holonomy
  `ρ_{t u}` at each time `t`, so that `P` has the holonomy `ρ_u`; here `ρ_w` is a family of
  homomorphisms from the knot group to `SL(2, ℂ)`, analytic in the parameter `w` on an open
  neighbourhood of `0` that is star-shaped about `0` and contains `u`, in which `ρ_0` lifts the
  holonomy of the complete structure,
  `ρ_w(μ)` is upper triangular with the diagonal entries `exp (w / 2)`, `exp (-w / 2)` and
  `ρ_w(λ)` is upper triangular with the diagonal entries `exp (v_λ(w) / 2)`, `exp (-v_λ(w) / 2)`,
  for an analytic function `v_λ` with `v_λ(0) = 2 π i` whose derivative at `0` has positive
  imaginary part;
* the end of the complement has, for `P`, the complex lengths `u` and `v_λ(u) - 2 π i`, the
  lifted holonomies of `μ` and `λ`; so for `u ≠ 0` it has generalized Dehn surgery coefficient
  `(p, q)` for the real numbers with `p u + q (v_λ(u) - 2 π i) = 2 π i`, and for `u = 0` it is a
  cusp and `P` is complete;
* `f` makes `Z` with the distance `d` the metric completion of the complement with the distance
  of `P`.

The family joins `ρ_0` to `ρ_u` along the segment from `0` to `u`, and the values `ρ_u` and
`v_λ(u)` are the analytic continuations along this segment of the germs of the family at `0`.
For `u` near `0` this is the deformation of the source; a family that is continued around a
singular parameter and comes back to `u` on another branch is not admitted.

For `u = 0` the structure `P` is complete, and `E_0` is the complement itself with the distance
of a complete hyperbolic structure. For `u ≠ 0` the definition says nothing about the points of
`Z` outside the image of `f`; by Thurston's hyperbolic Dehn surgery theorem, which is not part
of the definition, `Z` is then a closed hyperbolic manifold when `p` and `q` are coprime
integers.

The knot group acts on `H³` through `IsDeformedFigureEight.deck`, for a base point `p` of `H³`,
and the meridian and the longitude are oriented as in `Knot.IsPeripheralPair`. The quantity `v`
of the source is `v_λ(u) - 2 π i`; the function `H` of the volume conjecture does not enter, and
the equality of `v_λ(u) - 2 π i` with `2 H'(u) - 2 π i` is not assumed.

See more: murakami-intro-volume-conjecture p.30
Convention: `u` need not be small: `ρ_u` is the analytic continuation of the deformation along the segment from `0` to `u` (the domain is star-shaped about `0`); `E_u` is a relation, holding of every metric completion of the deformed structure; the orientation is fixed by `Im v_λ'(0) > 0`, the cusp shape. -/
def IsDeformedFigureEight (u : ℂ) {Z : Type*} (d : Z → Z → ℝ≥0∞)
    (f : ↥Knot.figureEight.toSphere.complement → Z) : Prop :=
  ∃ (S : CompleteStructure ↥Knot.figureEight.toSphere.complement) (p : UpperHalfSpace)
    (μ l : FundamentalGroup ↥Knot.figureEight.toSphere.complement (S.proj p)) (v : ℂ)
    (P : DevelopingPair S.homeomorph),
    Knot.IsPeripheralPair Knot.figureEight.toSphere μ l ∧
      IsDeformedFigureEight.IsDeformedStructure S (IsDeformedFigureEight.deck S p μ)
        (IsDeformedFigureEight.deck S p l) u v P ∧
      IsMetricCompletion P.hyperbolicEDist d f

end Hyperbolic
