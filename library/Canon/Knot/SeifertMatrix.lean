/-
Seifert matrices of links in Euclidean 3-space.
-/
import Canon.Knot.Seifert
import Canon.Knot.LinkingNumber
import Canon.FundamentalGroup.FreeLoop
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Seifert matrices

Let `L` be an oriented link in `ℝ³ = EuclideanSpace ℝ (Fin 3)` and `F` a compact connected
oriented surface smoothly embedded in `ℝ³` whose oriented boundary is `L`.  The orientation of
`F` singles out one of its two unit normal fields, the positive one `ν`.  Pushing a closed curve
`c` of `F` a little along `ν` gives a curve `c⁺` off the surface, and
`(x, y) ↦ lk (x, y⁺)` is a bilinear form on the first homology of `F`, the Seifert form.  A
Seifert matrix of `L` is the matrix of this form in a basis of the first homology.

## Main definitions

* `Knot.IsSeifertMatrix L S`: the integer square matrix `S` is a Seifert matrix of the link `L`.

It is built from four auxiliary definitions:

* `Knot.IsSeifertMatrix.pushOff ν ε c`: the curve `c` moved by `ε` along the vector field `ν`;
* `Knot.IsSeifertMatrix.IsOrientedSurface L F ν`: `F` is a compact connected surface in `ℝ³`
  with boundary `L`, and `ν` is the unit normal field of `F` for which the orientation of `F`
  induces the given directions of the components of `L`;
* `Knot.IsSeifertMatrix.OfCurves ν c S`: `S` is the matrix of the linking numbers of the closed
  curves `c i` with the push-offs of the curves `c j` along `ν`;
* `Knot.IsSeifertMatrix.OnSurface F ν S`: `S` is the matrix of the Seifert form of `F`, pushed
  off along `ν`, in some basis of the first homology of `F`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

variable {n : ℕ}

/-- The push-off of a curve `c` in `ℝ³` by the amount `ε` along a vector field `ν`: the curve
`t ↦ c t + ε • ν (c t)`. -/
def IsSeifertMatrix.pushOff (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t => c t + ε • ν (c t)

/-- The set `F` is a compact connected oriented surface in `ℝ³` whose oriented boundary is the
link `L`, and `ν` is its positive unit normal field.  In detail:

* with the subspace topology `F` is a connected orientable surface of some genus with one
  boundary circle for each component of `L` and no puncture;
* near its points off the link, `F` is a smooth surface without boundary, and near the points of
  the link it is a smooth surface whose boundary curve is the link;
* `ν` is a smooth vector field on `ℝ³` that has length one at the points of `F` and is orthogonal
  there to the velocity `w` of every curve `γ` that starts at time `0` and stays in `F`;
* whenever such a curve starts at a point `L i t` of the link, `det (w, ν, L_i'(t)) ≥ 0`: the
  vector `ν × L_i'(t)` points into the surface.

The last condition says that the orientation of `F` for which `ν` is the positive normal (a
tangent frame followed by `ν` is a positive frame of `ℝ³`) induces on every boundary component
the direction in which `L` runs along it, with the usual rule that an outward vector followed by
the direction of the boundary is a positive frame of the surface.  For the unit circle
`t ↦ (cos t, sin t, 0)` and the flat disc it bounds, `ν` is the constant field `(0, 0, 1)`. -/
def IsSeifertMatrix.IsOrientedSurface (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∃ g, Surface.IsOfType F g n 0) ∧
    (∀ p ∈ F \ L.carrier, IsSurfaceAt F p) ∧
    (∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p) ∧
    ContDiff ℝ ∞ ν ∧ (∀ p ∈ F, ‖ν p‖ = 1) ∧
    ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧
          ∀ i t, γ 0 = L i t →
            0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det

/-- The integer matrix `S` is the matrix of linking numbers of the closed curves `c₁, …, cᵣ` of
`ℝ³` with their push-offs along the vector field `ν`: the entry `S i j` is the linking number of
`cᵢ` with the push-off of `cⱼ` by `ε` along `ν`, for every small enough `ε > 0`.  The first
index is that of the curve that stays, the second that of the curve that is pushed off. -/
def IsSeifertMatrix.OfCurves (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {r : ℕ}
    (c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
    S i j = curveLinkingNumber (c i) (IsSeifertMatrix.pushOff ν ε (c j))

/-- The integer matrix `S` is a matrix of the Seifert form of the surface `F` in `ℝ³` pushed off
along the vector field `ν`: there are closed curves `a₁, …, aᵣ` in `F`, smooth as curves
`t ↦ aᵢ (exp (it))` in `ℝ³`, whose classes form a basis of the first homology of `F` with integer
coefficients, such that `S` is the matrix of their linking numbers with their push-offs: `S i j`
is the linking number of `aᵢ` with the push-off of `aⱼ` by `ε` along `ν`, for every small enough
`ε > 0`.  The curves need not be embedded.  The first homology of `F` is taken as the abelianised
fundamental group at a base point `x₀`, in which a closed curve has a well-defined class: the
image of any element of the fundamental group representing it. -/
def IsSeifertMatrix.OnSurface (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ (x₀ : F) (a : Fin r → C(Circle, F))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
    (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
    (∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g)) ∧
    IsSeifertMatrix.OfCurves ν (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S

/-- The integer square matrix `S` is a **Seifert matrix** of the oriented link `L` in `ℝ³`:
there are a compact connected oriented surface `F` smoothly embedded in `ℝ³` with oriented
boundary `L` (a Seifert surface of `L`), with positive unit normal field `ν`, and closed curves
`a₁, …, aᵣ` in `F` whose classes form a basis of `H₁(F; ℤ)`, such that
`S i j = lk (aᵢ, aⱼ⁺)`, where `aⱼ⁺` is `aⱼ` pushed off the surface in the direction of `ν` and
`lk` is the linking number.  In other words `S` is the matrix of the Seifert form
`(x, y) ↦ lk (x, y⁺)` of some Seifert surface of `L` in some basis of its first homology.  For a
knot and a surface of genus `g` the matrix has size `2 g`.

See more: livingston-survey-knot-concordance p.4
See more: ohtsuki-problems-invariants p.68
Convention: the link lies in `ℝ³`, the 3-sphere minus a point, and has any number of components, the source's case being a knot; the linking number is the Gauss integral, and the first homology of the connected surface is its abelianised fundamental group. -/
def IsSeifertMatrix (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    IsSeifertMatrix.IsOrientedSurface L F ν ∧ IsSeifertMatrix.OnSurface F ν S

end Knot
