/-
Seifert matrices of links in the 3-sphere.
-/
import Canon.Knot.SeifertMatrix
import Canon.Knot.SeifertSurface
import Canon.Knot.Sphere

/-!
# Seifert matrices of links in the 3-sphere

A Seifert matrix of an oriented link is the matrix, in a basis of the first homology of a Seifert
surface `F` of the link, of the Seifert form `(x, y) ↦ lk (x, y⁺)`, where `y⁺` is `y` pushed off
`F` to its positive side.  The surface is compact and oriented and its oriented boundary is the
link.  For a link with several components it need not be connected, and its first homology is
then the sum of the first homology groups of its components.

Euclidean space sits in the 3-sphere as the complement of a point, and every link of the
3-sphere can be moved off that point, so the Seifert surfaces are taken in `ℝ³`.

## Main definitions

* `Knot.IsSphereSeifertMatrix L S`: the integer square matrix `S` is a Seifert matrix of the
  link `L` of the 3-sphere.

It is built from two auxiliary definitions:

* `Knot.IsSphereSeifertMatrix.IsOrientedSurface L F ν`: `F` is a Seifert surface of the link `L`
  of `ℝ³`, and `ν` is the unit normal field of `F` for which the orientation of `F` induces the
  given directions of the components of `L`;
* `Knot.IsSphereSeifertMatrix.OnSurface F ν S`: `S` is the matrix of the Seifert form of `F`,
  pushed off along `ν`, in some basis of the first homology of `F`.

For a connected surface these are the data of `Knot.IsSeifertMatrix`, the Seifert matrices of
links of `ℝ³` read off connected surfaces.
-/

open scoped Manifold ContDiff Topology
open Metric

namespace Knot

variable {n : ℕ}

/-- The set `F` is a compact oriented surface in `ℝ³`, with any number of components, whose
oriented boundary is the link `L`, and `ν` is its positive unit normal field.  In detail:

* `F` is a Seifert surface of `L` (`Knot.Link.IsSeifertSurface`): a compact orientable surface,
  smoothly embedded, with boundary the link and without closed components;
* `ν` is a smooth vector field on `ℝ³` that has length one at the points of `F` and is orthogonal
  there to the velocity `w` of every curve `γ` that starts at time `0` and stays in `F`;
* whenever such a curve starts at a point `L i t` of the link, `det (w, ν, L_i'(t)) ≥ 0`: the
  vector `ν × L_i'(t)` points into the surface.

The last condition says that the orientation of `F` for which `ν` is the positive normal induces
on every boundary circle the direction in which `L` runs along it, with the usual rule that an
outward vector followed by the direction of the boundary is a positive frame of the surface. -/
def IsSphereSeifertMatrix.IsOrientedSurface (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  L.IsSeifertSurface F ∧ ContDiff ℝ ∞ ν ∧ (∀ p ∈ F, ‖ν p‖ = 1) ∧
    ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧
          ∀ i t, γ 0 = L i t →
            0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det

/-- The integer matrix `S` is a matrix of the Seifert form of the surface `F` in `ℝ³`, pushed
off along the vector field `ν`, in a basis of the first homology of `F` with integer
coefficients.

There are closed curves `a₁, …, aᵣ` in `F`, smooth as curves `t ↦ aᵢ (exp (it))` in `ℝ³`, whose
classes form a basis of the first homology of `F`: for every point `x₀` of `F`, the classes of
the curves that can be joined to `x₀` inside `F`, which are the curves in the component of `x₀`,
form a basis of the abelianised fundamental group of `F` at `x₀`, the first homology of that
component.  In this basis the Seifert form has the matrix `S₀` whose entry `S₀ k l` is the
linking number of `a_k` with the push-off `t ↦ a_l (exp (it)) + ε • ν (a_l (exp (it)))` of `a_l`,
for every small enough `ε > 0`.  The matrix `S` is the matrix of the form in the basis
`e_j = ∑ᵢ P i j • [aᵢ]`, where `P` is an integer matrix with determinant `1` or `-1`:
`S = Pᵀ S₀ P`.  As `P` runs through these matrices, `e` runs through all bases of the first
homology.  The curves need not be embedded. -/
def IsSphereSeifertMatrix.OnSurface (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ (a : Fin r → C(Circle, F)) (S₀ P : Matrix (Fin r) (Fin r) ℤ),
    (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
    (∀ x₀ : F, ∃ b : Module.Basis {i // Joined x₀ (a i 1)} ℤ
        (Additive (Abelianization (FundamentalGroup F x₀))),
      ∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i.1) ∧
        b i = Additive.ofMul (Abelianization.of g)) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k l, S₀ k l =
      curveLinkingNumber (fun t => (a k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        fun t => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) + ε • ν (a l (Circle.exp t))) ∧
    IsUnit P.det ∧ S = P.transpose * S₀ * P

/-- The integer square matrix `S` is a **Seifert matrix** of the oriented link `L` of the
3-sphere: the matrix of the Seifert form `(x, y) ↦ lk (x, y⁺)` of a Seifert surface of the link
in a basis of the first homology of the surface.  The Seifert surface is taken in `ℝ³`, seen in
the 3-sphere through `Knot.Link.toSphere`: there are a link `k` of `ℝ³` whose image in the
3-sphere is isotopic to `L`, a compact oriented surface `F` in `ℝ³` with oriented boundary `k`,
of one or several components, with positive unit normal field `ν`, and a basis `e₁, …, e_r` of
`H₁(F; ℤ)` such that the entry `S i j` is the linking number of `eᵢ` with the push-off of `eⱼ`
to the positive side of `F`.

The link is a parametrized link, which stands for an oriented link, and the relation only
depends on its isotopy class in the 3-sphere.

See more: livingston-survey-knot-concordance p.4
Convention: the Seifert surface lies in `ℝ³`, the 3-sphere minus the pole `(0, 0, 0, 1)`, and its boundary is a link whose image in the 3-sphere is isotopic to the given link; it has no closed component and need not be connected; linking numbers are Gauss integrals; the entry `(i, j)` is `lk (eᵢ, eⱼ⁺)`. -/
def IsSphereSeifertMatrix {r : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (S : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    L.IsotopicB k.toSphere ∧ IsSphereSeifertMatrix.IsOrientedSurface k F ν ∧
      IsSphereSeifertMatrix.OnSurface F ν S

end Knot
