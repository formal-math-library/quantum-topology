/-
Euler numbers of spanning surfaces of oriented links.
-/
import Canon.Knot.LinkingNumber
import Canon.Knot.SpanningSurface
import Canon.Knot.SphereSeifertMatrix
import Canon.Knot.Stereographic
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Euler numbers of spanning surfaces

A spanning surface `F` of an oriented link `L` has an Euler number, which can be read off in the
3-sphere, as minus the linking number of `L` with its push-off into `F`, or in the 4-ball, as the
algebraic number of zeros of a section of the normal bundle of the pushed-in surface that
restricts to the framing of a Seifert surface on the link.

## Main definitions

* `Knot.Link.IsBoundaryEulerNumber L F e`: `e = -lk (L, L̂)` for the push-off `L̂` of `L` into
  `F`.
* `Knot.Link.IsEulerNumber L F' e`: `F'` is a pushed-in spanning surface of `L` and `e` is the
  sum of the local indices of its normal section extending the Seifert framing of `L`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.Link

variable {n : ℕ}

/-- The integer `e` is the **oriented Euler number** `e (F, L)` of the spanning surface `F` of the
oriented link `L`, read off on the boundary: `e (F, L) = -lk (L, L̂)`, the total linking number of
the link `L` with the link `L̂`, that is `-∑ᵢⱼ lk (Lᵢ, L̂ⱼ)` over all pairs of indices.  Here
`L̂ⱼ` is a parallel copy of `Lⱼ` pushed into `F`, oriented along `Lⱼ`, given by a periodic field
`v j` of vectors that point into `F` along `Lⱼ` and are nowhere tangent to `Lⱼ`: the copy is
`t ↦ Lⱼ t + ε • v j t` for small `ε > 0`, which is homotopic in the complement of the link to a
parallel copy lying in `F`.  It differs from the unoriented Euler number, the sum over `i = j`
alone, by twice the total linking number of `L`.

See more: kindred-geometric-flyping p.8; kindred-geometric-flyping p.7
Convention: the oriented number `e (F, L)`, so with all cross terms between components; `F` must be a spanning surface of `L`; linking numbers are Gauss integrals in `ℝ³`. -/
def IsBoundaryEulerNumber (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (e : ℤ) : Prop :=
  L.IsSpanningSurface F ∧
  ∃ v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
    (∀ j, ContDiff ℝ ∞ (v j) ∧ Function.Periodic (v j) (2 * Real.pi)) ∧
    (∀ j t, v j t ∈ posTangentConeAt F (L j t) ∧ ∀ c : ℝ, v j t ≠ c • deriv (L j) t) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      e = -∑ i, ∑ j, curveLinkingNumber (L i) (fun t => L j t + ε • v j t)

/-- The integer `k` is the local index at the point `p` of the field `s` of normal vectors of the
surface `F'` in `ℝ⁴`, at a transverse zero.  If `φ` parametrizes `F'` near `p`, then `k` is the
sign of the determinant of the four vectors `∂₁φ, ∂₂φ, ∂₁(s ∘ φ), ∂₂(s ∘ φ)` at `p`, which is
not zero: the normal plane is oriented so that a frame of `F'` followed by one of the normal
plane is positive in `ℝ⁴`.  Another parametrization multiplies the determinant by a square. -/
def IsEulerNumber.IsLocalIndex (F' : Set (EuclideanSpace ℝ (Fin 4)))
    (s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (p : EuclideanSpace ℝ (Fin 4))
    (k : ℤ) : Prop :=
  ∃ φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4),
    ContDiffAt ℝ 1 φ 0 ∧ φ 0 = p ∧ (∀ᶠ q in 𝓝 0, φ q ∈ F') ∧
      let D := (Matrix.of ![(fderiv ℝ φ 0 (1, 0)).ofLp, (fderiv ℝ φ 0 (0, 1)).ofLp,
        (fderiv ℝ (s ∘ φ) 0 (1, 0)).ofLp, (fderiv ℝ (s ∘ φ) 0 (0, 1)).ofLp]).det
      (0 < D ∧ k = 1) ∨ (D < 0 ∧ k = -1)

/-- The integer `e` is the sum of the local indices of a section of the normal bundle of the
surface `F'` in `ℝ⁴` that restricts to the framing of `L` by a Seifert surface.  In detail, there
are a Seifert surface `S` of `L` with normal field `ν` and a smooth field `s` on `ℝ⁴` such that

* on `F'` the vectors of `s` are orthogonal to `F'`, so that they form a section of the normal
  bundle;
* along the link the section is the normal class of the vector `ν`, carried into `S³`: the two
  differ by a tangent vector of `F'`;
* the section has finitely many zeros, all transverse, and `e` is the sum of their local
  indices. -/
def IsEulerNumber.IsIndexSum (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F' : Set (EuclideanSpace ℝ (Fin 4))) (e : ℤ) : Prop :=
  ∃ (S : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
    IsSphereSeifertMatrix.IsOrientedSurface L S ν ∧ ContDiff ℝ ∞ s ∧
    (∀ p ∈ F', ∀ w ∈ tangentConeAt ℝ F' p, inner ℝ (s p) w = 0) ∧
    (∀ i t, s (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4)) -
        fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L i t) (ν (L i t)) ∈
      Submodule.span ℝ (tangentConeAt ℝ F' (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4)))) ∧
    ∃ (Z : Finset (EuclideanSpace ℝ (Fin 4))) (index : EuclideanSpace ℝ (Fin 4) → ℤ),
      (↑Z = {p ∈ F' | s p = 0}) ∧ (∀ p ∈ Z, IsEulerNumber.IsLocalIndex F' s p (index p)) ∧
        e = ∑ p ∈ Z, index p

/-- The integer `e` is the oriented **Euler number** `e (F, L)` of a spanning surface `F` of the
oriented link `L` in `ℝ³ ⊂ S³ = ∂B⁴`, the algebraic self-intersection number of the closed
surface obtained by pushing the interior of `F` into the 4-ball and capping off with a Seifert
surface of `L`.  The pushed-in surface `F'` is the argument; the self-intersection number is
computed as the sum of the local indices of a section of its normal bundle that restricts to the
framing of the Seifert surface on the link (`Knot.Link.IsEulerNumber.IsIndexSum`).

See more: kindred-geometric-flyping p.7
Convention: `F'` must be `IsPushedIn` from some spanning surface of `L`; `ℝ³` lies in `S³` by `Knot.stereoInv`, oriented as the boundary of the standard `B⁴`, outward normal first; the capping surface enters only through the framing that it induces on `L`; no orientation of `F'` is used. -/
def IsEulerNumber (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F' : Set (EuclideanSpace ℝ (Fin 4))) (e : ℤ) : Prop :=
  (∃ F : Set (EuclideanSpace ℝ (Fin 3)), L.IsSpanningSurface F ∧ L.IsPushedIn F F') ∧
    IsEulerNumber.IsIndexSum L F' e

end Knot.Link
