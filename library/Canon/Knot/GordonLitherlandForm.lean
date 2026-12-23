/-
The Gordon–Litherland form of a surface in Euclidean 3-space.
-/
import Canon.Knot.LinkingNumber
import Canon.Knot.SpanningSurface
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.SingularHomology.PathChain
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The Gordon–Litherland form

Let `F` be a compact surface in `ℝ³`, orientable or not.  The ends of short normal segments of
`F` form a two-sheeted cover of `F` disjoint from it.  A closed curve `b` of `F` has a double
cover in it, the two-sided push-off `τ b`, oriented along `b`, and the Gordon–Litherland form on
`H₁(F; ℤ)` is `(a, b) ↦ lk (a, τ b)`.

When the normal line of `F` along `b` is trivial, `τ b` consists of the push-offs to both sides;
otherwise it is one curve running twice along `b`.  Both cases are covered by running twice
around `b` along each of the two unit normal fields `± ν`: this gives `τ b` twice.

## Main definitions

* `Knot.IsTransferLinkingNumber F a b m`: `m` is the linking number of the curve `a` with the
  two-sided push-off of the curve `b` of `F`.
* `Knot.IsGordonLitherlandForm F G`: `G` is the Gordon–Litherland form of the spanning surface
  `F` on its first singular homology `H₁(F; ℤ)`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology CategoryTheory Simplicial

noncomputable section

namespace Knot

/-- The vector field `ν` along the curve `b` is a smooth unit normal field of the surface `F`: at
every time it has length one and is orthogonal to the tangent vectors of `F` at the point of the
curve.  It is a field along the real line, so after one period it may have changed sign. -/
def IsTransferLinkingNumber.IsNormalAlong (F : Set (EuclideanSpace ℝ (Fin 3)))
    (b ν : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ ∞ ν ∧
    ∀ t, ‖ν t‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F (b t), inner ℝ (ν t) w = 0

/-- The integer `m` is the **transfer linking number** `lk (a, τ b)` of the closed curves `a`,
`b` of period `2π` on the surface `F` in `ℝ³`, where `τ b` is the two-sided push-off of `b`, the
double cover of `b` among the ends of short normal segments of `F`, oriented along `b`.

Let `ν` be a smooth unit normal field of `F` along `b`.  As `t` runs through one period, each of
the curves `t ↦ b (2t) ± ε • ν (2t)` runs twice along `b`, and together they run twice along
`τ b`, whether or not `ν` changes sign around `b`.  So their linking numbers with `a` add up to
`2 m` for all small `ε > 0`.

See more: kindred-geometric-flyping p.8
Convention: linking numbers are Gauss integrals in `ℝ³`; the value is meant for smooth curves of period `2π` lying in a compact smooth surface `F`. -/
def IsTransferLinkingNumber (F : Set (EuclideanSpace ℝ (Fin 3)))
    (a b : ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℤ) : Prop :=
  ∃ ν, IsTransferLinkingNumber.IsNormalAlong F b ν ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (fun t => b (2 * t) + ε • ν (2 * t)) +
        curveLinkingNumber a (fun t => b (2 * t) - ε • ν (2 * t)) = 2 * m

/-- The class in `H₁(F; ℤ)` of the closed curve `a` of `F`: the homology class of the singular
`1`-simplex `t ↦ a (exp (2πit))`, with coefficient `1`. -/
def IsGordonLitherlandForm.curveClass {F : Set (EuclideanSpace ℝ (Fin 3))} (a : C(Circle, F)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of F) :=
  let C := Hurewicz.chains F (ModuleCat.of ℤ (ULift.{0} ℤ))
  (C.liftCycles ((TopCat.toSSet.obj (TopCat.of F)).ιChainComplex
      (Hurewicz.pathSimplex (FundamentalGroup.circleLoop a))) 0 (ChainComplex.next_nat_succ 0)
      (by rw [Hurewicz.ι_d_one, Hurewicz.δ_zero_pathSimplex, Hurewicz.δ_one_pathSimplex,
        sub_self]) ≫ C.homologyπ 1).hom ⟨1⟩

/-- The bilinear form `G` on the first singular homology `H₁(F; ℤ)` of a surface `F` spanning a
link in `ℝ³` is the **Gordon–Litherland form** `G (x, y) = lk (x, τ y)`: whenever `a` and `b` are
smooth closed curves of `F`, the value of `G` at their classes is the transfer linking number of
`a` with `b`.  The curves need not be embedded or disjoint, and may lie in different components
of `F`.

See more: kindred-geometric-flyping p.8
Convention: a relation saying that `G` is the form, which requires `F` to span some link, orientable or not, connected or not; the link is determined by `F`, so it is not an argument. -/
def IsGordonLitherlandForm (F : Set (EuclideanSpace ℝ (Fin 3)))
    (G : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of F))) : Prop :=
  (∃ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.IsSpanningSurface F) ∧
    ∀ a b : C(Circle, F),
      ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      ContDiff ℝ ∞ (fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
        IsTransferLinkingNumber F
          (fun t => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (G (IsGordonLitherlandForm.curveClass a) (IsGordonLitherlandForm.curveClass b))

end Knot
