/-
The Murasugi invariant of a link, and the signature and the slope of a spanning surface.
-/
import Canon.Knot.GordonLitherlandForm
import Canon.Knot.Signature
import Canon.Knot.SurfaceEulerNumber
import Mathlib.Algebra.BigOperators.Expect

/-!
# The Murasugi invariant of a link, and the signature and the slope of a spanning surface

The signature of a link with several components and the Euler number of a spanning surface depend
on the directions of the components.  Their averages over all orientations of the link do not.
The signature of a spanning surface, orientable or not, is that of its Gordon–Litherland form.

## Main definitions

* `FurtherTheorems.GordonLitherland.IsMurasugiInvariant L ξ`: `ξ` is the Murasugi invariant of the
  link `L`, the average of its signatures.
* `FurtherTheorems.GordonLitherland.IsSlope L F s`: `s` is the slope of the spanning surface `F` of
  the link `L`, minus the average of its oriented Euler numbers.
* `FurtherTheorems.GordonLitherland.IsSurfaceSignature F k`: `k` is the signature of the spanning
  surface `F`, that of its Goeritz matrices.
-/

open scoped Manifold BigOperators
open AlgebraicTopology Knot

namespace FurtherTheorems.GordonLitherland

variable {n : ℕ}

/-- The rational number `ξ` is the **Murasugi invariant** `ξ (L)` of the link `L` in `ℝ³`: the
average of the signatures of `L` over all `2 ^ n` orientations of its `n` components.

See more: kindred-geometric-flyping p.8
Convention: the signature is `Knot.IsSignature`, negative for positive links; the orientations of `L` are the links `L.reorient ε`; the link lies in `ℝ³`, the 3-sphere minus a point. -/
def IsMurasugiInvariant (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (ξ : ℚ) : Prop :=
  ∃ σ : (Fin n → Bool) → ℤ, (∀ ε, IsSignature (L.reorient ε) (σ ε)) ∧ ξ = 𝔼 ε, (σ ε : ℚ)

/-- The rational number `s` is the **slope** `s (F)` of the spanning surface `F` of the link `L` in
`ℝ³`: minus the unoriented Euler number `e (F)`, the average of the oriented Euler numbers
`e (F, L)` over all `2 ^ n` orientations of the `n` components of `L`.

See more: kindred-geometric-flyping p.8
See more: kindred-geometric-flyping p.7
Convention: the oriented Euler numbers are read off on the boundary, by `Knot.Link.IsBoundaryEulerNumber`; the orientations of `L` are the links `L.reorient ε`. -/
def IsSlope (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (s : ℚ) : Prop :=
  ∃ e : (Fin n → Bool) → ℤ, (∀ ε, (L.reorient ε).IsBoundaryEulerNumber F (e ε)) ∧
    s = -𝔼 ε, (e ε : ℚ)

/-- The integer matrix `A` is a Goeritz matrix of the spanning surface `F`: the matrix
`(⟨aᵢ, aⱼ⟩)` of the Gordon–Litherland form of `F` in some ordered basis `a₁, …, aₘ` of
`H₁(F; ℤ)`. -/
def IsSurfaceSignature.IsGoeritzMatrix (F : Set (EuclideanSpace ℝ (Fin 3))) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ (G : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)))
    (a : Module.Basis (Fin m) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))),
    IsGordonLitherlandForm F G ∧ ∀ i j, A i j = G (a i) (a j)

/-- The integer `k` is the **signature** `σ (F)` of the spanning surface `F` in `ℝ³`, orientable or
not, connected or not: the surface has a Goeritz matrix, the matrix of its Gordon–Litherland form in
an ordered basis of `H₁(F; ℤ)`, and every such matrix has the signature `k`.

See more: kindred-geometric-flyping p.8
Convention: no basis is chosen; the matrix may have size `0`, when the signature is `0`. -/
def IsSurfaceSignature (F : Set (EuclideanSpace ℝ (Fin 3))) (k : ℤ) : Prop :=
  (∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), IsSurfaceSignature.IsGoeritzMatrix F A) ∧
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), IsSurfaceSignature.IsGoeritzMatrix F A →
      (A.map (Int.cast : ℤ → ℝ)).signature = k

end FurtherTheorems.GordonLitherland
