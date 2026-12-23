/-
The gradings and the renormalised generators of the theorem of Morton and Samuelson.
-/
import Canon.EllipticHall.Basic
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegree

/-!
# Gradings and renormalised generators

The skein algebra of the thickened torus and the elliptic Hall algebra at `q = t = s⁻²` are
compared by sending the decorated curve `P_x` to the renormalised generator
`w_x = (q^(d/2) - q^(-d/2)) u_x`, where `d` is the greatest common divisor of the entries of `x`;
the isomorphism is `Homfly.TorusAlgebra.mortonSamuelsonIso`.  Both algebras are graded by `ℤ²`, the
first by the homology classes of links and the second by the indices of the generators.

## Main definitions

* `EllipticHall.DiagonalAlgebra.w s x`: the renormalised generator `w_x`.
* `EllipticHall.DiagonalAlgebra.gradedPiece s n`: the elements of degree `n`.
* `Homfly.TorusAlgebra.gradedPiece v s n`: the combinations of links of homology class `n`.
-/

noncomputable section

namespace EllipticHall.DiagonalAlgebra

variable {K : Type*} [Field K]

/-- The renormalised generator `w_x = (q^(d/2) - q^(-d/2)) u_x` of the elliptic Hall algebra at
`q = t = s⁻²`, `d` the greatest common divisor of the entries of `x`.

See more: morton-samuelson-homflypt-skein-algebra p.26
Convention: q^(1/2) = s⁻¹, so the scalar is s^(-d) - s^d. -/
def w (s : Kˣ) (x : Index) : DiagonalAlgebra s :=
  ((s : K)⁻¹ ^ Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 -
    (s : K) ^ Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2) • u s x

/-- The part of degree `n` of the elliptic Hall algebra at `q = t = s⁻²`, the generator `u_x`
having degree `x`: the span of the products `u_(x₁) ⋯ u_(x_m)` with `x₁ + ⋯ + x_m = n`.

See more: burban-schiffmann-hall-algebra-elliptic p.47 -/
def gradedPiece (s : Kˣ) (n : ℤ × ℤ) : Submodule K (DiagonalAlgebra s) :=
  Submodule.span K
    {e | ∃ l : List Index, (l.map fun x : Index => (x : ℤ × ℤ)).sum = n ∧ e = (l.map (u s)).prod}

end EllipticHall.DiagonalAlgebra

namespace Homfly.TorusAlgebra

open scoped Manifold ContDiff
open Skein

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The part of degree `n` of the skein algebra of the thickened torus, the degree of a framed
oriented link being its homology class: the span of the links whose components have classes with
sum `n`, the class of a component being the pair of degrees of its centre line around the two
circles.

See more: morton-samuelson-homflypt-skein-algebra p.9
Convention: H₁ of the torus is ℤ² by the degrees around the first and the second factor of Circle × Circle. -/
def gradedPiece (n : ℤ × ℤ) : Submodule K (TorusAlgebra v s) :=
  Submodule.span K
    {P | ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → (Circle × Circle) × ℝ)
      (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b) (d : Fin m → ℤ × ℤ),
      (∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i).1 ∧
        HasDegree (fun u => (b i (u, 0)).1.2) (d i).2) ∧
      ∑ i, d i = n ∧ P = FramedSkein.mk _ _ _ _ b hb}

end Homfly.TorusAlgebra

end
