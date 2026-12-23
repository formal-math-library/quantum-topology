/-
The LMO invariant of a rational homology sphere rescaled by the order of its first homology.
-/
import Canon.LMO.ZInvariant
import Canon.Manifold3.RationalHomologySphere

/-!
# The normalised LMO invariant of a rational homology sphere

The series `Ω(M)` of Le, Murakami and Ohtsuki of a rational homology sphere `M`, divided in
degree `d` by `|H₁(M; ℤ)| ^ d`, is the invariant `Ẑ^LMO(M)`.

## Main definitions

* `LMO.IsNormalizedValue M z`: the series `z` is a value of `Ẑ^LMO(M)`.
-/

open scoped Manifold

noncomputable section

namespace LMO

open Jacobi

/-- The series `z` of trivalent graphs is a value of the normalised invariant `Ẑ^LMO(M)` of the
oriented rational homology sphere `M`: some value `w` of the series `Ω(M)` (`LMO.IsValue`) has,
for every `d`, the part of degree `d` equal to `|H₁(M; ℤ)| ^ d` times that of `z`.  So
`z = 1 + ∑ |H₁(M; ℤ)| ^ (-d) Ω_d(M)^(d)`.

See more: ohtsuki-problems-invariants p.117
See more: le-murakami-ohtsuki p.30
Convention: the source's `Ẑ^LMO` is Lê's rescaling of `Ω` of a rational homology sphere, in degree `d` by `|H₁(M;ℤ)|^(-d)`, with the value `1` on the 3-sphere; no value off rational homology spheres; complex coefficients and a relation, as `LMO.IsValue`. -/
def IsNormalizedValue (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ) : Prop :=
  Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧
    ∃ w : Space.Completed ℂ, IsValue M w ∧ ∀ d : ℕ,
      PowerSeries.coeff d (w : PowerSeries (Space ℂ Empty)) =
        (Manifold3.firstHomologyOrder M.carrier : ℂ) ^ d •
          PowerSeries.coeff d (z : PowerSeries (Space ℂ Empty))

end LMO

end
