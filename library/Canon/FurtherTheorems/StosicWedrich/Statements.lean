/-
Quivers of rational knots with as many vertices as the determinant: statement.
-/
import Canon.Homfly.SymmetricColoured
import Canon.Knot.TwoBridgeLink
import Canon.KnotsQuivers.Specialization

/-!
# Quivers of rational knots

* `FurtherTheorems.StosicWedrich.exists_quiver_rationalKnot`: the rational knot of `p / s` has a
  quiver with `p` vertices.
-/

noncomputable section

namespace FurtherTheorems.StosicWedrich

open Homfly Homfly.AQField KnotsQuivers
open scoped Manifold

/-- **The rational knot of `p / s` has a quiver with `p` vertices.**  Let `P j` be its reduced
invariants coloured by `S^j` in framing zero, so that `P j ((-1)^j a^j q^(j (j - 1)))^f` are those
in the framing `f`.  In every framing `f` there are a symmetric `p × p` matrix `C` and integer
vectors `α`, `β` such that the sum of the invariants times `x^j / ((1 - q²) ⋯ (1 - q^(2j)))` is the
motivic series of `C` at `x_i = (-1)^(C_ii + β_i) a^(α_i) q^(β_i - 1) x`.  From some framing on the
entries of `C` are not negative, so `C` is the matrix of arrows of a symmetric quiver.  In framing
zero there need not be one: `FurtherTheorems.StosicWedrich.not_forall_exists_quiver`.

Catalogue: qt-thm-w-part-knots-quivers-1

See more: stosic-wedrich-rational-links-dt p.27
See more: stosic-wedrich-rational-links-dt p.2
See more: stosic-wedrich-rational-links-dt p.6

Convention: the invariants are those of framed knots; a negative number of arrows is avoided by a shift of the framing, as on p.27, which is needed: in framing zero the right trefoil has no quiver (`Sanity.specializedSeries_ne_rightTrefoil`); the knot of `p / s` is the two-bridge knot `b(p, s)`, and `s` has either sign, so that it does not matter which of two mirror images the fraction names. -/
theorem exists_quiver_rationalKnot {p : ℕ} {s : ℤ}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : Knot.IsTwoBridgeLink p s K.toSphere) :
    (∃ P, IsReducedSymmetricColouredHomfly K P) ∧
      ∀ P, IsReducedSymmetricColouredHomfly K P →
        ∃ f₀ : ℤ, ∀ f : ℤ, ∃ (C : Matrix (Fin p) (Fin p) ℤ) (α β : Fin p → ℤ),
          C.IsSymm ∧ (f₀ ≤ f → ∀ i j, 0 ≤ C i j) ∧
          specializedSeries C
              (fun i => (((-1) ^ (C i i + β i) * a ^ α i * q ^ β i : AQFieldˣ) : AQField)) =
            PowerSeries.mk fun j =>
              P j * ((((-1) ^ j * a ^ j * q ^ (j * (j - 1)) : AQFieldˣ) ^ f : AQFieldˣ) : AQField) /
                qPochhammerSelf ((q : AQField) ^ 2) j := sorry

end FurtherTheorems.StosicWedrich
