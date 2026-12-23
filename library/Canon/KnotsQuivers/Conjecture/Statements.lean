/-
The conjectural correspondence of knots and quivers: statement.
-/
import Canon.Homfly.SymmetricColoured
import Canon.KnotsQuivers.ColouredHomology
import Canon.KnotsQuivers.RefinedSeries
import Canon.KnotsQuivers.Specialization

/-!
# The knots–quivers conjecture

* `KnotsQuivers.exists_quiver_knot`: every knot has a quiver that encodes its reduced invariants
  coloured by symmetric powers.
-/

noncomputable section

namespace KnotsQuivers

open Homfly Homfly.AQField
open scoped Manifold

/-- **The knots–quivers conjecture.** Every knot K in ℝ³, which is the same as one in the sphere
S³, has a symmetric integer matrix C of some size m ≥ 1 and integers α i, l i, τ i with the
following property. Its reduced invariants P r (a, q) coloured by S^r in framing zero exist,
and ∑ P r x ^ r / (q²; q²)_r is the motivic series of C at
x_i = (-1) ^ (τ i) q ^ (l i) a ^ (α i) x.

Catalogue: qt-thm-w-knotsquivers-correspondence-conjecture-krss

First proved or stated (we believe): Kucharski, Reineke, Stošić, Sułkowski (2017), BPS states, knots and quivers; and Knots-quivers correspondence.
See more: krss-knots-quivers-correspondence p.12
Convention: Conjecture 1 alone; the motivic series has the sign (-1) ^ (d · C · d) built in, so the signs of the source differ from those of τ by the parity of the diagonal of C. -/
theorem exists_quiver_knot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ P, IsReducedSymmetricColouredHomfly K P) ∧
      ∃ (m : ℕ) (C : Matrix (Fin m) (Fin m) ℤ) (α l τ : Fin m → ℤ), 1 ≤ m ∧ C.IsSymm ∧
        ∀ P, IsReducedSymmetricColouredHomfly K P →
          specializedSeries C
              (fun i => (((-1) ^ τ i * a ^ α i * q ^ l i : AQFieldˣ) : AQField)) =
            PowerSeries.mk fun r => P r / qPochhammerSelf ((q : AQField) ^ 2) r := sorry

end KnotsQuivers
