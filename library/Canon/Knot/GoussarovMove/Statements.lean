import Canon.Knot.GoussarovMove
import Canon.Knot.FiniteType

/-!
# The theorem of Goussarov and Habiro on the moves `M_n`: statements

Two knots have the same Vassiliev invariants of order at most `n` exactly when finitely many
moves `M_n` and inverse moves lead from one to the other, up to isotopy.
-/

open scoped Manifold

namespace Knot

/-- The theorem of Goussarov and Habiro. Two knots `K₁` and `K₂` in space are `n`-equivalent,
that is, every Vassiliev invariant of order at most `n` with values in an abelian group takes the
same value on both, if and only if one can pass from `K₁` to `K₂` through finitely many knots,
each obtained from the one before by a move `M_n` or by the inverse of such a move. The knots of
the theorem are isotopy types, so a step of the chain may also be an isotopy.

Catalogue: qt-thm-goussarov-habiro-theorem-2
First proved or stated (we believe): Goussarov (2000), Variations of knotted graphs. The geometric technique of n-equivalence; Habiro (2000), Claspers and finite type invariants of links. -/
theorem forall_isVassilievOfOrderLE_eq_iff_eqvGen_isGoussarovMove (n : ℕ)
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∀ (A : Type*) [AddCommGroup A]
        (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A),
        Link.IsVassilievOfOrderLE n v → v K₁ = v K₂) ↔
      Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsGoussarovMove n K K') K₁ K₂ := sorry

end Knot
