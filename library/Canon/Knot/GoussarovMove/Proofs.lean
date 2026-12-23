import Canon.Bridge.Proofs.Knot.BrunnianBox
import Canon.Bridge.Proofs.Knot.VassilievOrder
import Canon.Knot.GoussarovMove.Statements
import Canon.Other.Proofs.FiniteType.Goussarov.BrunnianMove.Proofs

/-!
# The theorem of Goussarov and Habiro on the moves `M_n`: proof

Two knots have the same Vassiliev invariants of order at most `n` exactly when finitely many
moves `M_n` and inverse moves lead from one to the other, up to isotopy.
-/

open scoped Manifold
open Braid

/- The statement is elaborated with the charts of a normed space on itself; the lemma files
imported here bring in another instance for the same charts, which would otherwise be chosen. -/
attribute [local instance 2000] chartedSpaceSelf

universe u

namespace Knot

namespace IsGoussarovMove

/-- Knot types of period one joined by moves `M_n` come from knots of period `2π` joined by
isotopies and moves `M_n`. -/
theorem eqvGen_of_eqvGen_brunnianMove {n : ℕ} {k k' : Canon.KnotType}
    (h : Relation.EqvGen (Canon.BrunnianMove n) k k') :
    ∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toPeriodOneKnot.type = k → L'.toPeriodOneKnot.type = k' →
        Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsGoussarovMove n K K') L L' := by
  induction h with
  | rel a b hab =>
    rintro L L' rfl rfl
    exact .rel _ _ (.inr (of_brunnianMove hab))
  | refl a =>
    intro L L' e e'
    exact .rel _ _ (.inl (Link.type_toPeriodOneKnot_eq_iff.1 (e.trans e'.symm)))
  | symm a b _ ih =>
    intro L L' e e'
    exact .symm _ _ (ih L' L e' e)
  | trans a b c _ _ ih ih' =>
    intro L L' e e'
    induction b using Quotient.inductionOn with
    | h K =>
      obtain ⟨L₂, e₂, -⟩ := Link.exists_type_toPeriodOneKnot K
      exact .trans _ _ _ (ih L L₂ e e₂) (ih' L₂ L' e₂ e')

end IsGoussarovMove

/-- The theorem of Goussarov and Habiro. Two knots `K₁` and `K₂` in space are `n`-equivalent,
that is, every Vassiliev invariant of order at most `n` with values in an abelian group takes the
same value on both, if and only if one can pass from `K₁` to `K₂` through finitely many knots,
each obtained from the one before by a move `M_n` or by the inverse of such a move. The knots of
the theorem are isotopy types, so a step of the chain may also be an isotopy.

Route: the source derives the theorem from Theorem 12.5.2 (printed as 12.6.2 on p. 420), that
`n`-equivalent knots are `γ_{n+1}`-equivalent, which is `Canon.GammaEquiv.of_isNEquivalent`, and
leaves it as an exercise that the moves `M_n` generate the second equivalence. The exercise is done
in `Canon.isNEquivalent_iff_brunnianMove_proved`, by folding deep commutators of pure braids into
boxes of the braid of `B_n`; invariants and moves are carried between period one and period `2π` by
`Knot.Link.forall_isVassilievOfOrderLE_eq_iff_isNEquivalent` and
`Knot.IsGoussarovMove.of_brunnianMove`. Departure: that a move keeps the invariants, the source also
shows directly, writing `B_n - T_n` as a sum of singular tangles (section 14.2.3); here it is the
lemma on braids congruent modulo `γ_{n+1}`, `Braid.BoxFamily.eq_of_mem_lowerCentralSeries`, with
`Knot.IsGoussarovMove.mk_brunnianWord_mem_gamma`. -/
theorem forall_isVassilievOfOrderLE_eq_iff_eqvGen_isGoussarovMove_proved (n : ℕ)
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∀ (A : Type u) [AddCommGroup A]
        (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A),
        Link.IsVassilievOfOrderLE n v → v K₁ = v K₂) ↔
      Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsGoussarovMove n K K') K₁ K₂ := by
  constructor
  · intro h
    exact IsGoussarovMove.eqvGen_of_eqvGen_brunnianMove
      ((Canon.isNEquivalent_iff_brunnianMove_proved n _ _).1
        (Link.forall_isVassilievOfOrderLE_eq_iff_isNEquivalent.{u}.1 h)) K₁ K₂ rfl rfl
  · intro h A _ v hv
    induction h with
    | rel K K' h =>
      rcases h with h | ⟨k₁, k₂, e₁, e₂, hpos⟩
      · exact hv.1 _ _ h
      · rw [← hv.1 _ _ e₁, ← hv.1 _ _ e₂]
        have h1 : BraidGroup.mk (n + 2)
            (FreeGroup.mk ([] : List (Fin (n + 2 - 1) × Bool))) = 1 := map_one _
        refine Braid.BoxFamily.eq_of_mem_lowerCentralSeries hv hpos.1 hpos.2.1 hpos.2.2 ?_ ?_
        · rw [h1]
          exact one_mem _
        · rw [h1, inv_one, mul_one]
          exact IsGoussarovMove.mk_brunnianWord_mem_gamma n
    | refl K => rfl
    | symm K K' _ ih => exact ih.symm
    | trans K K' K'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Knot
