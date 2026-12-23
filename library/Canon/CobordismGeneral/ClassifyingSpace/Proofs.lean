import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Count
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.FramedComponents
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Generated
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Nonzero
import Canon.CobordismGeneral.ClassifyingSpace.Statements

/-!
# Proof of the two lowest invariants of the classifying space of framed bordisms

The framed cobordism hypothesis, applied to targets that are constant in every direction of
composition, computes the components and the fundamental group of the classifying space.
-/

namespace CobordismGeneral

open CategoryTheory HigherCat HigherBord TensorCat

/-- The components of the classifying space of framed bordisms are the integers, by the framed
point, and its fundamental group at the empty manifold has two elements.

Route: the source reads off the stable sphere from its Theorem 2.4.26, applied to Picard
`∞`-groupoids through their correspondence with infinite loop spaces (Example 2.3.18), and quotes
the stable stems. Theorem 2.4.26 is `cobordism_hypothesis_framed_proved`. Departures: neither the
correspondence nor the stable sphere is used, and the theorem is only applied to targets constant
at `1`-truncated `Γ`-spaces. Commutative monoids as targets give the components
(`exists_components_equiv_int`); groupoids of symmetric cocycles as targets show that every loop
at the empty manifold is trivial or the exchange of two points (`exists_forall_eq_one_or_eq`); the
Picard groupoid of signs as target shows that some loop is not trivial (`exists_ne_one`). -/
theorem classifyingSpace_framedBordism_low_degrees_proved (n : ℕ) (hn : 1 ≤ n) :
    (∃ e : SSet.π₀ (classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))) ≃ ℤ,
      e (SSet.π₀.mk (emptyFramedObject n)) = 0 ∧
        e (SSet.π₀.mk (PBordFrGamma.point n)) = 1 ∧
          ∀ x y z : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)),
            IsTensorObj (PBordFrGamma n n) x y z →
              e (SSet.π₀.mk z) = e (SSet.π₀.mk x) + e (SSet.π₀.mk y)) ∧
    Nat.card (FundamentalGroup
      (SSet.toTop.obj (classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))))
      (classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n))) = 2 :=
  let ⟨_, h⟩ := exists_forall_eq_one_or_eq n hn
  ⟨exists_components_equiv_int n hn, card_eq_two_of_forall_eq_one_or_eq h (exists_ne_one n hn)⟩

end CobordismGeneral
