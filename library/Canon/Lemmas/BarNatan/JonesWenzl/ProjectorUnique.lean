import Canon.Khovanov.JonesWenzlProjector.Projector
import Canon.Lemmas.BarNatan.JonesWenzl.CooperKrushkal

/-!
# The projector as the class of all universal projectors

Cooper and Krushkal's axioms fix a complex up to homotopy equivalence, and the projector on `n`
strands is one of these complexes.

## Main results

* `BarNatan.nonempty_homotopyEquiv_categorifiedProjector_iff`: the complexes that are homotopy
  equivalent to the projector.
-/

open CategoryTheory Limits

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {n : ℕ} {c : ComplexShape ℤ}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- **The projector is the universal projector of Cooper and Krushkal.**  A complex is homotopy
equivalent to it exactly when it is homotopy equivalent to a complex `C` without terms in positive
degrees with their axioms: the term in degree `0` is isomorphic to the identity tangle, no other
term has the identity tangle as a direct summand, the shifts have the sign that goes with the
differentials, and every turnback `e_i` makes `C` contractible, from above and from below. -/
theorem nonempty_homotopyEquiv_categorifiedProjector_iff [Nontrivial R] (hc : StepsByOne c)
    (K : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c) :
    Nonempty (HomotopyEquiv K (categorifiedProjector R hc n)) ↔
      ∃ (C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c)
        (hC : ∀ p, 0 < p → IsZero (C.X p)), Nonempty (HomotopyEquiv K C) ∧
        Nonempty (C.X 0 ≅ (Mat_.embedding _).obj (.of R (.ofDiagram (.id n)) 0)) ∧
        (∀ p ≠ 0, ∀ s D,
          IsEmpty (C.X p ≅ (Mat_.embedding _).obj (.of R (.ofDiagram (.id n)) s) ⊞ D)) ∧
        (∀ x : Σ p, (C.X p).ι, (c.Rel 0 (-1) → 0 ≤ ((C.X x.1).X x.2).shift) ∧
          (c.Rel (-1) 0 → ((C.X x.1).X x.2).shift ≤ 0)) ∧
        ∀ (i : ℕ) (h : i + 1 < n),
          IsContractibleComplex (stackComplex hc (turnbackComplex R c i h) C
            (boundedAbove_turnbackComplex c i h) ⟨0, hC⟩) ∧
          IsContractibleComplex (stackComplex hc C (turnbackComplex R c i h) ⟨0, hC⟩
            (boundedAbove_turnbackComplex c i h)) := by
  have hP := isCategorifiedProjector_categorifiedProjector R hc n
  refine ⟨fun ⟨e⟩ => ⟨_, hP.isZero_of_pos, ⟨e⟩,
    (isCategorifiedProjector_iff_cooperKrushkal hP.isZero_of_pos).1 hP⟩, fun ⟨C, hC, ⟨e⟩, h⟩ => ?_⟩
  obtain ⟨f⟩ := ((isCategorifiedProjector_iff_cooperKrushkal hC).2 h).nonempty_homotopyEquiv hP
  exact ⟨e.trans f⟩

end BarNatan
