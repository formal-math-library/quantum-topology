import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Tensor

/-!
# Families over connected parameters

The members of a family at parameters in one path component lie in one component.

## Main results

* `CobordismLow.Local.π₀_mk_member_eq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Canon (mapSpace)

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X : Diagram N} {L : SSet.{0}}

/-- The members of a family at parameters in one component lie in one component. -/
theorem π₀_mk_member_eq (y : (mapSpace (X ⋙ tensorRight L) (model C)) _⦋0⦌) {s t : L _⦋0⦌}
    (h : SSet.π₀.mk s = SSet.π₀.mk t) :
    SSet.π₀.mk ((member X (model C) L).app (op ⦋0⦌) (s, y)) =
      SSet.π₀.mk ((member X (model C) L).app (op ⦋0⦌) (t, y)) := by
  have key : ∀ p q : (L ⊗ mapSpace (X ⋙ tensorRight L) (model C)) _⦋0⦌,
      SSet.π₀.mk p = SSet.π₀.mk q →
        SSet.π₀.mk ((member X (model C) L).app (op ⦋0⦌) p) =
          SSet.π₀.mk ((member X (model C) L).app (op ⦋0⦌) q) := fun p q hpq ↦
    (SSet.mapπ₀_mk (member X (model C) L) p).symm.trans
      ((congrArg (SSet.mapπ₀ (member X (model C) L)) hpq).trans
        (SSet.mapπ₀_mk (member X (model C) L) q))
  refine key _ _ ?_
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    refine SSet.π₀.sound
      ⟨(e.edge, (SSet.Edge.id y).edge), ?_, ?_⟩
    · exact Prod.ext e.src_eq (SSet.Edge.id y).src_eq
    · exact Prod.ext e.tgt_eq (SSet.Edge.id y).tgt_eq
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CobordismLow.Local
