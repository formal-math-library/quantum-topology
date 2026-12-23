import Canon.Models.FurtherTheory.LoopGrading

/-!
# The number of legs of a connected uni-trivalent graph

A connected uni-trivalent graph has two legs more than trivalent vertices, less two for each loop;
the number of loops is the first Betti number, the dimension of the space of cycles.

## Main result

* `Checks.SymplecticStruts.card_legs_add_two_mul_firstBetti`
-/

namespace Checks.SymplecticStruts

/-- A connected diagram with `n` trivalent vertices and first Betti number `b` has `n + 2 - 2 b`
legs. -/
theorem card_legs_add_two_mul_firstBetti {n m : ℕ} {D : Jacobi.Diagram (Fin n) (Fin m)}
    (hD : D.Connected) : m + 2 * FurtherTheory.LoopGrading.firstBetti D = n + 2 := by
  have h := FurtherTheory.LoopGrading.two_mul_firstBetti_add D
  have : Nonempty (Quotient (FurtherTheory.LoopGrading.componentSetoid D)) :=
    hD.1.map (Quotient.mk _)
  have : Subsingleton (Quotient (FurtherTheory.LoopGrading.componentSetoid D)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun a b => Quotient.sound (hD.2 a b)⟩
  rw [Nat.card_unique, Fintype.card_fin, Fintype.card_fin] at h
  omega

end Checks.SymplecticStruts
