/-
The matrix of the reduced cone of a block algebra in the states of the grid with the point deleted.
-/
import Canon.Lemmas.Dowlin.BlockDelete
import Canon.Lemmas.Dowlin.BlockMatrix

/-!
# The reduced cone on the deleted grid

On two copies of the states of the grid with the two lines through a point deleted, the matrix of
`BlockAlgebra.smoothing` is the weighted matrix of the merged weights with the centre `-2`,
extended by the pair of `BlockAlgebra.defect` and `BlockAlgebra.total`
(`Grid.coordMatrix_smoothing`).

## Main declarations

* `Grid.smoothingEquiv`, `Grid.coordMatrix_smoothing`.
-/

open Finset Matrix

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A] {a b : Fin n} {z : Fin (n + 1) × Fin (n + 1)}

/-- The states of the small grid as the states through the point, twice and exchanged. -/
def smoothingEquiv (hz : z = (a.succ, b.succ)) :
    Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n) ≃ ThroughState z ⊕ ThroughState z :=
  let θ : Equiv.Perm (Fin n) ≃ ThroughState z :=
    (throughStateEquiv a b).trans (Equiv.subtypeEquivRight fun _ => by rw [hz])
  (Equiv.sumComm _ _).trans (Equiv.sumCongr θ θ)

/-- **The reduced cone is the deleted grid extended by a pair.** -/
theorem coordMatrix_smoothing (hz : z = (a.succ, b.succ)) {S : SignAssignment n}
    {T : SignAssignment (n + 1)} (hS : IsSignRestriction a.succ b.succ S.sign T.sign)
    (hS₁ : IsSignRestrictionThrough a.succ b.succ S.sign T.sign) (hn : 2 ≤ n + 1)
    (w : Fin (n + 1) × Fin (n + 1) → A) :
    (coordMatrix (smoothingCoords z) (smoothingCoords z)
        (blockAlgebra z T w hn).smoothing).submatrix (smoothingEquiv hz) (smoothingEquiv hz) =
      fromBlocks (weightedMatrix S (Function.update (mergeWeight a b w) (a, b) (-2)))
        ((blockAlgebra z T w hn).defect • 1) ((blockAlgebra z T w hn).total • 1)
        (-weightedMatrix S (Function.update (mergeWeight a b w) (a, b) (-2))) := by
  subst hz
  set B := blockAlgebra (a.succ, b.succ) T w hn with hB
  set D := weightedBoundary S (Function.update (mergeWeight a b w) (a, b) (-2 : A))
  let θ := throughStateEquiv a b
  have hE : ∀ x y, (B.dX - (2 : A) • B.centre) (Finsupp.single (θ x) 1) (θ y) =
      weightedMatrix S (Function.update (mergeWeight a b w) (a, b) (-2)) x y := by
    intro x y
    have h := blockAlgebra_deletePoint hS hS₁ hn w (-2 : A) (Finsupp.single x 1)
    have h2 : B.dX + (-2 : A) • B.centre = B.dX - (2 : A) • B.centre := by module
    rw [throughEquiv_single, ← hB, h2] at h
    show (B.dX - (2 : A) • B.centre) (Finsupp.single ⟨_, _⟩ 1) (θ y) = _
    rw [h]
    simp [throughEquiv, θ, weightedMatrix, rectMatrix, weightedBoundary]
  classical
  refine Matrix.ext fun x y => ?_
  have hl : ∀ x : ThroughState (a.succ, b.succ),
      smoothingCoords (a.succ, b.succ) (Pi.single (Sum.inl x) (1 : A)) =
        (Finsupp.single x 1, 0) := fun x => by
    refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
      simp [smoothingCoords, LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply,
        Finsupp.single_apply, eq_comm]
  have hr : ∀ x : ThroughState (a.succ, b.succ),
      smoothingCoords (a.succ, b.succ) (Pi.single (Sum.inr x) (1 : A)) =
        (0, Finsupp.single x 1) := fun x => by
    refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
      simp [smoothingCoords, LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply,
        Finsupp.single_apply, eq_comm]
  have key : ∀ (p : (ThroughState (a.succ, b.succ) →₀ A) × (ThroughState (a.succ, b.succ) →₀ A)),
      (∀ y, (smoothingCoords (a.succ, b.succ)).symm p (Sum.inl y) = p.1 y) ∧
        ∀ y, (smoothingCoords (a.succ, b.succ)).symm p (Sum.inr y) = p.2 y := fun p =>
    ⟨fun y => by simp [smoothingCoords, LinearEquiv.sumArrowLequivProdArrow],
      fun y => by simp [smoothingCoords, LinearEquiv.sumArrowLequivProdArrow]⟩
  rcases x with x | x <;> rcases y with y | y <;>
    simp [smoothingEquiv, coordMatrix, hl, hr, key, BlockAlgebra.smoothing, ← hE, θ,
      Equiv.subtypeEquivRight_apply,
      Finsupp.single_apply, Matrix.one_apply, apply_ite (fun u : A => B.defect * u),
      apply_ite (fun u : A => B.total * u)]

end Grid
