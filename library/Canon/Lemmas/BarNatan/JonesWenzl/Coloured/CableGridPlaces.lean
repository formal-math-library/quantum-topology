import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableGridMoves

/-!
# The grid as the cabled crossing

The operation of the turned grid on brackets is the complex of a cabled crossing, its points
renumbered, and renumbering the strands keeps a diagram of straight strands drawable.

## Main results

* `BarNatan.gridBrackets_eq_cast`: the grid is the cabled crossing.
* `BarNatan.isDrawable_padArcs_finCongr`: renumbered straight strands.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ShiftedDotted

attribute [local instance] additive_mapMat

variable (R : Type) [CommRing R]

/-- An operation with the points of the disk renumbered is the transported operation. -/
theorem boundedAboveOperation_castOuter {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
    {k k' : ℕ} (h : k = k') (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (K : ∀ i, CochainComplex (Mat_ (ShiftedDotted R (ks i))) ℤ) (hK : ∀ i, boundedAbove (K i)) :
    boundedAboveOperation ((D.castOuter h).shiftedDotOp (hD.castOuter h))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (hD.castOuter h)) (Or.inl rfl) K hK =
      h ▸ boundedAboveOperation (D.shiftedDotOp hD)
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ hD) (Or.inl rfl) K hK := by
  subst h
  rfl

/-- **The turned grid on brackets is the cabled crossing**, its points renumbered. -/
theorem gridBrackets_eq_cast (m : ℕ) (o : Bool) :
    gridBrackets R m o = four_mul_eq_add m ▸ cabledCrossing R m o :=
  boundedAboveOperation_castOuter R (four_mul_eq_add m) (gridArcs m) (isDrawable_gridArcs m) _ _

/-- Renumbering the strands keeps drawability. -/
theorem isDrawable_padArcs_finCongr {n l N N' : ℕ} (h : N = N') {σ : Fin n ⊕ Fin l ≃ Fin N}
    (hσ : (padArcs σ σ).IsDrawable) :
    (padArcs (σ.trans (finCongr h)) (σ.trans (finCongr h))).IsDrawable := by
  subst h
  exact hσ

end BarNatan

end
