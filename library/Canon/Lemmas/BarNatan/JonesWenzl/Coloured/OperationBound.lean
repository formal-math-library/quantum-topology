/-
Degrees, shifts and circle numbers of the summands of a planar composition.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.SummandBound

/-!
# The summands of a planar composition

The bounds `BarNatan.Within σ A B` on the summands in the holes of an arc diagram add up, less a
constant of the diagram: it can close only boundedly many new circles.

## Main results

* `BarNatan.ArcDiagram.exists_loopCount_smoothing_le`: the circles of a composition.
* `BarNatan.ArcDiagram.exists_within_shiftedDotOp`: the bounds of a composition.
* `BarNatan.ArcDiagram.exists_within_operation`: the bounds of a composition of complexes.
-/

open CategoryTheory

namespace BarNatan

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ} {k : ℕ}

/-- Besides the circles in the holes a composition has boundedly many circles. -/
theorem ArcDiagram.exists_loopCount_smoothing_le (D : ArcDiagram ι ks k) :
    ∃ c : ℕ, ∀ O : ∀ i, Smoothing (ks i),
      (D.smoothing O).loopCount ≤ (∑ i, (O i).loopCount) + c := by
  classical
  refine ⟨D.loops + Nat.card (ArcDiagram.SubstEnd ι ks k (fun _ => Fin 0) fun _ i => i.elim0),
    fun O => ?_⟩
  change Fintype.card (D.smoothing O).Loop ≤ _
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Fin D.loops ⊕ (Σ i, (O i).Loop) ⊕ D.SubstLoop fun i => (O i).toArcDiagram) ≤ _
  have hs : Nat.card (D.SubstLoop fun i => (O i).toArcDiagram) ≤
      Nat.card (ArcDiagram.SubstEnd ι ks k (fun _ => Fin 0) fun _ i => i.elim0) :=
    (Nat.card_le_card_of_injective (fun c => c.1) Subtype.val_injective).trans
      (Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective)
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_sigma]
  simp only [Smoothing.loopCount, ← Nat.card_eq_fintype_card]
  omega

variable {R : Type} [CommRing R]

/-- **The bounds of a planar composition** are the sums of those in the holes, less a constant. -/
theorem ArcDiagram.exists_within_shiftedDotOp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (σ : ℤ) :
    ∃ c : ℕ, ∀ (A B r : ι → ℤ) (X : ∀ i, ShiftedDotted R (ks i)),
      (∀ i, Within σ (A i) (B i) (r i) (X i)) →
        Within σ (∑ i, A i) ((∑ i, B i) - c) (∑ i, r i) ((D.shiftedDotOp hD).obj X) := by
  obtain ⟨c, hc⟩ := D.exists_loopCount_smoothing_le
  refine ⟨c, fun A B r X h => ⟨?_, ?_⟩⟩
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).1
  · have hs : ((D.shiftedDotOp hD).obj X).shift = ∑ i, (X i).shift := rfl
    have hl : (((D.shiftedDotOp hD).obj X).smoothing.loopCount : ℤ) ≤
        (∑ i, ((X i).smoothing.loopCount : ℤ)) + c := by
      exact_mod_cast hc fun i => (X i).smoothing
    have hB := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (h i).2
    rw [Finset.sum_sub_distrib] at hB
    rw [hs, Finset.mul_sum]
    omega

variable {sh : ComplexShape ℤ}

/-- **The bounds of a composition of complexes.** -/
theorem ArcDiagram.exists_within_operation (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (σ : ℤ)
    (hc : StepsByOne sh) :
    ∃ c : ℕ, ∀ (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh)
      (hΩ : ∀ i, boundedAbove (Ω i)) (A B : ι → ℤ),
      (∀ i (x : ComplexSummand (Ω i)), Within σ (A i) (B i) x.1 (((Ω i).X x.1).X x.2)) →
        ∀ r z, Within σ (∑ i, A i) ((∑ i, B i) - c) r
          (((boundedAboveOperation (D.shiftedDotOp hD)
            (ArcDiagram.isSlotAdditive_shiftedDotOp R D hD) hc Ω hΩ).X r).X z) := by
  obtain ⟨c, h⟩ := D.exists_within_shiftedDotOp (R := R) hD σ
  refine ⟨c, fun Ω hΩ A B hb r z => ?_⟩
  obtain ⟨x, hx⟩ := z
  exact hx ▸ h A B _ (fun i => ((Ω i).X (x i).1).X (x i).2) fun i => hb i (x i)

end BarNatan
