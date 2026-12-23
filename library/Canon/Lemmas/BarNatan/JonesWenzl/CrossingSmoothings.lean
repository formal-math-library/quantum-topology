/-
The two smoothings of a crossing among vertical strands.
-/
import Canon.Khovanov.JonesWenzlProjector.CrossingArcs
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.JonesWenzl.SubstCriterion
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.TemperleyLieb.Generator

/-!
# The smoothings of a crossing among vertical strands

The hole of `BarNatan.crossingArcs i h` filled with a smoothing of a crossing is the identity
tangle or the generator at `i`, without loops: the identity when the bit of the smoothing is that
of the overcrossing.

* `BarNatan.crossingDiagram`: these two diagrams.
* `BarNatan.crossingArcs_smoothing`: the identification.
-/

namespace BarNatan

open TemperleyLiebB (Diagram boundaryPos)

variable {n : ℕ}

/-- The diagram left by the `b`-smoothing of the crossing of the strands `i` and `i + 1` with
overcrossing bit `o`: vertical strands if `o = b` and the generator at `i` otherwise. -/
def crossingDiagram (i : ℕ) (h : i + 1 < n) (o b : Bool) : Diagram n n :=
  bif o == b then Diagram.id n else Diagram.cupCap i h

/-- **A crossing smoothed among vertical strands** is the identity tangle or the generator,
without loops. -/
theorem crossingArcs_smoothing (i : ℕ) (h : i + 1 < n) (o b : Bool) :
    Smoothing.toDiagram (m := n) (n := n)
        ((crossingArcs i h).smoothing fun _ => crossingSmoothing o b) = crossingDiagram i h o b ∧
      Smoothing.loopCount ((crossingArcs i h).smoothing fun _ => crossingSmoothing o b) = 0 := by
  set O : Fin 1 → Smoothing 4 := fun _ => crossingSmoothing o b
  have : IsEmpty (Σ _ : Fin 1, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  set E := fun j => (O j).toArcDiagram
  set D := crossingArcs i h
  let pos : Fin 4 → Fin (n + n) := ![⟨i, by omega⟩, ⟨i + 1, by omega⟩,
    ⟨n + n - 2 - i, by omega⟩, ⟨n + n - 1 - i, by omega⟩]
  -- a curve is followed for two steps
  have out : ∀ q q', crossingPair i h (Sum.inl q) = Sum.inl q' →
      (D.subst E).pair (Sum.inl q) = Sum.inl q' := fun q q' hq =>
    ArcDiagram.subst_pair_eq_of_iterate D E _ _ 0 (congrArg Sum.inl hq)
  have hole : ∀ q p, crossingPair i h (Sum.inl q) = Sum.inr ⟨0, p⟩ →
      (D.subst E).pair (Sum.inl q) = Sum.inl (pos ((crossingSmoothing o b).pair p)) := by
    intro q p hq
    refine ArcDiagram.subst_pair_eq_of_iterate D E _ _ 2 ?_
    rw [show ArcDiagram.substArc D E (ArcDiagram.substIncl (Sum.inl q)) =
      Sum.inl (Sum.inr ⟨0, p⟩) from congrArg Sum.inl hq]
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, Function.iterate_one,
      ArcDiagram.substStep_hole]
    exact ArcDiagram.substStep_rim D E 0 _
  refine ⟨Subtype.ext (funext fun x => ?_), ?_⟩
  · change (boundaryEquiv n n).symm ((D.smoothing O).pair (boundaryEquiv n n x)) = _
    rw [Equiv.symm_apply_eq, (isDrawable_crossingArcs i h).smoothing_pair]
    refine Sum.inl_injective (β := Σ y : Σ _ : Fin 1, Fin 0, Fin y.2.elim0) ?_
    refine ((D.subst E).inl_outerPair _).trans ?_
    rw [show (crossingDiagram i h o b).1 =
        bif o == b then TemperleyLiebB.idPartner n else TemperleyLiebB.cupCapPartner i h by
      cases o <;> cases b <;> rfl]
    have hcs : ∀ (o b : Bool) (p : Fin 4), (crossingSmoothing o b).pair p =
        bif o == b then (![3, 2, 1, 0] : Fin 4 → Fin 4) p else ![1, 0, 3, 2] p := by
      decide
    have hv := val_boundaryEquiv x
    have hx : ∀ y : Fin n ⊕ Fin n, ((boundaryEquiv n n y : Fin (n + n)) : ℕ) =
        Sum.elim (fun j : Fin n => (j : ℕ)) (fun j : Fin n => n + (n - 1 - j)) y := by
      rintro (j | j) <;> exact val_boundaryEquiv _
    have := h
    rcases x with j | j <;> have hj := j.isLt <;>
      simp only [TemperleyLiebB.boundaryPos_inl, TemperleyLiebB.boundaryPos_inr] at hv
    · by_cases h1 : (j : ℕ) = i
      · rw [hole _ 0 (by simp [crossingPair, hv, h1]), hcs]
        cases o == b <;> simp [pos, TemperleyLiebB.idPartner, TemperleyLiebB.cupCapPartner,
          Fin.ext_iff, hx, h1]
        omega
      by_cases h2 : (j : ℕ) = i + 1
      · rw [hole _ 1 (by simp [crossingPair, hv, h2]), hcs]
        cases o == b <;> simp [pos, TemperleyLiebB.idPartner, TemperleyLiebB.cupCapPartner,
          Fin.ext_iff, hx, h2]
        omega
      rw [out _ (boundaryEquiv n n (Sum.inr j))]
      · cases o == b <;> simp [TemperleyLiebB.idPartner, TemperleyLiebB.cupCapPartner, h1, h2]
      · simp [crossingPair, hv, h1, h2, Fin.ext_iff, Fin.val_rev, hx,
          show (j : ℕ) ≠ n + n - 2 - i by omega, show (j : ℕ) ≠ n + n - 1 - i by omega]
        omega
    · by_cases h1 : (j : ℕ) = i
      · rw [hole _ 3 (by simp [crossingPair, hv, h1]; split_ifs <;> first | omega | rfl), hcs]
        cases o == b <;> simp [pos, TemperleyLiebB.idPartner, TemperleyLiebB.cupCapPartner,
          Fin.ext_iff, hx, h1]
        omega
      by_cases h2 : (j : ℕ) = i + 1
      · rw [hole _ 2 (by simp [crossingPair, hv, h2]; split_ifs <;> first | omega | rfl), hcs]
        cases o == b <;> simp [pos, TemperleyLiebB.idPartner, TemperleyLiebB.cupCapPartner,
          Fin.ext_iff, hx, h2]
        omega
      rw [out _ (boundaryEquiv n n (Sum.inl j))]
      · cases o == b <;> simp [TemperleyLiebB.idPartner, TemperleyLiebB.cupCapPartner, h1, h2]
      · simp [crossingPair, hv, Fin.ext_iff, Fin.val_rev, hx,
          show n + (n - 1 - (j : ℕ)) ≠ i by omega, show n + (n - 1 - (j : ℕ)) ≠ i + 1 by omega,
          show n + (n - 1 - (j : ℕ)) ≠ n + n - 2 - i by omega,
          show n + (n - 1 - (j : ℕ)) ≠ n + n - 1 - i by omega]
        omega
  · have : IsEmpty (D.SubstLoop E) :=
      isEmpty_closedCurve_of_forall_iterate (ArcDiagram.substArc_involutive D E)
        ArcDiagram.substSeam_involutive fun z => by
          rcases z with (q | ⟨j, p⟩) | ⟨j, (p | y)⟩
          · exact ⟨0, rfl⟩
          · refine ⟨2, ?_⟩
            rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply,
              Function.iterate_one, ArcDiagram.substStep_hole]
            exact (congrArg ArcDiagram.substSeam (ArcDiagram.substStep_rim D E j _)).trans
              (ArcDiagram.substStep_rim D E j _).symm
          · refine ⟨1, ?_⟩
            rw [Function.iterate_one]
            exact (congrArg ArcDiagram.substSeam (ArcDiagram.substStep_rim D E j p)).trans
              (ArcDiagram.substStep_rim D E j p).symm
          · exact y.1.elim0
    have : IsEmpty (O 0).Loop := inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (Σ j, (O j).Loop) := isEmpty_sigma.2 fun _ => inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (Fin D.loops) := inferInstanceAs (IsEmpty (Fin 0))
    exact Fintype.card_eq_zero_iff.2
      (inferInstanceAs (IsEmpty (Fin D.loops ⊕ (Σ j, (O j).Loop) ⊕ D.SubstLoop E)))

end BarNatan
