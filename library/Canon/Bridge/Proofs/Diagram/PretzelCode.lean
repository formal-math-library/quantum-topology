import Canon.Bridge.Proofs.Diagram.TangleSumCode
import Canon.Diagram.Montesinos
import Canon.Other.Proofs.Knot.Families.Montesinos

/-!
# Pretzel diagrams with three bands in the two parts of the library

The two pretzel codes differ by the bracketing of the sum of the bands.

## Main results

* `Diagram.isIso_pretzel_three_toUnoriented`: for three bands, none empty, the codes agree.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum

/-- An isomorphism keeps two ends from becoming the ends of one arc. -/
theorem IsIso.edge_end_ne {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} (h : D.IsIso D')
    {i j : Fin b} (h' : D'.edge (inr i) ≠ inr j) : D.edge (inr i) ≠ inr j := fun e => by
  obtain ⟨-, c, r, hedge⟩ := isIso_iff.1 h
  have := hedge (inr i)
  rw [e] at this
  exact h' this.symm

/-- The top right end of a sum with a crossing on the right is joined to that crossing. -/
theorem edge_sum_singleCrossing_two_ne (T : UnorientedVirtualTangleDiagram 4) (p : Bool)
    (j : Fin 4) : (T.sum (singleCrossing p)).edge (inr 2) ≠ inr j := fun h => by
  obtain ⟨L, M, -, hM, -, -, hid⟩ := exists_isLabelling_sum T (singleCrossing p)
  have hM2 : M (inr 2) = inr 2 := hid (inr 2)
  have h' := (hM (inr 2)).trans ((congrArg (T.sum (singleCrossing p)).edge hM2).trans h)
  exact Sum.inl_ne_inr (((sumLabel_natAdd L M (0 : Fin 1) _).symm.trans (hid _)).symm.trans h')

/-- A sum has no arc between its left ends when neither summand has one. -/
theorem edge_sum_zero_ne {T S : UnorientedVirtualTangleDiagram 4} (hT : T.edge (inr 0) ≠ inr 3)
    (hS : S.edge (inr 0) ≠ inr 3) : (T.sum S).edge (inr 0) ≠ inr 3 := fun h => by
  obtain ⟨L, M, hL, hM, h₁, h₂, hid⟩ := exists_isLabelling_sum T S
  have h3 : L (T.edge (inr 0)) = inr 3 := by rw [hL, show L (inr 0) = inr 0 from hid (inr 0), h]
  have key : ∀ i : Fin 4, i = 0 ∨ i = 3 → M (S.edge (inr i)) ≠ inr 3 := fun i hi e => by
    rcases hz : S.edge (inr i) with y | j
    · rw [hz] at e
      exact Sum.inl_ne_inr (((sumLabel_natAdd L M y.1 y.2).symm.trans (hid _)).symm.trans e)
    · rw [hz] at e
      fin_cases j
      · rcases hi with rfl | rfl
        · exact S.edge_ne _ hz
        · exact hS ((congrArg S.edge hz).symm.trans (S.edge_edge _))
      · exact absurd (Sum.inr_injective ((hid (inr 1)).symm.trans e)) (by decide)
      · exact absurd (Sum.inr_injective ((hid (inr 2)).symm.trans e)) (by decide)
      · rcases hi with rfl | rfl
        · exact hS hz
        · exact S.edge_ne _ hz
  rcases hz : T.edge (inr 0) with y | i
  · rw [hz] at h3
    exact Sum.inl_ne_inr (((sumLabel_castAdd L M y.1 y.2).symm.trans (hid _)).symm.trans h3)
  · rw [hz] at h3
    fin_cases i
    · exact T.edge_ne _ hz
    · exact key 0 (Or.inl rfl) (by rw [hM, ← h₁.2]; exact h3)
    · exact key 3 (Or.inr rfl) (by rw [hM, ← h₂.2]; exact h3)
    · exact hT hz

/-- The horizontal arcs are a left unit for sums. -/
theorem isIso_zeroTangle_sum {T : UnorientedVirtualTangleDiagram 4}
    (hT : T.edge (inr 0) ≠ inr 3) : (zeroTangle.sum T).IsIso T := by
  let L : zeroTangle.Place → T.Place :=
    Sum.elim (fun y => y.1.elim0) ![inr 0, T.edge (inr 0), T.edge (inr 3), inr 3]
  refine isIso_sum_of_isLabelling (ψ := id) Function.injective_id (fun _ => rfl) (L := L)
    (M := id) ?_ (fun _ => rfl) ⟨(T.edge_edge _).symm, rfl⟩ ⟨(T.edge_edge _).symm, rfl⟩ ?_
    (finCongr (Nat.zero_add _)) (fun _ => false) ?_
  · rintro (y | i)
    · exact y.1.elim0
    · fin_cases i
      exacts [rfl, (T.edge_edge _).symm, (T.edge_edge _).symm, rfl]
  · rw [numFreeCircles_sum hT]
    exact Nat.zero_add _
  rintro (⟨c, s⟩ | i)
  · refine Fin.addCases (fun a => a.elim0) (fun a => ?_) c
    exact (sumLabel_natAdd _ _ a s).trans
      (congrArg inl (Prod.ext (Fin.ext (Nat.zero_add _).symm) (add_zero s).symm))
  · fin_cases i <;> rfl

/-- A vertical band that is not empty has no arc between its left ends. -/
theorem edge_rationalTangle_vertical_ne {x : ℤ} (hx : x ≠ 0) :
    (rationalTangle [0, x]).edge (inr 0) ≠ inr 3 := by
  obtain ⟨n, hn⟩ : ∃ n, x.natAbs = n + 1 := ⟨x.natAbs - 1, by omega⟩
  have hband : integerTangle (-x) = band (decide (0 < -x)) (n + 1) := by
    rw [integerTangle_eq_band, Int.natAbs_neg, hn]
  set p := decide (0 < -x)
  set I := inftyTangle.quarterTurnBack
  set X := I.sum (integerTangle (-x))
  have hX : X.edge (inr 2) ≠ inr 3 := by
    show (I.sum (integerTangle (-x))).edge (inr 2) ≠ inr 3
    rw [hband, band_succ]
    exact IsIso.edge_end_ne (isIso_sum_sum (edge_band_zero_ne p n) (edge_singleCrossing_zero_ne p)
      (band_succ p n ▸ edge_band_zero_ne p (n + 1))) (edge_sum_singleCrossing_two_ne _ p 3)
  show (X.quarterTurn.sum zeroTangle).edge (inr 0) ≠ inr 3
  refine edge_sum_zero_ne (fun h => hX ?_) (by decide)
  have h' : Sum.map id (Equiv.addRight (1 : Fin 4)) (X.edge (inr 3)) = inr 3 := h
  rcases hz : X.edge (inr 3) with y | i
  · rw [hz] at h'
    exact absurd h' Sum.inl_ne_inr
  · rw [hz] at h'
    have hi : i = 2 := by
      have := Sum.inr_injective h'
      revert this
      fin_cases i <;> decide
    rw [← hi, ← hz, X.edge_edge]

end Canon.UnorientedVirtualTangleDiagram

namespace Diagram

open Canon.UnorientedVirtualTangleDiagram

/-- **The pretzel diagrams with three bands, none empty, are the same in the two parts of the library.** -/
theorem isIso_pretzel_three_toUnoriented {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (pretzel [a, b, c]).toUnoriented.IsIso (Canon.pretzelDiagram [a, b, c]) := by
  set A := Canon.UnorientedVirtualTangleDiagram.rationalTangle [0, a]
  set B := Canon.UnorientedVirtualTangleDiagram.rationalTangle [0, b]
  set C := Canon.UnorientedVirtualTangleDiagram.rationalTangle [0, c]
  have hA := edge_rationalTangle_vertical_ne ha
  have hB := edge_rationalTangle_vertical_ne hb
  have hC := edge_rationalTangle_vertical_ne hc
  have hBC := edge_sum_zero_ne hB hC
  have hz : Canon.UnorientedVirtualTangleDiagram.zeroTangle.IsIso zeroTangle.toUnoriented :=
    isIso_rationalTangleAux_toUnoriented false []
  have h₁ : C.IsIso (tangleSum (rationalTangle [0, c]) zeroTangle).toUnoriented :=
    (isIso_sum_zeroTangle C).symm.trans
      (isIso_sum_tangleSum (isIso_rationalTangle_toUnoriented _) hz (by decide))
  have h₂ := isIso_sum_tangleSum (isIso_rationalTangle_toUnoriented [0, b]) h₁ hC
  have h₃ := isIso_sum_tangleSum (isIso_rationalTangle_toUnoriented [0, a]) h₂ hBC
  have hrow : (((Canon.UnorientedVirtualTangleDiagram.zeroTangle.sum A).sum B).sum C).IsIso
      (A.sum (B.sum C)) :=
    (((isIso_zeroTangle_sum hA).sum_left hB).sum_left hC).trans (isIso_sum_sum hB hC hBC).symm
  exact (isIso_numeratorClosure_toUnoriented (hrow.trans h₃)).symm

end Diagram
