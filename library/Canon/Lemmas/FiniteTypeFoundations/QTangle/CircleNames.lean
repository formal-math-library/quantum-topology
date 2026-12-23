import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheLinking

/-!
# The names of the circles of a presented tangle

The writhe of a circle of a diagram is the self-linking number of the closed component of the
presented tangle that has its name. So a diagram of two circles with different framings does not
present the same tangle when their names are exchanged.

## Main results

* `FramedTangleB.selfLinking_tensor_castAdd`, `FramedTangleB.selfLinking_tensor_natAdd`:
  self-linking numbers of tangles side by side.
* `FiniteTypeFoundations.QTangleDecomposition.Presents.selfLinking_eq_writhe`.
* `FiniteTypeFoundations.QTangleDecomposition.exists_not_presents_exchanged`.
-/

noncomputable section

open GaussLinking

namespace FramedTangleB

variable {a₁ c₁ a₂ c₂ : ℕ}

/-- A closed component keeps its self-linking number when another tangle is put on its right. -/
theorem selfLinking_tensor_castAdd (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂)
    (h : T₁.height = T₂.height) (j : Fin c₁) :
    (tensor T₁ T₂ h).selfLinking (Fin.castAdd c₂ j) = T₁.selfLinking j :=
  selfLinking_eq_of_circle_comp (ψ := fun t => t) contDiff_id (fun _ => rfl)
    (congrFun (TangleB.tensor_circle_castAdd T₁.toTangleB T₂.toTangleB h j))
    (congrFun (tensor_circleFrame_castAdd T₁ T₂ h j))

/-- A closed component keeps its self-linking number when another tangle is put on its left. -/
theorem selfLinking_tensor_natAdd (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂)
    (h : T₁.height = T₂.height) (j : Fin c₂) :
    (tensor T₁ T₂ h).selfLinking (Fin.natAdd c₁ j) = T₂.selfLinking j := by
  refine selfLinking_eq_of_eventually_eq (Filter.Eventually.of_forall fun ε => ?_)
  unfold pushOffLinking
  rw [show (tensor T₁ T₂ h).circle (Fin.natAdd c₁ j) = fun t => T₂.circle j t + (T₁.width, 0, 0)
    from TangleB.tensor_circle_natAdd T₁.toTangleB T₂.toTangleB h j,
    tensor_circleFrame_natAdd T₁ T₂ h j, ← gaussLinking_add_const 1 (T₂.circle j) _
      (T₁.width, 0, 0)]
  simp only [add_right_comm]

/-- Two rings side by side have the self-linking numbers `0` and `1`. -/
theorem exists_selfLinking :
    ∃ L : FramedTangleB 0 2, L.selfLinking 0 = 0 ∧ L.selfLinking 1 = 1 := by
  have h : (twistedRing 0).height = (twistedRing 1).height := rfl
  refine ⟨(twistedRing 0).tensor (twistedRing 1) h, ?_, ?_⟩
  · exact (selfLinking_tensor_castAdd (twistedRing 0) (twistedRing 1) h 0).trans
      ((selfLinking_twistedRing 0).trans Int.cast_zero)
  · exact (selfLinking_tensor_natAdd (twistedRing 0) (twistedRing 1) h 0).trans
      ((selfLinking_twistedRing 1).trans Int.cast_one)

end FramedTangleB

namespace FiniteTypeFoundations.QTangleDecomposition

variable {X : Type} [DecidableEq X] {a c : ℕ} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}
  {S : FramedTangleB a c}

/-- **The writhe of a circle is the self-linking number of the component of its name.** -/
theorem Presents.selfLinking_eq_writhe (hD : D.Presents e S) (d : Fin c) :
    S.selfLinking d = D.writhe (e.symm (Sum.inr d)) (e.symm (Sum.inr d)) := by
  obtain ⟨T, hTb, hdr, hself, -⟩ := hD.exists_draws_linking
  exact (hself d).trans (((TangleB.boardNumber_of_isBlackboard hTb).2 d).symm.trans
    (hdr.boardNumber_eq_writhe d))

omit [DecidableEq X] in
/-- **The names of the circles count**: a diagram of two circles presents a framed link and does
not present it with the names of the circles exchanged. -/
theorem exists_not_presents_exchanged (e : X ≃ Fin 0 ⊕ Fin 2) :
    ∃ (D : QTangleDecomposition X) (L : FramedTangleB 0 2), D.Presents e L ∧
      ¬ D.Presents (e.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1))) L := by
  classical
  obtain ⟨L, h0, h1⟩ := FramedTangleB.exists_selfLinking
  obtain ⟨D, hD, -⟩ := exists_presents e L 1 1 (TangleB.faceWord_of_no_arcs _ true).symm
    (TangleB.faceWord_of_no_arcs _ false).symm
  refine ⟨D, L, hD, fun h => ?_⟩
  have h2 := h.selfLinking_eq_writhe 0
  rw [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.symm_swap, Equiv.swap_apply_left, ← hD.selfLinking_eq_writhe 1, h0, h1] at h2
  exact zero_ne_one h2

end FiniteTypeFoundations.QTangleDecomposition

end
