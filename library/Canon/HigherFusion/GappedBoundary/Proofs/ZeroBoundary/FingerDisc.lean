/-
The disc with free boundary as a composite through an arc.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.ArcComposite
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.FingerArc
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerDisc

/-!
# The disc with free boundary as a composite through an arc

The disc is the long edge of two steps in the direction `1`: its source is empty and over the
chord it is joined to the arc, whose first half is the half-interval.

## Main results

* `HigherFusion.FingerDisc.isArcComposite_disc`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram

noncomputable section

namespace HigherFusion.FingerDisc

variable {κ m : ℝ} {J₂ : IntSimplex 0 0}

/-- **The disc is a composite through an arc.** -/
theorem isArcComposite_disc (hκ : 0 < κ)
    (hε : ∀ y ∈ Set.Icc (J₂.a 0 (ExtSimplex.vertex 0)) (J₂.b 0 (ExtSimplex.vertex 0)),
      |y - m| ≤ κ / 16) :
    IsArcComposite (BdryChart.cell (isCell_disc hκ hε) fun _ : Fin 1 => 0) := by
  let c : ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋2⦌).Obj :=
    BdryChart.cell (isCell_cut hκ hε) fun _ : Fin 1 => 0
  let g : Fin 3 → (arrowIndex 2 ⟶ cutLevel) := fun j =>
    (consFunctor 2).map ((𝟙 _, stepVertex j) :
      ((⦋1⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1)))
  obtain ⟨d, hd, hd'⟩ := FingerArc.exists_composite_arc (κ := 4) (m := 1) (J₁ := chordInt)
    (J₂ := J₂) four_pos abs_sub_le_chord
  refine ⟨c, d, congrArg SSet.π₀.mk ?_,
    ⟨(((freeBoundaryBord 2).map (SegalGamma.ofFun (m' := 0) ![0])).app
        (op (arrowIndex 2))).app (op ⦋0⦌) ((((freeBoundaryBord 2).obj (1 : ℕ)).map (g 0).op).app
          (op ⦋0⦌) c), congrArg SSet.π₀.mk ?_⟩, ?_, hd'⟩
  · refine Eq.trans (Eq.trans ?_ (BdryChart.cell_reindex (isCell_cut hκ hε)
      (fun _ : Fin 1 => (0 : ℝ)) fun i => (longCut i).toOrderHom))
      (BdryChart.cell_eq_cell _ _ _ _ ?_ fun _ _ _ => ⟨rfl, fun _ => rfl⟩)
    · rfl
    · rw [reindex_longCut]
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun j => ?_)))
    refine Eq.trans (b := ∅) (Set.eq_empty_of_forall_notMem ?_)
      (Set.eq_empty_of_forall_notMem ?_).symm
    · rintro z ⟨⟨⟨hb, p, hp, -⟩, hz⟩, hbox⟩
      have ht : z.1.1.2.1 = p := congrArg Prod.snd hp
      have h1' : z.1.1.2.1 1 <
          (BdryChart.moving (cutInts J₂) (cutInts J₂) (fun _ : Fin 1 => (0 : ℝ))
          1).b (0 : Fin 3) z.1.1.2.2 := (hbox 1).2
      have h1 : z.1.1.2.1 1 < 1 / 4 := h1'.trans_eq ((BdryChart.moving_b (cutInts J₂) (cutInts J₂)
        _ 1 (0 : Fin 3) _).trans (BdryChart.intB_self (cutInts J₂) _ 1 (0 : Fin 3)))
      have h2 := hb 2
      rw [BdryChart.intA_self, BdryChart.intB_self] at h2
      have h0 : 0 ≤ z.1.1.1 0 := hz
      rw [(congrArg Prod.fst hp :)] at h0
      have h0' : 0 ≤ height κ m (0, p) := by
        simpa [extendZero, extendZeroProd, BdryChart.at_, chart, BdryChart.graphOf] using h0
      rw [ht] at h1 h2
      exact (height_neg_of_outer hκ (abs_le.1 (hε _ ⟨h2.1.le, h2.2.le⟩)).2
        (by nlinarith [sq_nonneg (p 0 - 1)])).not_ge h0'
    · intro z hz
      obtain ⟨β, -⟩ := Set.mem_iUnion.1 hz
      exact Fin.elim0 β
  · refine Eq.trans (congrArg _ ?_) ((π₀_mk_chord hκ hε).trans (congrArg SSet.π₀.mk hd).symm)
    refine Eq.trans (Eq.trans ?_ (BdryChart.cell_reindex (isCell_cut hκ hε)
      (fun _ : Fin 1 => (0 : ℝ)) fun i => (g 1 i).toOrderHom))
      (BdryChart.cell_eq_cell _ _ _ _ ?_ fun s p _ => ?_)
    · rfl
    · rw [BdryChart.moving_zero, BdryChart.moving_zero]
      funext i
      fin_cases i <;> refine Circle.int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩
    · rw [ExtSimplex.stepTime_zero, Circle.frame_at]
      exact ⟨rfl, fun _ => rfl⟩

end HigherFusion.FingerDisc

end
