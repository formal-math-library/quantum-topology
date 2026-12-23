import Canon.Jacobi.ChordSpace
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeSplit
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CircleClass

/-!
# `ι_n` with one component kept and none replaced

Without replaced sites the map only renames the site. On the chord diagrams of one circle it is
the map from chord diagrams to closed Jacobi diagrams.

## Main results

* `SkeinStructure.NullType.relativeIota_of_oneSite`: the map on a diagram.
* `SkeinStructure.NullType.relativeIota_circleClass`: the map on chord diagrams.
-/

noncomputable section

open Jacobi ChordDiagram Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace SkeinStructure.NullType

variable {R : Type} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- The pairing of two empty graphs. -/
theorem pairCls_emptyLegged (δ : R) :
    emptyCoefficient R (pairCls δ (LeggedGraph.cls R emptyLegged)
      (LeggedGraph.cls R emptyLegged)) = 1 := by
  have h : numJoinCircles (pairGraph emptyLegged emptyLegged) (Equiv.sumComm Empty Empty) = 0 :=
    Nat.card_eq_zero.2 (Or.inl ⟨fun c => c.1.inductionOn
      (Sum.elim (fun q => q.1.elim Empty.elim Empty.elim) (Sum.elim
        (Sum.elim Empty.elim Empty.elim) Empty.elim))⟩)
  rw [pairCls_cls, joinValue, h, pow_zero, one_smul, emptyCoefficient_cls, if_pos]
  simp

variable {κ : Fin 1 → SiteKind} (δ : R) (n : ℕ)
  (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)

/-- Without replaced sites a diagram stays itself. -/
theorem relativeIota_of_oneSite (D : TangleDiagram (Fin 1)) (q : Placing Unit D.L)
    (hq : q.legs () = D.legs 0) :
    relativeIota R κ 0 δ n hκ (TangleSpace.of R κ D) =
      TangleSpace.of R (fun _ : Unit => κ 0) (q.diagram D.graph D.linked_leg) := by
  have hF : mapLegsCls R (Equiv.equivEmpty (Σ i : Fin 0, Fin (i.elim0 : ℕ)))
      (Canon.FiniteType.LMO.circleForests R n fun i : Fin 0 => (i.elim0 : ℕ)) =
      LeggedGraph.cls R emptyLegged := by
    rw [Canon.FiniteType.LMO.circleForests, familyCls, mapLegsCls_trans]
    exact (congrArg (fun e => mapLegsCls R e _) (Equiv.ext fun l => l.elim)).trans
      (mapLegsCls_refl _)
  rw [← Placing.classOn_ofDiagram R κ D, ← (Space.legged R D.L).symm_apply_apply (D.graph.cls R),
    relativeIota_classOn 0 δ n hκ (Placing.ofDiagram D) (Equiv.emptySum Empty D.L).symm
      (a := fun i => i.elim0) (Equiv.equivEmpty _) q (fun i => i.elim0) ?_, hF]
  · simp only [glueKeep, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show mapLegsCls R (Equiv.emptySum Empty D.L).symm (Space.legged R D.L (D.graph.cls R)) =
        unionCls R (LeggedGraph.cls R emptyLegged) (Space.legged R D.L (D.graph.cls R)) by
      rw [unionCls_comm (Space.legged R D.L (D.graph.cls R))]
      conv_lhs => rw [← unionCls_empty (Space.legged R D.L (D.graph.cls R)), mapLegsCls_trans]
      exact congrArg (fun e => mapLegsCls R e _) (Equiv.ext (by
        rintro (b | l)
        · rfl
        · exact l.elim)),
      partialPairCls_unionCls, classOn_unionCls_eq_smul, pairCls_emptyLegged, one_smul,
      LinearEquiv.symm_apply_apply, q.classOn_cls_of_linked R _ D.graph D.linked_leg]
  · refine SiteKind.SameLegs.of_eq _ ?_
    rw [hq]
    exact List.map_id' _

/-- On the chord diagrams of one circle the map is the map to closed Jacobi diagrams. -/
theorem relativeIota_circleClass (y : ChordDiagram.Space R 1) :
    relativeIota R (fun _ : Fin 1 => SiteKind.circle) 0 δ n (fun _ => Or.inr rfl)
        (LoopExpansion.circleClass R 1 y) = ofChordSpace R y := by
  refine LinearMap.congr_fun
    (f := relativeIota R (fun _ : Fin 1 => SiteKind.circle) 0 δ n (fun _ => Or.inr rfl) ∘ₗ
      LoopExpansion.circleClass R 1) (g := ofChordSpace R)
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)) y
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  change relativeIota R _ 0 δ n (fun _ => Or.inr rfl) (LoopExpansion.circleClass R 1
      (ChordDiagram.Space.of R (OnCircles.mk w hw))) =
    ofChordSpace R (ChordDiagram.Space.of R (OnCircles.mk w hw))
  rw [LoopExpansion.circleClass_of_mk]
  change _ = Finsupp.lift (ClosedSpace R) R (OnCircles 1)
    (fun D => TangleSpace.of R _ (ofChordDiagram D)) (Finsupp.single (OnCircles.mk w hw) 1)
  rw [Finsupp.lift_apply, Finsupp.sum_single_index
      (zero_smul R (TangleSpace.of R _ (ofChordDiagram (OnCircles.mk w hw)))), one_smul,
    ofChordDiagram_eq_of_chordTangle]
  have hcov : ∀ p, p ∈ codePlaces w 0 := fun p => mem_codePlaces.2 (Subsingleton.elim _ _)
  let q : Placing Unit (Σ c : Fin 1, Fin (w c).length) :=
    { legs := fun _ => codePlaces w 0
      legs_nodup := fun _ => codePlaces_nodup w 0
      legs_disjoint := fun _ _ h => absurd (Subsingleton.elim _ _) h
      legs_cover := fun p => ⟨(), hcov p⟩ }
  rw [relativeIota_of_oneSite δ n _ (codeTangle w hw) q rfl]
  have hv : ∀ a ∈ (codePlaces w 0).map (placeLetter w),
      ((codePlaces w 0).map (placeLetter w)).count a = 2 := by
    rw [map_placeLetter_codePlaces]
    exact count_eq_two_of_isCode hw
  have h := pairingTangle_iso_chordTangle (codePartner_involutive hw) (codePartner_ne hw)
    (codePlaces w 0) (codePlaces_nodup w 0) hcov (placeLetter w)
    (fun p => ((codePartner_spec hw p _).1 rfl).2) hv
  refine (TangleSpace.of_iso (k := R) h).symm.trans ?_
  congr 2
  exact map_placeLetter_codePlaces w 0

end SkeinStructure.NullType

end
