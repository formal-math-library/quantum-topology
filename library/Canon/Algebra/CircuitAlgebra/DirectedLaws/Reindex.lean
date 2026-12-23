import Canon.Algebra.CircuitAlgebra.DirectedLaws.Basic

namespace DirectedCircuitAlgebra.WiringDiagram

section Transport

variable {T U G T' U' G' : Type} [Fintype G] [Fintype G']

/-- A point stays among the glued points for their number of steps exactly when it stays among
them for ever. -/
theorem iterate_card_isRight_iff (F : T ⊕ G ≃ U ⊕ G) (x : U ⊕ G) :
    ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G] x).isRight ↔
      ∀ k, ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[k] x).isRight := by
  refine ⟨fun h k => ?_, fun h => h _⟩
  rcases hx : (Sum.elim Sum.inl fun g => F (Sum.inr g))^[k] x with v | g
  · have hl := iterate_card_isLeft F x k (by rw [hx]; rfl)
    rcases hy : (Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G] x with v' | g'
    · rw [hy] at h
      simp at h
    · rw [hy] at hl
      simp at hl
  · rfl

omit [Fintype G] [Fintype G'] in
/-- The step of a renamed gluing is the renamed step. -/
theorem step_transport (F : T ⊕ G ≃ U ⊕ G) (eT : T ≃ T') (eU : U ≃ U') (eG : G ≃ G') (k : ℕ)
    (x : U ⊕ G) :
    (Sum.elim Sum.inl fun g =>
        ((eT.sumCongr eG).symm.trans (F.trans (eU.sumCongr eG))) (Sum.inr g))^[k]
        (eU.sumCongr eG x) =
      eU.sumCongr eG ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[k] x) := by
  refine (Function.Semiconj.iterate_right (f := eU.sumCongr eG) (fun y => ?_) k x).symm
  rcases y with u | g
  · rfl
  · simp

/-- Sub-lemma A1: renaming tails, heads and glued points renames the walks and keeps the
cycles. -/
theorem walkTransport : WalkTransport := by
  intro T U G T' U' G' _ _ F eT eU eG
  set F' := (eT.sumCongr eG).symm.trans (F.trans (eU.sumCongr eG)) with hF'
  refine ⟨Equiv.ext fun t' => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := eT.surjective t'
    have he := walk_ends F t
    rcases hx : (Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G] (F (Sum.inl t))
      with u | g
    · have hw : walkEquiv F t = u := walkEquiv_eq_of_iterate F t u _ hx
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, hw]
      refine walkEquiv_eq_of_iterate F' (eT t) (eU u) (Fintype.card G) ?_
      have h0 : F' (Sum.inl (eT t)) = eU.sumCongr eG (F (Sum.inl t)) := by simp [hF']
      rw [h0, step_transport, hx]
      rfl
    · rw [hx] at he
      simp at he
  · unfold cycleCount
    have hc : Fintype.card G' = Fintype.card G := (Fintype.card_congr eG).symm
    refine Nat.card_congr (Quot.congr ?_ ?_)
    · refine (Equiv.subtypeEquiv eG.symm fun g' => ?_)
      obtain ⟨g, rfl⟩ := eG.surjective g'
      rw [iterate_card_isRight_iff, iterate_card_isRight_iff]
      simp only [Equiv.symm_apply_apply]
      refine forall_congr' fun k => ?_
      have := step_transport F eT eU eG k (Sum.inr g)
      simp only [Equiv.sumCongr_apply, Sum.map_inr] at this
      rw [this]
      rcases (Sum.elim Sum.inl fun g => F (Sum.inr g))^[k] (Sum.inr g) with v | g'' <;> rfl
    · rintro ⟨a', ha⟩ ⟨b', hb⟩
      obtain ⟨a, rfl⟩ := eG.surjective a'
      obtain ⟨b, rfl⟩ := eG.surjective b'
      simp only [Equiv.subtypeEquiv_apply, Equiv.symm_apply_apply, hF', Equiv.trans_apply,
        Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr]
      rcases F (Sum.inr a) with u | g <;> simp

end Transport

/-- A re-indexed diagram, at an outer incoming point. -/
theorem reindex_arc_inl {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (e : ι ≃ ι') (D : WiringDiagram ins out) (a : Fin out.1) :
    (D.reindex e).arc (Sum.inl a) =
      Sum.map _root_.id (Equiv.sigmaCongrLeft' e) (D.arc (Sum.inl a)) :=
  rfl

/-- A re-indexed diagram, at an outgoing point of an input. -/
theorem reindex_arc_inr {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (e : ι ≃ ι') (D : WiringDiagram ins out) (i' : ι') (b : Fin (ins (e.symm i')).2) :
    (D.reindex e).arc (Sum.inr ⟨i', b⟩) =
      Sum.map _root_.id (Equiv.sigmaCongrLeft' e) (D.arc (Sum.inr ⟨e.symm i', b⟩)) :=
  rfl

/-- Re-indexing the inner diagrams is re-indexing the composite. -/
theorem comp_reindex : CompReindex := by
  intro ι _ ins out D κ κ' _ _ ins' e Ds
  let TT : Fin out.1 ⊕ (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).2) ≃
      Fin out.1 ⊕ (Σ p : Σ j, κ' j, Fin ((ins' p.1 ∘ (e p.1).symm) p.2).2) :=
    (Equiv.refl (Fin out.1)).sumCongr
      (Equiv.sigmaCongrLeft' (β := fun p : Σ j, κ j => Fin (ins' p.1 p.2).2)
        (Equiv.sigmaCongrRight e))
  let HH : Fin out.2 ⊕ (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1) ≃
      Fin out.2 ⊕ (Σ p : Σ j, κ' j, Fin ((ins' p.1 ∘ (e p.1).symm) p.2).1) :=
    (Equiv.refl (Fin out.2)).sumCongr
      (Equiv.sigmaCongrLeft' (β := fun p : Σ j, κ j => Fin (ins' p.1 p.2).1)
        (Equiv.sigmaCongrRight e))
  have hglue : glue D (fun j => (Ds j).reindex (e j)) =
      (TT.sumCongr (Equiv.refl _)).symm.trans
        ((glue D Ds).trans (HH.sumCongr (Equiv.refl _))) := by
    refine Equiv.ext fun x => ?_
    show _ = (HH.sumCongr (Equiv.refl _)) (glue D Ds ((TT.sumCongr (Equiv.refl _)).symm x))
    apply (Equiv.symm_apply_eq _).mp
    rcases x with (a | ⟨⟨j, k'⟩, c⟩) | (q | ⟨j, c⟩)
    · show _ = glue D Ds (Sum.inl (Sum.inl a))
      rw [glue_inl_inl, glue_inl_inl]
      rcases D.arc (Sum.inl a) with b | q <;> rfl
    · show _ = glue D Ds (Sum.inl (Sum.inr ⟨⟨j, (e j).symm k'⟩, c⟩))
      rw [glue_inl_inr, glue_inl_inr, reindex_arc_inr]
      rcases (Ds j).arc (Sum.inr ⟨(e j).symm k', c⟩) with b | ⟨k, c'⟩
      · rfl
      · exact congrArg (fun s : Σ k, Fin (ins' j k).1 =>
          (Sum.inl (Sum.inr ⟨⟨j, s.1⟩, s.2⟩) : (Fin out.2 ⊕ Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1) ⊕
            ((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1))))
          ((Equiv.sigmaCongrLeft (β := fun k => Fin (ins' j k).1) (e j).symm).apply_symm_apply
            ⟨k, c'⟩)
    · show _ = glue D Ds (Sum.inr (Sum.inl q))
      rw [glue_inr_inl, glue_inr_inl]
      rcases D.arc (Sum.inr q) with b | q <;> rfl
    · show _ = glue D Ds (Sum.inr (Sum.inr ⟨j, c⟩))
      rw [glue_inr_inr, glue_inr_inr, reindex_arc_inl]
      rcases (Ds j).arc (Sum.inl c) with b | ⟨k, c'⟩
      · rfl
      · exact congrArg (fun s : Σ k, Fin (ins' j k).1 =>
          (Sum.inl (Sum.inr ⟨⟨j, s.1⟩, s.2⟩) : (Fin out.2 ⊕ Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1) ⊕
            ((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1))))
          ((Equiv.sigmaCongrLeft (β := fun k => Fin (ins' j k).1) (e j).symm).apply_symm_apply
            ⟨k, c'⟩)
  refine eq_of_arc_circles (fun x => ?_) ?_
  · rw [comp_arc, hglue, (walkTransport _ _ _ _ _ _ (glue D Ds) TT HH (Equiv.refl _)).1]
    rfl
  · rw [comp_circles, hglue, (walkTransport _ _ _ _ _ _ (glue D Ds) TT HH (Equiv.refl _)).2]
    rfl

/-- Re-indexing the outer diagram is re-indexing the composite. -/
theorem reindex_comp : ReindexComp := by
  intro ι ι' _ _ ins out e D κ _ ins' Ds
  let σ₁ := Equiv.sigmaCongrLeft' (β := fun j => Fin (ins j).1) e
  let σ₂ := Equiv.sigmaCongrLeft' (β := fun j => Fin (ins j).2) e
  let eG : (Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1) ≃
      (Σ j', Fin ((ins ∘ e.symm) j').2) ⊕ (Σ j', Fin ((ins ∘ e.symm) j').1) :=
    σ₂.sumCongr σ₁
  let TT : Fin out.1 ⊕ (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).2) ≃
      Fin out.1 ⊕ (Σ p : Σ j', κ (e.symm j'), Fin (ins' (e.symm p.1) p.2).2) :=
    (Equiv.refl (Fin out.1)).sumCongr
      (Equiv.sigmaCongrLeft' (β := fun p : Σ j, κ j => Fin (ins' p.1 p.2).2)
        (Equiv.sigmaCongrLeft' e))
  let HH : Fin out.2 ⊕ (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1) ≃
      Fin out.2 ⊕ (Σ p : Σ j', κ (e.symm j'), Fin (ins' (e.symm p.1) p.2).1) :=
    (Equiv.refl (Fin out.2)).sumCongr
      (Equiv.sigmaCongrLeft' (β := fun p : Σ j, κ j => Fin (ins' p.1 p.2).1)
        (Equiv.sigmaCongrLeft' e))
  have hglue : glue (D.reindex e) (fun j' => Ds (e.symm j')) =
      (TT.sumCongr eG).symm.trans ((glue D Ds).trans (HH.sumCongr eG)) := by
    refine Equiv.ext fun x => ?_
    show _ = (HH.sumCongr eG) (glue D Ds ((TT.sumCongr eG).symm x))
    apply (Equiv.symm_apply_eq _).mp
    rcases x with (a | ⟨⟨j', k⟩, c⟩) | (⟨j', b⟩ | ⟨j', c⟩)
    · show _ = glue D Ds (Sum.inl (Sum.inl a))
      rw [glue_inl_inl, glue_inl_inl, reindex_arc_inl]
      rcases D.arc (Sum.inl a) with b | q
      · rfl
      · exact congrArg (fun s => (Sum.inr (Sum.inr s) : (Fin out.2 ⊕
          Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1) ⊕ ((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1))))
          (σ₁.symm_apply_apply q)
    · show _ = glue D Ds (Sum.inl (Sum.inr ⟨⟨e.symm j', k⟩, c⟩))
      rw [glue_inl_inr, glue_inl_inr]
      rcases (Ds (e.symm j')).arc (Sum.inr ⟨k, c⟩) with b | q <;> rfl
    · show _ = glue D Ds (Sum.inr (Sum.inl ⟨e.symm j', b⟩))
      rw [glue_inr_inl, glue_inr_inl, reindex_arc_inr]
      rcases D.arc (Sum.inr ⟨e.symm j', b⟩) with b | q
      · rfl
      · exact congrArg (fun s => (Sum.inr (Sum.inr s) : (Fin out.2 ⊕
          Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1) ⊕ ((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1))))
          (σ₁.symm_apply_apply q)
    · show _ = glue D Ds (Sum.inr (Sum.inr ⟨e.symm j', c⟩))
      rw [glue_inr_inr, glue_inr_inr]
      rcases (Ds (e.symm j')).arc (Sum.inl c) with b | q <;> rfl
  refine eq_of_arc_circles (fun x => ?_) ?_
  · rw [comp_arc, hglue, (walkTransport _ _ _ _ _ _ (glue D Ds) TT HH eG).1]
    rfl
  · rw [comp_circles, hglue, (walkTransport _ _ _ _ _ _ (glue D Ds) TT HH eG).2,
      Equiv.sum_comp e.symm (fun j => (Ds j).circles)]
    rfl

/-- The renumbering onto `Fin` does not depend on the chosen enumeration: two enumerations differ
by a renumbering of `Fin`, along which the two renumbered diagrams correspond with no cast. -/
theorem reindexEnum : ReindexEnum := by
  intro κ _ ins t m n D e₁ e₂
  obtain ⟨ε, rfl⟩ : ∃ ε : Fin m ≃ Fin n, e₂ = e₁.trans ε :=
    ⟨e₁.symm.trans e₂, by ext; simp⟩
  exact ⟨ε, rfl, reindex_reindex e₁ ε D⟩

/-- The six laws proved so far, and associativity from its road, give the target. -/
theorem compositionLaws_of_road (h : CompAssocOfRoad) (hS : StagedWalk) (hC : StagedCycles)
    (hP : SpectatorWalk) (hF : SigmaFamilyWalk) : CompositionLaws :=
  ⟨id_comp, comp_id, reindex_refl, reindex_reindex, comp_reindex, reindex_comp,
    h walkTransport hS hC hP hF⟩

end DirectedCircuitAlgebra.WiringDiagram
