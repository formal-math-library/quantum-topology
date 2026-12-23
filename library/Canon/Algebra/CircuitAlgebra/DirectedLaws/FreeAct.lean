import Canon.Algebra.CircuitAlgebra.DirectedLaws.Assoc
import Canon.Algebra.CircuitAlgebra.DirectedLaws.FreeRel

namespace DirectedCircuitAlgebra

namespace FreeTerm

variable {G : ℕ → ℕ → Type} {t : ℕ × ℕ}

/-- A diagram with any finite inputs and a generator at each, its inputs numbered onto `Fin N`
along `e`. -/
def numbered {κ : Type} [Fintype κ] {insK : κ → ℕ × ℕ} (X : WiringDiagram insK t)
    (g : ∀ p, G (insK p).1 (insK p).2) {N : ℕ} (e : κ ≃ Fin N) : FreeTerm G t :=
  ⟨N, fun i => insK (e.symm i), X.reindex e, fun i => g (e.symm i)⟩

/-- Renumbering a numbered term is numbering along the composite. -/
theorem numbered_reindex {κ : Type} [Fintype κ] {insK : κ → ℕ × ℕ} (X : WiringDiagram insK t)
    (g : ∀ p, G (insK p).1 (insK p).2) {N M : ℕ} (e : κ ≃ Fin N) (e' : Fin N ≃ Fin M) :
    (numbered X g e).reindex e' = numbered X g (e.trans e') := by
  show (⟨M, _, (X.reindex e).reindex e', _⟩ : FreeTerm G t) = ⟨M, _, X.reindex (e.trans e'), _⟩
  rw [WiringDiagram.reindex_reindex e e' X]
  rfl

/-- Numbering a re-indexed diagram is numbering the diagram along the composite. -/
theorem numbered_reindex_diagram {κ κ' : Type} [Fintype κ] [Fintype κ'] {insK : κ → ℕ × ℕ}
    (X : WiringDiagram insK t) (g : ∀ p, G (insK p).1 (insK p).2) (σ : κ ≃ κ') {N : ℕ}
    (e : κ' ≃ Fin N) :
    numbered (X.reindex σ) (fun p => g (σ.symm p)) e = numbered X g (σ.trans e) := by
  show (⟨N, _, (X.reindex σ).reindex e, _⟩ : FreeTerm G t) = ⟨N, _, X.reindex (σ.trans e), _⟩
  rw [WiringDiagram.reindex_reindex σ e X]
  rfl

/-- The first independence lemma: the class of a numbered term does not depend on the
numbering. -/
theorem freeRel_numbered {κ : Type} [Fintype κ] {insK : κ → ℕ × ℕ} (X : WiringDiagram insK t)
    (g : ∀ p, G (insK p).1 (insK p).2) {N M : ℕ} (e₁ : κ ≃ Fin N) (e₂ : κ ≃ Fin M) :
    FreeRel G t (numbered X g e₁) (numbered X g e₂) := by
  refine (freeRel_iff _ _).mpr ⟨M, e₁.symm.trans e₂, ?_⟩
  rw [numbered_reindex, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

/-- The composite term: the diagrams of the terms `a j` glued into `D`, with their generators,
the inputs of the composite numbered onto `Fin N` along `e`. -/
noncomputable def compTerm {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} (D : WiringDiagram ins t)
    (a : ∀ j, FreeTerm G (ins j)) {N : ℕ} (e : (Σ j, Fin (a j).1) ≃ Fin N) : FreeTerm G t :=
  numbered (D.comp fun j => (a j).2.2.1) (fun p => (a p.1).2.2.2 p.2) e

/-- The second independence lemma: related terms in every input, and any numberings, give related
composite terms. -/
theorem freeRel_compTerm {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} (D : WiringDiagram ins t)
    (a a' : ∀ j, FreeTerm G (ins j)) (h : ∀ j, FreeRel G (ins j) (a j) (a' j)) {N M : ℕ}
    (e : (Σ j, Fin (a j).1) ≃ Fin N) (e' : (Σ j, Fin (a' j).1) ≃ Fin M) :
    FreeRel G t (compTerm D a e) (compTerm D a' e') := by
  choose m f hf using fun j => (freeRel_iff _ _).mp (h j)
  obtain rfl : a' = fun j => (a j).reindex (f j) := funext fun j => (hf j).symm
  have key : compTerm D (fun j => (a j).reindex (f j)) e' =
      numbered (D.comp fun j => (a j).2.2.1) (fun p => (a p.1).2.2.2 p.2)
        ((Equiv.sigmaCongrRight f).trans e') := by
    show numbered (κ := Σ j, Fin (m j)) (D.comp fun j => (a j).2.2.1.reindex (f j)) _ e' = _
    rw [WiringDiagram.comp_reindex D f (fun j => (a j).2.2.1)]
    exact numbered_reindex_diagram (D.comp fun j => (a j).2.2.1) (fun p => (a p.1).2.2.2 p.2)
      (Equiv.sigmaCongrRight f) e'
  rw [key]
  exact freeRel_numbered _ _ e _

end FreeTerm

/-- The action of a diagram on classes of the free algebra: through a chosen term in each class
and a chosen numbering of the inputs of the composite. By the two independence lemmas its value
depends on neither choice (`freeAct_mk`). -/
noncomputable def freeAct {G : ℕ → ℕ → Type} {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ}
    {out : ℕ × ℕ} (D : WiringDiagram ins out) (x : ∀ i, Quot (FreeRel G (ins i))) :
    Quot (FreeRel G out) :=
  Quot.mk _ (FreeTerm.compTerm D (fun i => (x i).out) (Fintype.equivFin _))

/-- The computation rule on classes: on the classes of any terms `a i`, the action is the class
of their composite term, numbered along any `e`. -/
theorem freeAct_mk {G : ℕ → ℕ → Type} {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (D : WiringDiagram ins out) (a : ∀ i, FreeTerm G (ins i)) {N : ℕ}
    (e : (Σ j, Fin (a j).1) ≃ Fin N) :
    freeAct D (fun i => Quot.mk _ (a i)) = Quot.mk _ (FreeTerm.compTerm D a e) := by
  refine Quot.sound (FreeTerm.freeRel_compTerm D _ a (fun j => ?_) _ e)
  exact (freeRel_equivalence G (ins j)).eqvGen_iff.mp (Quot.eqvGen_exact (Quot.out_eq _))

/-- The identity acts as the identity on classes. -/
theorem freeAct_id {G : ℕ → ℕ → Type} (t : ℕ × ℕ) (x : Quot (FreeRel G t)) :
    freeAct (WiringDiagram.id t) (fun _ => x) = x := by
  conv_rhs => rw [← Quot.out_eq x]
  refine Quot.sound ?_
  have key : FreeTerm.compTerm (WiringDiagram.id t) (fun _ : Fin 1 => x.out) (Fintype.equivFin _) =
      x.out.reindex ((WiringDiagram.sigmaUnitLeft _).trans (Fintype.equivFin _)) := by
    show FreeTerm.numbered (κ := Σ _ : Fin 1, Fin x.out.1)
      ((WiringDiagram.id t).comp fun _ => x.out.2.2.1) _ _ = _
    rw [WiringDiagram.id_comp x.out.2.2.1]
    exact FreeTerm.numbered_reindex_diagram x.out.2.2.1 x.out.2.2.2
      (WiringDiagram.sigmaUnitLeft _) _
  rw [key]
  exact (freeRel_equivalence _ _).symm ((FreeTerm.freeRel_iff _ _).mpr ⟨_, _, rfl⟩)

/-- Renumbering the inputs of the diagram and the family together does not change the action. -/
theorem freeAct_reindex {G : ℕ → ℕ → Type} {ι ι' : Type} [Fintype ι] [Fintype ι']
    {ins : ι → ℕ × ℕ} {out : ℕ × ℕ} (e : ι ≃ ι') (D : WiringDiagram ins out)
    (x : ∀ i, Quot (FreeRel G (ins i))) :
    freeAct (D.reindex e) (fun i' => x (e.symm i')) = freeAct D x := by
  refine Quot.sound ?_
  have key : FreeTerm.compTerm (D.reindex e) (fun i' => (x (e.symm i')).out)
      (Fintype.equivFin _) = FreeTerm.numbered (D.comp fun j => (x j).out.2.2.1)
        (fun p => (x p.1).out.2.2.2 p.2)
        ((Equiv.sigmaCongrLeft' e).trans (Fintype.equivFin _)) := by
    show FreeTerm.numbered (κ := Σ j', Fin (x (e.symm j')).out.1)
      ((D.reindex e).comp fun j' => (x (e.symm j')).out.2.2.1) _ _ = _
    rw [WiringDiagram.reindex_comp e D (fun j => (x j).out.2.2.1)]
    exact FreeTerm.numbered_reindex_diagram (D.comp fun j => (x j).out.2.2.1)
      (fun p => (x p.1).out.2.2.2 p.2) (Equiv.sigmaCongrLeft' e) _
  rw [key]
  exact FreeTerm.freeRel_numbered _ _ _ _

/-- The action of a composite is the action of the outer diagram on the actions of the inner
ones. -/
theorem freeAct_comp {G : ℕ → ℕ → Type} {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ}
    {out : ℕ × ℕ} (D : WiringDiagram ins out) {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ × ℕ} (Ds : ∀ j, WiringDiagram (ins' j) (ins j))
    (x : ∀ p : Σ j, κ j, Quot (FreeRel G (ins' p.1 p.2))) :
    freeAct (D.comp Ds) x = freeAct D (fun j => freeAct (Ds j) (fun i => x ⟨j, i⟩)) := by
  show _ = freeAct D (fun j => Quot.mk _ (FreeTerm.compTerm (Ds j) (fun i => (x ⟨j, i⟩).out)
    (Fintype.equivFin _)))
  rw [freeAct_mk D _ (Fintype.equivFin _)]
  refine Quot.sound ?_
  have hL : FreeTerm.compTerm (D.comp Ds) (fun p => (x p).out) (Fintype.equivFin _) =
      FreeTerm.numbered (D.comp fun j => (Ds j).comp fun i => (x ⟨j, i⟩).out.2.2.1)
        (fun s => (x ⟨s.1, s.2.1⟩).out.2.2.2 s.2.2)
        ((Equiv.sigmaAssoc fun j i => Fin (x ⟨j, i⟩).out.1).symm.trans
          (Fintype.equivFin _)) := by
    show FreeTerm.numbered (κ := Σ p : Σ j, κ j, Fin (x p).out.1)
      ((D.comp Ds).comp fun p => (x p).out.2.2.1) _ _ = _
    rw [WiringDiagram.comp_assoc D Ds (fun p => (x p).out.2.2.1)]
    exact FreeTerm.numbered_reindex_diagram
      (D.comp fun j => (Ds j).comp fun i => (x ⟨j, i⟩).out.2.2.1)
      (fun s => (x ⟨s.1, s.2.1⟩).out.2.2.2 s.2.2)
      (Equiv.sigmaAssoc fun j i => Fin (x ⟨j, i⟩).out.1).symm _
  have hR : FreeTerm.compTerm D (fun j => FreeTerm.compTerm (Ds j) (fun i => (x ⟨j, i⟩).out)
        (Fintype.equivFin _)) (Fintype.equivFin _) =
      FreeTerm.numbered (D.comp fun j => (Ds j).comp fun i => (x ⟨j, i⟩).out.2.2.1)
        (fun s => (x ⟨s.1, s.2.1⟩).out.2.2.2 s.2.2)
        ((Equiv.sigmaCongrRight fun j => Fintype.equivFin _).trans (Fintype.equivFin _)) := by
    show FreeTerm.numbered
      (D.comp fun j => ((Ds j).comp fun i => (x ⟨j, i⟩).out.2.2.1).reindex
        (Fintype.equivFin _)) _ _ = _
    rw [WiringDiagram.comp_reindex D (fun j => Fintype.equivFin _)
      (fun j => (Ds j).comp fun i => (x ⟨j, i⟩).out.2.2.1)]
    exact FreeTerm.numbered_reindex_diagram
      (D.comp fun j => (Ds j).comp fun i => (x ⟨j, i⟩).out.2.2.1)
      (fun s => (x ⟨s.1, s.2.1⟩).out.2.2.2 s.2.2)
      (Equiv.sigmaCongrRight fun j => Fintype.equivFin _) _
  rw [hL, hR]
  exact FreeTerm.freeRel_numbered _ _ _ _

/-- The free directed circuit algebra on a family `G` of generators graded by (incoming, outgoing)
legs: terms up to renumbering their inputs, a diagram acting by gluing the terms' diagrams into it
(through chosen terms and a chosen numbering, on which the value does not depend). -/
noncomputable def Free (G : ℕ → ℕ → Type) : DirectedCircuitAlgebra.{0} where
  C t := Quot (FreeRel G t)
  act D x := freeAct D x
  act_id := freeAct_id
  act_comp D _ _ _ Ds x := freeAct_comp D Ds x
  act_reindex e D x := freeAct_reindex e D x

end DirectedCircuitAlgebra
