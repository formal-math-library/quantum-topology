import Canon.Bridge.Proofs.KhovanovRozansky.HomologyInduces
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedEquivalences
import Canon.Bridge.Proofs.KhovanovRozansky.StepMatchingTranslate
import Canon.Lemmas.KhovanovRozansky.InsideEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.CarriedEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.CollapseOfArcs

/-!
# Marks taken away inside a disc

If one marking of a diagram collapses onto another inside a disc only, some equivalence between
the two markings that is the identity outside the disc induces the identity in homology.  For the
marked diagrams of a code it induces a sign times the identity of link homology.

## Main results

* `Canon.LinkHomology.KhovanovRozansky.DiagramMatching.exists_isHomotopyEquivalence_induces_id`.
* `Canon.Bridge.KhovanovRozansky.exists_isLocalEquivalence_induces_smul_id`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

variable {D D' : LinkDiagram} {n : ℕ}

/-- The identity is an equivalence of a marked diagram with itself, whatever is outside. -/
theorem isHomotopyEquivalence_source_id (L : DiagramMatching D D') :
    L.source.IsHomotopyEquivalence n 0 LinearMap.id := by
  have hσ : ∀ {α β : Type} (σ : α ≃. β), (σ.trans σ.symm).symm ≤ σ.trans σ.symm := fun σ => by
    rw [PEquiv.symm_trans_rev, PEquiv.symm_symm]
  refine ⟨source_isChainMap_id, LinearMap.id,
    (source_isChainMap_id (L := L)).restrict (L := L.source)
      (σ := L.source.symm.crossings) (τ := L.source.symm.marks) (α := L.source.symm.arcs)
      (hσ := hσ _) (hslot := L.source.symm.slot_eq) (harc := L.source.symm.arc_eq) (hσ _) (hσ _),
    cast (congrArg (L.source.source.IsNullHomotopic n 0 0)
      (sub_self (LinearMap.id : L.marking.Chain →ₗ[ℚ] L.marking.Chain)).symm)
      (isNullHomotopic_zero _ 0 0),
    cast (congrArg (L.source.symm.source.IsNullHomotopic n 0 0)
      (sub_self (LinearMap.id : L.marking.Chain →ₗ[ℚ] L.marking.Chain)).symm)
      (isNullHomotopic_zero _ 0 0)⟩

/-- If the first marking of a diagram is the second with marks taken away inside a disc, some
equivalence between the two that is the identity outside induces the identity. -/
theorem exists_isHomotopyEquivalence_induces_id (L : DiagramMatching D D)
    (C : LinkMarking.Collapse L.marking L.marking')
    (hcrossing : ∀ c c', c' ∈ L.crossings c → c = c')
    (hmark : ∀ m m', m' ∈ L.marks m → C.mark m = m')
    (harc : ∀ j j', j' ∈ L.arcs j → C.arc j = j') :
    ∃ f, L.IsHomotopyEquivalence n 0 f ∧ L.Induces n 0 f (GradedMap.id n D) := by
  have hs : ∀ {α β : Type} (σ : α ≃. β) (f : α → β), (∀ a b, b ∈ σ a → f a = b) →
      Function.Injective f → ∀ a b, b ∈ σ.symm.trans σ.symm.symm (f a) ↔ b ∈ σ a := by
    intro α β σ f hf hinj a b
    rw [PEquiv.symm_symm, PEquiv.mem_trans]
    constructor
    · rintro ⟨a', ha', hb⟩
      obtain rfl : a' = a := hinj (hf a' _ ((PEquiv.mem_iff_mem _).1 ha'))
      exact hb
    · exact fun hb => ⟨a, (PEquiv.mem_iff_mem _).2 (by rwa [hf a b hb]), hb⟩
  have hrange : ∀ {α β : Type} (σ : α ≃. β) (f : α → β), (∀ a b, b ∈ σ a → f a = b) →
      ∀ b b', b' ∈ σ.symm.trans σ.symm.symm b → b ∈ Set.range f := fun σ f hf b b' h => by
    obtain ⟨a, ha, -⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    exact ⟨a, hf a b ((PEquiv.mem_iff_mem _).1 ha)⟩
  let E : Collapse L L.symm.source :=
    { left := C
      right :=
        { mark := id
          retract := id
          retract_mark := fun _ => rfl
          toMark_retract := fun _ => rfl
          slotVariable_retract := fun _ => rename_id_apply _
          arc := id
          injective_arc := Function.injective_id
          arc_retract := fun _ => Prod.ext (rename_id_apply _) (rename_id_apply _)
          arc_retract_of_notMem := fun j h => absurd ⟨j, rfl⟩ h }
      crossings_eq := PEquiv.ext fun c => Option.ext fun c' =>
        (hs L.crossings id hcrossing Function.injective_id c c').symm
      mem_range_mark := fun x x' hx => ⟨hrange L.marks C.mark hmark x x' hx, x', rfl⟩
      mem_range_arc := fun j j' hj => ⟨hrange L.arcs C.arc harc j j' hj, j', rfl⟩
      marks_iff := fun m m' => hs L.marks C.mark hmark C.mark_injective m m'
      arcs_iff := fun j j' => hs L.arcs C.arc harc C.injective_arc j j' }
  obtain ⟨a, b, -, -, h, h', -⟩ := E.exists_isCarriage n
  exact ⟨_, h.isHomotopyEquivalence h' (isHomotopyEquivalence_source_id L.symm),
    h.induces source_isChainMap_id (add_zero _) _ induces_id⟩

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (LinkMarking DiagramMatching GradedMap)

variable {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ}
  {m m' : _root_.KhovanovRozansky.LinkMarking X}
  {σ : Fin X.1.numCrossings ≃. Fin X.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking X.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking X.2 m').arcs.length}

/-- If the first marking of a code is the second with marks taken away inside a disc, some
equivalence inside the disc induces a sign times the identity on link homology. -/
theorem exists_isLocalEquivalence_induces_smul_id
    (h₁ : ∀ k, 0 < (toLinkMarking X.2 m).circleMarks k)
    (h₂ : ∀ k, 0 < (toLinkMarking X.2 m').circleMarks k)
    (h₃ : ∀ c c', c' ∈ σ c →
      (X.1.toLinkDiagram X.2).isPositive c' = (X.1.toLinkDiagram X.2).isPositive c)
    (h₄ : ∀ c c', c' ∈ σ c → ∀ k : Fin 4, ∃ u u', u' ∈ τ u ∧
      (toLinkMarking X.2 m).slotVariable (c, k) = MvPolynomial.X u ∧
      (toLinkMarking X.2 m').slotVariable (c', k) = MvPolynomial.X u')
    (h₅ : ∀ j j', j' ∈ α j → ∃ u u' v v', u' ∈ τ u ∧ v' ∈ τ v ∧
      (toLinkMarking X.2 m).arcs.get j = (MvPolynomial.X u, MvPolynomial.X v) ∧
      (toLinkMarking X.2 m').arcs.get j' = (MvPolynomial.X u', MvPolynomial.X v'))
    (C : LinkMarking.Collapse (toLinkMarking X.2 m) (toLinkMarking X.2 m'))
    (hσ : ∀ c c', c' ∈ σ c → c = c') (hτ : ∀ u u', u' ∈ τ u → C.mark u = u')
    (hα : ∀ j j', j' ∈ α j → C.arc j = j') :
    ∃ (g : m.Chain n →ₗ[ℚ] m'.Chain n) (ε : ℚ), ε ≠ 0 ∧
      (discMatching m m' σ τ α).IsLocalEquivalence n 0 g ∧
      (discMatching m m' σ τ α).Induces n 0 0 0 g (ε • LinearMap.id) := by
  obtain ⟨f, hf, hi⟩ := DiagramMatching.exists_isHomotopyEquivalence_induces_id (n := n)
    ⟨toLinkMarking X.2 m, toLinkMarking X.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ C hσ hτ hα
  have h := induces_transferMap hf.1 (add_zero _) hi
  rw [GradedMap.total_id, LinearMap.id_comp, LinearEquiv.comp_symm] at h
  have hs : ∀ μ : _root_.KhovanovRozansky.LinkMarking X, (closingSign μ : ℚ) ≠ 0 := fun μ =>
    Int.cast_ne_zero.2 (left_ne_zero_of_mul (closingSign_mul_self (m := μ) ▸ one_ne_zero))
  exact ⟨_, _, mul_ne_zero (hs m) (hs m'), isLocalEquivalence_transferMap hf, h⟩

end Canon.Bridge.KhovanovRozansky
