import Canon.Algebra.CircuitAlgebra.DirectedLaws.Basic

namespace DirectedCircuitAlgebra

/-- A term of the free algebra on `G` of type `t`: a number `n` of inputs, their boundary types,
a wiring diagram with those inputs and output `t`, and a generator at each input. -/
abbrev FreeTerm (G : ℕ → ℕ → Type) (t : ℕ × ℕ) : Type :=
  Σ (n : ℕ) (ins : Fin n → ℕ × ℕ), WiringDiagram ins t × (∀ i, G (ins i).1 (ins i).2)

/-- Two terms are related when a renumbering `e` of the inputs carries the first to the second,
the boundary types agreeing along `e` (the proof `h`). -/
def FreeRel (G : ℕ → ℕ → Type) (t : ℕ × ℕ) (a b : FreeTerm G t) : Prop :=
  ∃ e : Fin a.1 ≃ Fin b.1, ∃ h : (fun i => a.2.1 (e.symm i)) = b.2.1,
    h ▸ (a.2.2.1.reindex e, fun i => a.2.2.2 (e.symm i)) = b.2.2

namespace FreeTerm

variable {G : ℕ → ℕ → Type} {t : ℕ × ℕ}

/-- A term with its inputs renumbered along `e`. -/
def reindex (a : FreeTerm G t) {m : ℕ} (e : Fin a.1 ≃ Fin m) : FreeTerm G t :=
  ⟨m, fun i => a.2.1 (e.symm i), a.2.2.1.reindex e, fun i => a.2.2.2 (e.symm i)⟩

/-- A renumbering under which the boundary types, the diagram and the generators agree carries
the first term to the second. -/
theorem reindex_eq_of_rel {n m : ℕ} {ins : Fin n → ℕ × ℕ} {ins' : Fin m → ℕ × ℕ}
    {D : WiringDiagram ins t} {D' : WiringDiagram ins' t} {g : ∀ i, G (ins i).1 (ins i).2}
    {g' : ∀ i, G (ins' i).1 (ins' i).2} (e : Fin n ≃ Fin m)
    (h : (fun i => ins (e.symm i)) = ins')
    (he : h ▸ (D.reindex e, fun i => g (e.symm i)) = (D', g')) :
    reindex ⟨n, ins, D, g⟩ e = ⟨m, ins', D', g'⟩ := by
  subst h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rfl

/-- Two terms are related exactly when a renumbering of the first is the second. -/
theorem freeRel_iff (a b : FreeTerm G t) :
    FreeRel G t a b ↔ ∃ (m : ℕ) (e : Fin a.1 ≃ Fin m), a.reindex e = b := by
  constructor
  · obtain ⟨n, ins, D, g⟩ := a
    obtain ⟨m, ins', D', g'⟩ := b
    rintro ⟨e, h, he⟩
    exact ⟨m, e, reindex_eq_of_rel e h he⟩
  · rintro ⟨m, e, rfl⟩
    exact ⟨e, rfl, rfl⟩

/-- Renumbering along the identity changes nothing. -/
theorem reindex_refl (a : FreeTerm G t) : a.reindex (Equiv.refl _) = a := by
  obtain ⟨n, ins, D, g⟩ := a
  show (⟨n, ins, D.reindex (Equiv.refl _), g⟩ : FreeTerm G t) = ⟨n, ins, D, g⟩
  rw [WiringDiagram.reindex_refl D]

/-- Renumbering twice is renumbering along the composite. -/
theorem reindex_reindex (a : FreeTerm G t) {m k : ℕ} (e : Fin a.1 ≃ Fin m) (e' : Fin m ≃ Fin k) :
    (a.reindex e).reindex e' = a.reindex (e.trans e') := by
  obtain ⟨n, ins, D, g⟩ := a
  show (⟨k, _, (D.reindex e).reindex e', _⟩ : FreeTerm G t) = ⟨k, _, D.reindex (e.trans e'), _⟩
  rw [WiringDiagram.reindex_reindex e e' D]
  rfl

/-- Renumbering along `e` and then back along its inverse gives the term back. -/
theorem reindex_reindex_symm (a : FreeTerm G t) {m : ℕ} (e : Fin a.1 ≃ Fin m) :
    (a.reindex e).reindex e.symm = a := by
  rw [reindex_reindex, Equiv.self_trans_symm, reindex_refl]

end FreeTerm

/-- The relation of the free algebra is an equivalence. -/
theorem freeRel_equivalence (G : ℕ → ℕ → Type) (t : ℕ × ℕ) : Equivalence (FreeRel G t) where
  refl a := (FreeTerm.freeRel_iff a a).mpr ⟨a.1, Equiv.refl _, FreeTerm.reindex_refl a⟩
  symm {a b} h := by
    obtain ⟨m, e, rfl⟩ := (FreeTerm.freeRel_iff a b).mp h
    exact (FreeTerm.freeRel_iff _ _).mpr ⟨a.1, e.symm, FreeTerm.reindex_reindex_symm a e⟩
  trans {a b c} h h' := by
    obtain ⟨m, e, rfl⟩ := (FreeTerm.freeRel_iff a b).mp h
    obtain ⟨k, e', rfl⟩ := (FreeTerm.freeRel_iff _ c).mp h'
    exact (FreeTerm.freeRel_iff _ _).mpr
      ⟨k, e.trans e', (FreeTerm.reindex_reindex a e e').symm⟩

/-- The class of a term renumbered onto `Fin` does not depend on the numbering: any two
renumberings of one term are related. -/
theorem freeRel_reindex {G : ℕ → ℕ → Type} {t : ℕ × ℕ} (a : FreeTerm G t) {m k : ℕ}
    (e₁ : Fin a.1 ≃ Fin m) (e₂ : Fin a.1 ≃ Fin k) : FreeRel G t (a.reindex e₁) (a.reindex e₂) :=
  (freeRel_equivalence G t).trans
    ((freeRel_equivalence G t).symm ((FreeTerm.freeRel_iff _ _).mpr ⟨m, e₁, rfl⟩))
    ((FreeTerm.freeRel_iff _ _).mpr ⟨k, e₂, rfl⟩)

end DirectedCircuitAlgebra
