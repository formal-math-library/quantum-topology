/-
Marked braid words with the same chord diagram are joined by moves.
-/
import Canon.Lemmas.Braid.MarkedWord.NormalFormStab
import Canon.Lemmas.Braid.MarkedWord.KnotWord
import Canon.Lemmas.Braid.MarkedWord.DataMoves
import Canon.Lemmas.Braid.MarkedWord.GaussSort

/-!
# The chord diagram determines a marked braid word up to moves

Two marked braid words whose closures are singular knots with the same chord diagram are joined
by the moves of `Braid.MarkedWord.Step`: local relations (among them the change of sign of a
letter without a mark), rotations, stabilisations and renumberings of the marks
(`Braid.MarkedWord.eqvGen_step_of_chordDiagramFrom_eq`). Hence a function of marked words that is
unchanged by these moves depends on the chord diagram only
(`Braid.MarkedWord.eq_of_chordDiagramFrom_eq`); this is how the symbol of a Vassiliev invariant
of order at most `k` is seen to be well defined on closed braids with `k` double points.
-/

namespace Braid

namespace MarkedWord

variable {n n' k : ℕ}

/-- Two marked braid words whose closures are singular knots with the same chord diagram are
joined by moves. -/
theorem eqvGen_step_of_chordDiagramFrom_eq (w : MarkedWord n k) (w' : MarkedWord n' k)
    (hw : w.IsMarked) (hw' : w'.IsMarked) (k₀ : Fin n) (k₀' : Fin n')
    (hc : ∀ s, w.perm.SameCycle k₀ s) (hc' : ∀ s, w'.perm.SameCycle k₀' s)
    (h : w.chordDiagramFrom k₀ = w'.chordDiagramFrom k₀') :
    Relation.EqvGen (Step k) ⟨n, w⟩ ⟨n', w'⟩ := by
  have hv := valid_ev w hw k₀ hc
  have hv' := valid_ev w' hw' k₀' hc'
  rw [chordDiagramFrom_eq_mk w hw k₀ hc, chordDiagramFrom_eq_mk w' hw' k₀' hc'] at h
  have hg := Data.exists_rotate_of_mk_eq _ _ k₀ k₀' hv hv' h
  have hR : Data.IsMoveClosed (k := k)
      (fun x y => Relation.EqvGen (CE k) ⟨x.1, toQ x.2⟩ ⟨y.1, toQ y.2⟩) :=
    { equiv := ⟨fun _ => Relation.EqvGen.refl _, fun h => Relation.EqvGen.symm _ _ h,
        fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩
      relabel := fun d h => ce_relabel d h
      rot := fun c cs p => ce_rot c cs p
      swap := fun l₁ l₂ c c' p h₁ h₂ h₃ h₄ => by
        show Relation.EqvGen (CE k) ⟨_, toQ _⟩ ⟨_, toQ _⟩
        rw [toQ_swap l₁ l₂ c c' p h₁ h₂ h₃ h₄]
        exact Relation.EqvGen.refl _
      flip := fun l₁ l₂ j a b p => by
        show Relation.EqvGen (CE k) ⟨_, toQ _⟩ ⟨_, toQ _⟩
        rw [toQ_flip l₁ l₂ j a b p]
        exact Relation.EqvGen.refl _
      stab := fun d a => ce_stab d a
      rename := fun d σ => ce_rename d σ }
  have key := hR.rel_of_gauss (ev w) (ev w') k₀ k₀' hv hv' hg
  apply eqvGen_step_of_eqvGen_ce
  rw [mkQ_eq_toQ w, mkQ_eq_toQ w']
  exact key

/-- A function of marked braid words that is unchanged by the moves, on the words whose closure
is a singular knot, takes the same value on two such words with the same chord diagram. -/
theorem eq_of_chordDiagramFrom_eq {α : Type*} (S : (Σ n, MarkedWord n k) → α)
    (hS : ∀ x y, IsKnotWord x → Step k x y → S x = S y)
    (w : MarkedWord n k) (w' : MarkedWord n' k)
    (hw : w.IsMarked) (hw' : w'.IsMarked) (k₀ : Fin n) (k₀' : Fin n')
    (hc : ∀ s, w.perm.SameCycle k₀ s) (hc' : ∀ s, w'.perm.SameCycle k₀' s)
    (h : w.chordDiagramFrom k₀ = w'.chordDiagramFrom k₀') :
    S ⟨n, w⟩ = S ⟨n', w'⟩ := by
  have key : ∀ x y : Σ n, MarkedWord n k, Relation.EqvGen (Step k) x y →
      (IsKnotWord x ↔ IsKnotWord y) ∧ (IsKnotWord x → S x = S y) := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact ⟨h.isKnotWord_iff, fun hx => hS x y hx h⟩
    | refl x => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.mpr hy)).symm⟩
    | trans x y z _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1, fun hx => (ih₁.2 hx).trans (ih₂.2 (ih₁.1.mp hx))⟩
  exact (key _ _ (eqvGen_step_of_chordDiagramFrom_eq w w' hw hw' k₀ k₀' hc hc' h)).2
    ⟨hw, k₀, hc⟩

end MarkedWord

end Braid
