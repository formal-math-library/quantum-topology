/-
Reidemeister moves on combinatorial link diagrams do not change the number of components.
-/
import Canon.Lemmas.Diagram.MoveErase
import Canon.Lemmas.Diagram.Iso

/-!
# Reidemeister moves keep the number of components

For the moves on diagram codes of `Canon.Diagram.Reidemeister`: erasing crossings (the strands
being pulled straight, closed strands being counted as components without crossings) and moving a
strand across a triangle do not change `Diagram.PD.numComponentsB`.  Hence a Reidemeister move, a framed
or an oriented one included, keeps the number of components; for sequences of moves see
`Canon.Lemmas.Diagram.OrientedMoves`.  The counting itself is done in
`Canon.Lemmas.Diagram.StrandCount`.

## Main results

* `Diagram.PD.ErasesVia.numComponents_eq`, `Diagram.PD.Erases.numComponents_eq`: erasing the
  crossings of a list without repetitions keeps the number of components.
* `Diagram.PD.numComponents_eq_of_relabel_conj`, `Diagram.PD.FlipsAt.numComponents_eq`: moving a
  strand across a triangle at three different crossings keeps the number of components.
* `Diagram.PD.IsOmega1.numComponents_eq`, `Diagram.PD.IsOmega2.numComponents_eq`,
  `Diagram.PD.IsOmega3.numComponents_eq`, `Diagram.PD.IsFOmega1.numComponents_eq`,
  `Diagram.PD.IsReidemeisterMove.numComponents_eq`, `Diagram.PD.IsOrientedMove.numComponents_eq`:
  the single moves.
-/

open Equiv

namespace Diagram

namespace PD

/-! ### Erasing crossings -/

variable {D' D : PD} {cs : List D'.Crossing}

/-- Erasing the crossings of a list without repetitions does not change the number of components
of the link: the strands through the erased crossings are pulled straight, and each strand that
closes up is counted as a component without crossings. -/
theorem ErasesVia.numComponents_eq {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (hcs : cs.Nodup) (h : D'.ErasesVia cs D f r) : D.numComponentsB = D'.numComponentsB := by
  obtain ⟨hloops, hf, hmem, hedge, -⟩ := h
  exact D'.isStraightening.numComponents_eq hcs hloops hf hmem hedge

/-- Erasing the crossings of a list without repetitions does not change the number of components
of the link. -/
theorem Erases.numComponents_eq (hcs : cs.Nodup) (h : D'.Erases cs D) :
    D.numComponentsB = D'.numComponentsB := by
  obtain ⟨f, r, h⟩ := h
  exact h.numComponents_eq hcs

/-- Adding a curl does not change the number of components. -/
theorem AddsCurl.numComponents_eq {D D' : PD} {positive : Bool} (h : AddsCurl positive D D') :
    D.numComponentsB = D'.numComponentsB := by
  obtain ⟨d, -, -, h⟩ := h
  exact h.numComponents_eq (List.nodup_singleton _)

/-- Pushing one strand over another does not change the number of components. -/
theorem AddsBigon.numComponents_eq {D D' : PD} (h : AddsBigon D D') :
    D.numComponentsB = D'.numComponentsB := by
  obtain ⟨a, b, hab, -, -, -, h⟩ := h
  exact h.numComponents_eq (by simpa using hab)

/-- Adding two curls does not change the number of components. -/
theorem AddsTwoCurls.numComponents_eq {D D' : PD} (h : AddsTwoCurls D D') :
    D.numComponentsB = D'.numComponentsB := by
  obtain ⟨d₁, d₂, hd, -, -, -, -, h⟩ := h
  exact h.numComponents_eq (by simpa using hd)

/-- A first Reidemeister move does not change the number of components. -/
theorem IsOmega1.numComponents_eq {D D' : PD} (h : D.IsOmega1 D') :
    D.numComponentsB = D'.numComponentsB := by
  rcases h with ⟨p, h⟩ | ⟨p, h⟩
  · exact h.numComponents_eq
  · exact h.numComponents_eq.symm

/-- A second Reidemeister move does not change the number of components. -/
theorem IsOmega2.numComponents_eq {D D' : PD} (h : D.IsOmega2 D') :
    D.numComponentsB = D'.numComponentsB := by
  rcases h with h | h
  · exact h.numComponents_eq
  · exact h.numComponents_eq.symm

/-- A framed first Reidemeister move does not change the number of components. -/
theorem IsFOmega1.numComponents_eq {D D' : PD} (h : D.IsFOmega1 D') :
    D.numComponentsB = D'.numComponentsB := by
  rcases h with h | h
  · exact h.numComponents_eq
  · exact h.numComponents_eq.symm

/-! ### Moving a strand across a triangle -/

section Triangle

variable (D : PD)

/-- The exchange of passages at a triangle with corners at three different crossings commutes
with the passage across the crossings. -/
theorem oppPerm_mul_trianglePerm {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) :
    D.oppPerm * D.trianglePerm a b c = D.trianglePerm a b c * D.oppPerm :=
  D.oppPerm_mul_triangle_swaps hab hbc hac

end Triangle

/-- If a relabelling carries the arcs of `D`, carried along by a permutation `ρ` of the darts that
commutes with the passage across the crossings, to the arcs of `D'`, and the two diagrams have the
same number of components without crossings, then they have the same number of components. -/
theorem numComponents_eq_of_relabel_conj {D D' : PD} (ρ : Perm D.Dart)
    (hρ : D.oppPerm * ρ = ρ * D.oppPerm) (hl : D.loops = D'.loops)
    (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (he : ∀ x i, D'.edge (e x, i + r x) =
      (e (ρ (D.edge (ρ.symm (x, i)))).1,
        (ρ (D.edge (ρ.symm (x, i)))).2 + r (ρ (D.edge (ρ.symm (x, i)))).1)) :
    D.numComponentsB = D'.numComponentsB := by
  let σ : D.Dart ≃ D'.Dart :=
    { toFun := fun d => (e d.1, d.2 + r d.1)
      invFun := fun d => (e.symm d.1, d.2 - r (e.symm d.1))
      left_inv := fun d => by simp
      right_inv := fun d => by simp }
  have hσ : ∀ d : D.Dart, σ d = (e d.1, d.2 + r d.1) := fun _ => rfl
  unfold numComponentsB
  rw [hl]
  congr 2
  refine numCycles_eq_of_conj (ρ.trans σ) _ _ fun d => ?_
  change D'.opp (D'.edge (σ (ρ d))) = σ (ρ (D.opp (D.edge d)))
  have h1 : D'.edge (σ (ρ d)) = σ (ρ (D.edge d)) := by
    have h := he (ρ d).1 (ρ d).2
    rwa [Prod.mk.eta, Equiv.symm_apply_apply] at h
  have h2 : ρ (D.opp (D.edge d)) = D.opp (ρ (D.edge d)) :=
    (congrFun (congrArg DFunLike.coe hρ) (D.edge d)).symm
  rw [h1, h2, hσ, hσ]
  simp only [opp]
  exact Prod.ext rfl (by ring)

/-- Moving a strand across a triangle with corners at three different crossings does not change
the number of components. -/
theorem FlipsAt.numComponents_eq {D D' : PD} {a b c : D.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h : D.FlipsAt a b c D') :
    D.numComponentsB = D'.numComponentsB := by
  obtain ⟨hl, e, r, he, -⟩ := h
  exact numComponents_eq_of_relabel_conj _ (D.oppPerm_mul_trianglePerm hab hbc hac) hl e r he

/-- Moving a strand across a crossing does not change the number of components. -/
theorem FlipsTriangle.numComponents_eq {D D' : PD} (h : FlipsTriangle D D') :
    D.numComponentsB = D'.numComponentsB := by
  obtain ⟨a, b, c, hab, hbc, hac, -, -, -, -, h⟩ := h
  exact h.numComponents_eq hab hbc hac

/-- A third Reidemeister move does not change the number of components. -/
theorem IsOmega3.numComponents_eq {D D' : PD} (h : D.IsOmega3 D') :
    D.numComponentsB = D'.numComponentsB := by
  rcases h with h | h
  · exact h.numComponents_eq
  · exact h.numComponents_eq.symm

/-! ### One move -/

/-- A Reidemeister move does not change the number of components. -/
theorem IsReidemeisterMove.numComponents_eq {D D' : PD} (h : D.IsReidemeisterMove D') :
    D.numComponentsB = D'.numComponentsB := by
  rcases h with h | h | h
  · exact h.numComponents_eq
  · exact h.numComponents_eq
  · exact h.numComponents_eq

/-! ### Oriented moves -/

/-- Erasing the crossings of a list without repetitions, with directions carried along, does not
change the number of components. -/
theorem ErasesCarrying.numComponents_eq {dir' : D'.Dart → Bool} {dir : D.Dart → Bool}
    (hcs : cs.Nodup) (h : D'.ErasesCarrying cs D dir' dir) :
    D.numComponentsB = D'.numComponentsB := by
  obtain ⟨f, r, h, -⟩ := h
  exact h.numComponents_eq hcs

/-- A relabelling that carries directions to directions is a relabelling. -/
theorem IsoCarrying.iso {D D' : PD} {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    (h : IsoCarrying D D' dir dir') : D.Iso D' := by
  obtain ⟨hl, e, r, h1, h2, -⟩ := h
  exact ⟨hl, e, r, h1, h2⟩

/-- A strand moved across a triangle with directions carried along is a strand moved across the
triangle. -/
theorem FlipsAtCarrying.flipsAt {D D' : PD} {a b c : D.Dart} {dir : D.Dart → Bool}
    {dir' : D'.Dart → Bool} (h : D.FlipsAtCarrying a b c D' dir dir') : D.FlipsAt a b c D' := by
  obtain ⟨hl, e, r, h1, h2, -⟩ := h
  exact ⟨hl, e, r, h1, h2⟩

/-- An oriented Reidemeister move does not change the number of components. -/
theorem IsOrientedMove.numComponents_eq {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (h : IsOrientedMove τ X Y) :
    X.1.numComponentsB = Y.1.numComponentsB := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨d, -, -, -, h⟩ := h
    exact h.numComponents_eq (List.nodup_singleton _)
  · obtain ⟨⟨a, b, hab, -, -, -, -, -, -, h⟩, -⟩ := h
    exact h.numComponents_eq (by simpa using hab)
  · obtain ⟨a, b, c, hab, hbc, hac, -, -, -, -, -, -, -, -, h⟩ := h
    exact h.flipsAt.numComponents_eq hab hbc hac

end PD

end Diagram
