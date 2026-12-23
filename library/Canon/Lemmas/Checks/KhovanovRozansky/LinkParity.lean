/-
The complex of a link diagram has homology in one parity only, for every diagram and every `n`.
-/
import Canon.Diagram.SeifertCircles
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.Vogel.BraidForm
import Canon.Lemmas.Diagram.Vogel.Reduction
import Canon.Lemmas.KhovanovRozansky.LinkHomologyMoves
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Parity
import Canon.Lemmas.Tangle.LinkCodeMoves

/-!
# The single parity of the link homology

For every `n` the complex of an oriented link diagram has homology in one parity only, that of
the number of its Seifert circles, which is the number of components plus the number of
crossings.  Vogel's moves join the diagram to the closure diagram of a braid word on as many
strands, where this is known.  So the link homology, the sum over both parities, is the homology
in that parity.

## Main results

* `Checks.KhovanovRozansky.subsingleton_homology_linkComplex`: the other parity has no homology.
* `Checks.KhovanovRozansky.nonempty_linkHomology_linearEquiv`: the link homology is the homology
  in the parity of the number of Seifert circles.
* `Checks.KhovanovRozansky.natCast_numSeifertCircles`: this parity in terms of the numbers of
  components and crossings.
-/

open Diagram Diagram.PD KhovanovRozansky

namespace Checks.KhovanovRozansky

/-- Vogel's moves join an oriented diagram, through diagrams of the plane, to a diagram without
defects with as many Seifert circles and a number of crossings of the same parity. -/
theorem exists_planarChain_not_hasDefect (X : Σ D : PD, D.Orientation) :
    ∃ Y : Σ D : PD, D.Orientation, PlanarChain X Y ∧ ¬ Y.1.HasDefect Y.2 ∧
      Y.1.numSeifertCircles Y.2 = X.1.numSeifertCircles X.2 ∧
      (Y.1.numCrossings : ZMod 2) = X.1.numCrossings := by
  obtain ⟨Y, hXY, hY, hc⟩ := exists_vogel_chain X
  have key : ∀ Z, Relation.ReflTransGen IsVogelStep X Z →
      PlanarChain X Z ∧ (Z.1.numCrossings : ZMod 2) = X.1.numCrossings := by
    intro Z hZ
    induction hZ with
    | refl => exact ⟨PlanarChain.refl X, rfl⟩
    | @tail A C _ hstep ih =>
      obtain ⟨x, e, ov, hd, rfl⟩ := hstep
      obtain ⟨p, f, hadd⟩ := exists_addsOrientedBigon_insertBigon (D := A.1) (x := x)
        (y := A.1.edge e) (ov := ov) (hxy := hd.ne_edge) (hface := hd.face_eq) A.2
      refine ⟨ih.1.trans (PlanarChain.of_move (τ := Sum.inr (Sum.inl (p, f))) A.1.isPlanar
        (PD.isPlanar _) (Or.inl ⟨hadd, sameGenus _ _⟩)), ?_⟩
      show ((A.1.numCrossings + 2 : ℕ) : ZMod 2) = _
      rw [Nat.cast_add, ← ih.2]
      exact add_zero _
  exact ⟨Y, (key Y hXY).1, hY, hc, (key Y hXY).2⟩

/-- Vogel's moves join an oriented diagram, through diagrams of the plane, to the closure diagram
of a braid word on as many strands as the diagram has Seifert circles.  The number of letters has
the parity of the number of crossings. -/
theorem exists_planarChain_closureDiagram (D : PD) (o : D.Orientation) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)), m = D.numSeifertCircles o ∧
      (w.length : ZMod 2) = D.numCrossings ∧
      PlanarChain ⟨D, o⟩ ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ := by
  obtain ⟨Y, hDY, hY, hc, hcr⟩ := exists_planarChain_not_hasDefect ⟨D, o⟩
  obtain ⟨w, hw⟩ := exists_isoCarrying_closureDiagram_of_not_hasDefect hY
  refine ⟨_, w, hc, ?_, hDY.trans (PlanarChain.of_isoCarrying Y.1.isPlanar (PD.isPlanar _) hw)⟩
  obtain ⟨-, e, -⟩ := hw
  rw [← hcr, Fin.equiv_iff_eq.1 ⟨e⟩]
  rfl

variable (n : ℕ) (D : PD) (o : D.Orientation)

/-- **The single parity.**  For every `n` the complex of an oriented link diagram has homology
only in the parity of the number of its Seifert circles. -/
theorem subsingleton_homology_linkComplex {ε : ZMod 2} (hε : ε ≠ (D.numSeifertCircles o : ZMod 2))
    (i j : ℤ) : Subsingleton ((linkComplex n D o ε j).homology i) := by
  obtain ⟨m, w, hm, hw, hchain⟩ := exists_planarChain_closureDiagram D o
  have hcr : ((Braid.closureDiagram w).numCrossings : ZMod 2) = D.numCrossings := hw
  obtain ⟨φ⟩ := nonempty_homology_linkComplex_linearEquiv_of_eqvGen n o
    (Braid.closureOrientation w) (hchain.eqvGen_isCodeMove (linkOrientation D o).toRaw
      (linkOrientation _ (Braid.closureOrientation w)).toRaw (fun _ => rfl) fun _ => rfl) ε ε
    (by rw [hcr, CharTwo.add_self_eq_zero, add_zero]) i j
  have := Rasmussen.subsingleton_homology_linkComplex_closureDiagram n w ε
    (fun h => hε (h.trans (congrArg Nat.cast hm))) i j
  exact φ.toEquiv.subsingleton

/-- For every `n` the link homology of an oriented diagram, the sum over both parities, is the
homology of its complex in the parity of the number of Seifert circles. -/
theorem nonempty_linkHomology_linearEquiv (i j : ℤ) :
    Nonempty (linkHomology n D o i j ≃ₗ[ℚ]
      (linkComplex n D o (D.numSeifertCircles o : ZMod 2) j).homology i) := by
  have hv := fun ε hε => subsingleton_homology_linkComplex n D o (ε := ε) hε i j
  generalize (D.numSeifertCircles o : ZMod 2) = c at hv ⊢
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
  · have := hv 1 (by decide)
    let := uniqueOfSubsingleton (0 : (linkComplex n D o 1 j).homology i)
    exact ⟨LinearEquiv.prodUnique⟩
  · have := hv 0 (by decide)
    let := uniqueOfSubsingleton (0 : (linkComplex n D o 0 j).homology i)
    exact ⟨LinearEquiv.uniqueProd⟩

/-- The parity of the homology is that of the components plus the crossings. -/
theorem natCast_numSeifertCircles :
    (D.numSeifertCircles o : ZMod 2) = (D.numComponentsB : ZMod 2) + (D.numCrossings : ZMod 2) := by
  have h : ((D.numSeifertCircles o + D.numCrossings : ℕ) : ZMod 2) = (D.numComponentsB : ℕ) :=
    (ZMod.natCast_eq_natCast_iff' _ _ 2).2 (D.numCircles_seifert_parity o)
  rw [← h, Nat.cast_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Checks.KhovanovRozansky
