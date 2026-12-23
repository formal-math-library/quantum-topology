/-
Plamenevskaya's class is an invariant of transverse links: proof.
-/
import Canon.Khovanov.TransverseInvariance.Proofs.Composites
import Canon.Khovanov.TransverseInvariance.Statements
import Canon.Knot.Transverse.Proofs
import Canon.Lemmas.Knot.Transverse.TransverseIsotopy

/-!
# Transverse invariance of Plamenevskaya's class: proof

Positive Markov moves are realised by planar isotopies and transverse Reidemeister moves, whose
isomorphisms carry the class to plus or minus the class; the transverse Markov theorem turns a
transverse isotopy into such moves.

## Main results

* `KhovanovB.cycleClass_plamenevskayaChain_transverse_invariant_proved`: the statement.
-/

open scoped Manifold

namespace KhovanovB

/-- Plamenevskaya's class is a transverse link invariant.

Route: `ψ` is a cycle (`KhovanovB.plamenevskayaChain_mem_shiftedCycles`); positive Markov moves give
Khovanov's isomorphisms of the Reidemeister moves (`KhovanovB.exists_isTransverseInvarianceMap`),
and these carry `ψ` to `±ψ` (`KhovanovB.IsTransverseInvarianceMap.apply_plamenevskayaChain`),
together `KhovanovB.plamenevskayaChain_invariant_of_positiveMarkovEquiv`; the moves come from the
transverse Markov theorem (`Knot.Link.transverselyIsotopic_iff_positiveMarkovEquiv_proved`).
Departure: Jacobsson's theorem on the maps of cobordisms is not used, as the isomorphisms are taken
along the moves. -/
theorem cycleClass_plamenevskayaChain_transverse_invariant_proved {n m : ℕ} (_hn : 1 ≤ n)
    (_hm : 1 ≤ m) (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (m - 1) × Bool)) :
    (Braid.PositiveMarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
        ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w')⟩ →
      (∃ Φ, IsTransverseInvarianceMap w w' Φ) ∧
        ∃ (j : ℤ) (h : plamenevskayaChain ℤ w ∈
            shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j)
          (h' : plamenevskayaChain ℤ w' ∈
            shiftedCycles ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j),
          j = (Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n ∧
          j = (Braid.closureDiagram w').writhe (Braid.closureOrientation w') - m ∧
          ∀ Φ, IsTransverseInvarianceMap w w' Φ →
            Φ 0 j (cycleClass ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j
                ⟨_, h⟩) =
                cycleClass ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j ⟨_, h'⟩ ∨
              Φ 0 j (cycleClass ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j
                ⟨_, h⟩) =
                -cycleClass ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j
                  ⟨_, h'⟩) ∧
    (∀ (k k' : ℕ) (X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
        (X' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'),
      X.IsTransverse → X'.IsTransverse →
      X.RepresentsBraid (Braid.BraidGroup.mk n (FreeGroup.mk w)) →
      X'.RepresentsBraid (Braid.BraidGroup.mk m (FreeGroup.mk w')) →
        ((∃ e : k = k', (e ▸ X).TransverselyIsotopic X') ↔
          Braid.PositiveMarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
            ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w')⟩)) ∧
    ∀ (k : ℕ) (L L' X X' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      L.IsTransverse → L'.IsTransverse → X.IsTransverse → X'.IsTransverse →
      X.RepresentsBraid (Braid.BraidGroup.mk n (FreeGroup.mk w)) →
      X'.RepresentsBraid (Braid.BraidGroup.mk m (FreeGroup.mk w')) →
      L.TransverselyIsotopic L' → L.TransverselyIsotopic X → L'.TransverselyIsotopic X' →
        (∃ Φ, IsTransverseInvarianceMap w w' Φ) ∧
          ∀ Φ, IsTransverseInvarianceMap w w' Φ →
            ∀ (j : ℤ) (h : plamenevskayaChain ℤ w ∈
                shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j)
              (h' : plamenevskayaChain ℤ w' ∈
                shiftedCycles ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j),
              Φ 0 j (cycleClass ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j
                  ⟨_, h⟩) =
                  cycleClass ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j
                    ⟨_, h'⟩ ∨
                Φ 0 j (cycleClass ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j
                  ⟨_, h⟩) =
                  -cycleClass ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j
                    ⟨_, h'⟩ := by
  refine ⟨plamenevskayaChain_invariant_of_positiveMarkovEquiv, fun k k' X X' hX hX' hβ hβ' =>
    Knot.Link.transverselyIsotopic_iff_positiveMarkovEquiv_proved _ _ X X' hX hX' hβ hβ',
    fun k L L' X X' _ _ hX hX' hβ hβ' hLL' hLX hL'X' => ⟨?_, fun Φ hΦ j h h' =>
      hΦ.apply_plamenevskayaChain h h'⟩⟩
  exact exists_isTransverseInvarianceMap
    ((Knot.Link.transverselyIsotopic_iff_positiveMarkovEquiv_proved _ _ X X' hX hX' hβ hβ').1
      ⟨rfl, (hLX.symm.trans hLL').trans hL'X'⟩)

end KhovanovB
