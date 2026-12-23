/-
Plamenevskaya's class is an invariant of transverse links: statement.
-/
import Canon.Braid.Basic
import Canon.Braid.PositiveStabilisation
import Canon.Khovanov.Plamenevskaya
import Canon.Khovanov.TransverseInvariance
import Canon.Knot.Transverse
import Canon.Knot.Transverse.BraidAxis

/-!
# Transverse invariance of Plamenevskaya's class

The class of `ψ̃` is carried up to sign by the invariance isomorphisms of positive Markov moves,
so up to sign and these isomorphisms it depends only on the transverse link.
-/

open scoped Manifold

namespace KhovanovB

/-- **Plamenevskaya's class is a transverse link invariant.**  Let `n, m ≥ 1` and let `w`, `w'`
be words for braids `β ∈ Bₙ`, `β' ∈ Bₘ`.

(1) If `β'` comes from `β` by conjugations, positive stabilisations and positive destabilisations
then some composite `Φ` of Khovanov's invariance isomorphisms of transverse moves leads from the
closure diagram of `w` to that of `w'` — so the sequence of Markov moves, changes of word
included, is realised by such moves — the two bidegrees `(0, writhe - strands)` agree, and every
such composite carries the class `ψ(β)` in this bidegree to `±ψ(β')`.

(2) Transverse closed braids representing `β` and `β'` have transversely isotopic closures
exactly when `β'` comes from `β` by such a sequence (the transverse Markov theorem).

(3) Hence, if `L` and `L'` are transversely isotopic transverse links that are transversely
isotopic to closed braids representing `β` and `β'`, then there is such a `Φ`, and every such
`Φ` carries `ψ(β)` to `±ψ(β')`.

Catalogue: qt-thm-w-plamenevskaya-s-class-is-a-transverse-link-invar
Convention: transverse links are read in `ℝ³` with `ker (dz + x dy - y dx)`; links are isotopic only if they have equally many components.
First proved or stated (we believe): Plamenevskaya (2006), Transverse knots and Khovanov homology; Orevkov, Shevchishin (2003), Markov theorem for transversal links (transverse Markov theorem); Wrinkle (2002), The Markov theorem for transverse knots (transverse Markov theorem). -/
theorem cycleClass_plamenevskayaChain_transverse_invariant {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (m - 1) × Bool)) :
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
                    ⟨_, h'⟩ :=
  sorry

end KhovanovB
