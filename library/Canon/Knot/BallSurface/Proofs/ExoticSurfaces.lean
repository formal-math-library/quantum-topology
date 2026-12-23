/-
Proof that Khovanov maps obstruct smooth isotopy of surfaces in the ball.
-/
import Canon.Knot.BallSurface.Statements
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.OntoTwisted
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.StackedPair
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.DiscSeparation
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwistedFamily
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwoDiscs

/-!
# Exotic surfaces of every genus

Infinitely many knots with trivial symmetry group are joined to the knot of Hayden and Sundberg by
a cobordism of a given genus that is onto, up to multiples, on Khovanov homology.  Continued by the
two discs of that knot, the cobordism gives two surfaces in the ball that are topologically but not
smoothly isotopic.

## Main results

* `Knot.exists_exotic_ballSurfaces_of_genus_proved`.
-/

noncomputable section

open CategoryTheory BarNatan Knot.HaydenSundberg
open FurtherProofs.HaydenSundberg FurtherProofs.ExoticSurfaces
open scoped Manifold

attribute [local instance 1100] chartedSpaceSelf

namespace Knot

/-- **Khovanov maps obstruct smooth isotopy of surfaces in the ball.**

Route: departures from the source, then the lemma used for each result it cites. The knots are not
its examples: one knot is twisted along four rings, with `g` turns at the first two together. The
surfaces contain its two discs, but the rest of them is a saddle to the knot of the discs beside a
torus knot, and a surface of genus `g` bounded by the torus knot. No special cycle is followed
through this rest, and the theorem of Levine and Zemke on ribbon concordances is not used: the rest
reaches a multiple of every cycle of the knot of the discs
(`FurtherProofs.ExoticSurfaces.exists_isRationallyOnto_twisted`), so it keeps apart what the discs
tell apart (`FurtherProofs.ExoticSurfaces.homologyMap_ne_of_stack`). The maps of the two discs are
told apart as in the source, by a cycle that one of them carries to zero:
`FurtherProofs.HaydenSundberg.exists_cobordisms_of_isDiscPair`. In place of the source's criterion
for cycles its boundary is computed
(`FurtherProofs.HaydenSundberg.khovanovDifferential_discCycle`), and so are its images under the
saddles of the two discs (`FurtherProofs.HaydenSundberg.isLastingCycle_saddleChains_discCycle`,
`FurtherProofs.HaydenSundberg.saddleChains_discCycle_eq_zero`). Their topological isotopy is
`FurtherProofs.HaydenSundberg.topologicallyIsotopicRelBoundary_of_isBandDisc`, not from the
fundamental groups and the theorem of Conway and Powell but from two compressions of one sheet and a
flat Whitney move (`FurtherProofs.HaydenSundberg.Plumbing.exists_homeomorph_separation`). Trivial
symmetry groups, which the source verifies by computer, and infinitely many types:
`FurtherProofs.HaydenSundberg.exists_twists`, for large numbers of turns. Invariance of the maps
under smooth isotopy (Jacobsson; Morrison, Walker and Wedrich), also if the isotopy moves a knot
with trivial symmetry group, is
`FurtherProofs.HaydenSundberg.not_smoothlyIsotopic_of_homologyMap`. -/
theorem exists_exotic_ballSurfaces_of_genus_proved (g : ℕ) :
    ∃ L : ℕ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Pairwise (fun a b => ¬ (L a).toSphere.UnorientedEquivalent (L b).toSphere) ∧
      ∀ k, HasTrivialSymmetryGroup (L k).toSphere ∧
        ∃ (E : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (C C' : LinkCobordism (L k) E),
          IsProperBallSurface (L k).toSphere C.orientedBallSurface.1 g ∧
          IsProperBallSurface (L k).toSphere C'.orientedBallSurface.1 g ∧
          TopologicallyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
          ¬ SmoothlyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
          ¬ SmoothlyIsotopicInBall C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
          Nonempty (ClarkMorrisonWalker.DiagramChoice (L k)) ∧
          Nonempty (ClarkMorrisonWalker.DiagramChoice E) ∧
          ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
            (D : ClarkMorrisonWalker.DiagramChoice (L k))
            (D₀ : ClarkMorrisonWalker.DiagramChoice E),
            (∃ m, ClarkMorrisonWalker.IsPresentedBy D D₀ C m) ∧
            (∃ m', ClarkMorrisonWalker.IsPresentedBy D D₀ C' m') ∧
            ∀ m m', ClarkMorrisonWalker.IsPresentedBy D D₀ C m →
              ClarkMorrisonWalker.IsPresentedBy D D₀ C' m' →
              (∃ i : ℤ,
                m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
                  m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
              ∃ i : ℤ,
                m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
                -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := by
  obtain ⟨t, ht, hne, hsym⟩ := exists_twists g
  obtain ⟨K, B, B', hB⟩ := FurtherProofs.DiscPair.exists_isDiscPair
  obtain ⟨J, E, D, D', rfl, rfl, hD, hD', ⟨P, comp, par, hm, hJ⟩, hsep⟩ :=
    exists_cobordisms_of_isDiscPair hB
  obtain ⟨F, -, h0, h1⟩ := hB
  obtain ⟨Q⟩ := ClarkMorrisonWalker.nonempty_diagramChoice J
  refine ⟨fun k => twistedLink isTwistSites_ringSite disjoint_ringedKnot (t k), hne,
    fun k => ⟨hsym k, ?_⟩⟩
  obtain ⟨W, hbot, hχ, hW⟩ := exists_isRationallyOnto_twisted (ht k) hm hJ
  refine exists_exotic_pair_of_stack (hsym k) W hbot hχ hD hD'
    (topologicallyIsotopicRelBoundary_of_isBandDisc h0 h1) fun so P P₀ m m' hm hm' => ?_
  obtain ⟨μ, hμ⟩ := Q.exists_presentingMovie P₀ D
  obtain ⟨μ', hμ'⟩ := Q.exists_presentingMovie P₀ D'
  obtain ⟨W', hWW', honto⟩ := hW so P Q
  exact homologyMap_ne_of_stack hWW' honto hμ hμ' (hsep so Q P₀ μ μ' hμ hμ') hm hm'

end Knot

end
