/-
Heegaard Floer homology is natural for based three-manifolds: the proof.
-/
import Canon.FloerAnalysis.Naturality.Statements
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.VertexExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.Proofs.FromSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.Proofs.HomologySystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops

/-!
# Naturality of Heegaard Floer homology: proof

Any two admissible diagrams of a based three-manifold have a chain map that is a composite of those
of moves, and any two such maps are homotopic.  So the Floer groups form a transitive system on
which diffeomorphisms act.

## Main results

* `FloerAnalysis.heegaard_floer_naturality_proved`: the theorem.
-/

open FurtherProofs.FloerNaturality StatementNotions

open scoped Manifold ContDiff Polynomial DirectSum

namespace FloerAnalysis

/-- **Heegaard Floer homology is natural for based three-manifolds** (Juhász–Thurston–Zemke).

Route: the published proof rests on two theorems: Heegaard Floer homology is a strong Heegaard
invariant, and the map along a path of moves depends on its ends alone.  Any two diagrams are joined
by moves (`exists_isNaturalityMap`).  The first theorem, on one surface, is proved as there.
Functoriality: products of triangle maps are associative (`exists_isAssociator_face`), and those of
top generators are top generators (`IsSide.isTopGenerator_levelMap`), as one sees from isotopies and
handleslides, so changes of circles are isomorphisms that compose
(`isIso_upperHom`, `upperHom_comp`); with the continuation maps they identify all complexes of the
surface (`vertexIso_trans`, `IsSurfaceMap.areHomotopic`).  Continuity: diffeomorphisms isotopic to
the identity act as these identifications (`pairMap_of_isTrivial`).  Commutativity: stabilisations
are homotopy equivalences (`exists_isHomotopyInverse_of_isStabilisationChainMap`) that commute with
changes of circles (`IsPairBend.comp_rightHom`).

Departures: handleswaps are not checked, nor are loops of moves filled by two-parameter families of
gradients, as in the proof of the second theorem.  Instead, the complexes are read here as objects
of pairs of handlebodies with one boundary (`pairModel`, `pairReading`).  Their groups of
automorphisms are residually finite (`residuallyFinite_pairObj`), hence disjoint stabilisations
commute (`BendTheory.commutes_and_birthsAgree`), loops of moves off a parallel copy of a handlebody
are trivial (`ComplexReading.isSimpleOffLower`), and so are all loops, by comparison with surfaces
in general position (`isSimpleOff_of_parallels`).  On a manifold with a diagram of genus zero the
maps are unique by `areHomotopic_of_exists_genus_eq_zero`.  Diagrams pass through the basepoint, so
no tangent plane is chosen there.  That diffeomorphisms act, whatever the diagram, is
`naturality_of_isJoinedSystem`. -/
theorem heegaard_floer_naturality_proved (f : HeegaardFloer.Flavour) :
    ∃ (Φ : ∀ (X : BasedThreeManifold) (s : X.SpinClass) (n k : FloerVertex X f s),
          n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup)
      (T : ∀ {X Y : BasedThreeManifold}, BasedDiffeomorphism X Y →
          ((⨁ s : X.SpinClass, compatibleFamilies (Φ X s)) ≃ₗ[(ZMod 2)[X]]
            ⨁ s : Y.SpinClass, compatibleFamilies (Φ Y s))),
      (∀ (X : BasedThreeManifold) (s : X.SpinClass),
        Nonempty (FloerVertex X f s) ∧
        (∀ n k : FloerVertex X f s,
          Relation.ReflTransGen (fun a b => ∃ M, IsMoveMaps a b M) n k ∧
          ∀ M, IsMoveMaps n k M → M = {(Φ X s n k).toLinearMap}) ∧
        IsTransitiveSystem (Φ X s) ∧
        ∀ n, Function.Bijective fun x : compatibleFamilies (Φ X s) => x.1 n) ∧
      (∀ (X Y : BasedThreeManifold) (d : BasedDiffeomorphism X Y) (s : X.SpinClass),
        (∃! t : Y.SpinClass, d.PushesForward s t) ∧
        ∀ t : Y.SpinClass, d.PushesForward s t → ∀ n : FloerVertex X f s,
          (∀ D h, IsImageDiagram d.toDiffeomorph n.diagram D h → D.IsAdmissibleFor f t) ∧
          (∃ k : FloerVertex Y f t, n.IsImage d k) ∧
          ∀ k : FloerVertex Y f t, n.IsImage d k →
            (∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup,
              IsTautologicalMap d f s t n.diagram n.path k.diagram k.path m.toLinearMap) ∧
            ∀ m, IsTautologicalMap d f s t n.diagram n.path k.diagram k.path m →
              ∀ x, (T d x t).1 k = m ((x s).1 n)) ∧
      (∀ (X : BasedThreeManifold) (d : BasedDiffeomorphism X X), (∀ p, d p = p) →
        T d = LinearEquiv.refl _ _) ∧
      (∀ (X Y Z : BasedThreeManifold) (d : BasedDiffeomorphism X Y)
          (e : BasedDiffeomorphism Y Z) (c : BasedDiffeomorphism X Z),
        (∀ p, c p = e (d p)) → T c = (T d).trans (T e)) ∧
      (∀ (X Y : BasedThreeManifold) (d e : BasedDiffeomorphism X Y), d.AreIsotopic e → T d = T e) ∧
      ∀ X : BasedThreeManifold,
        ∃ (A : Representation (ZMod 2)[X] (Surface.Mod X.orientation {X.basepoint})
            (⨁ s : X.SpinClass, compatibleFamilies (Φ X s)))
          (S : X.SpinClass → Subgroup (Surface.Mod X.orientation {X.basepoint}))
          (B : ∀ s, Representation (ZMod 2)[X] (S s) (compatibleFamilies (Φ X s))),
          ∀ (g : Surface.diffeoGroup X.orientation {X.basepoint}) (d : BasedDiffeomorphism X X),
            (∀ p, d p = g.1 p) → A (QuotientGroup.mk g) = T d ∧
              ∀ s, (QuotientGroup.mk g ∈ S s ↔ d.PushesForward s s) ∧
                ∀ hg x, T d x s = B s ⟨QuotientGroup.mk g, hg⟩ (x s) :=
  naturality_of_isJoinedSystem f fun X s =>
    have := nonempty_floerVertex X f s FloerTheory.GenericPaths.nonempty_genericPaths
    exists_isJoinedSystem (hasNaturalityMaps s).exists_map (hasNaturalityMaps s).areHomotopic

end FloerAnalysis
