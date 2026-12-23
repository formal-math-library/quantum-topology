/-
Statement: Heegaard Floer homology is natural for based three-manifolds.
-/
import Canon.StatementNotions.MoveMaps
import Canon.Surface.MappingClassGroup
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RepresentationTheory.Basic

/-!
# Naturality of Heegaard Floer homology

The Floer groups of the admissible embedded diagrams of a based three-manifold form a transitive
system, and diffeomorphisms of based manifolds act on these systems functorially.
-/

open StatementNotions

open scoped Manifold ContDiff Polynomial DirectSum

namespace FloerAnalysis

/-- **Naturality of Heegaard Floer homology for based three-manifolds.** For each flavour there are
isomorphisms `Φ` between the Floer groups of the admissible embedded diagrams of a based manifold
`(Y, w)`, for every `Spin^c` structure `s`, and isomorphisms `T d = d_*` for the diffeomorphisms `d`
of based manifolds, with the following properties.

(1) Admissible embedded diagrams exist, and any two are joined by a finite chain of moves.  Every
move has exactly one map, the isomorphism `Φ`, so `Φ` is the composite along every chain.  The
groups form a transitive system, its module of compatible families is `HF^∘(Y, w, s)`, and each
projection of this module is an isomorphism.

(2) A diffeomorphism `d` of based manifolds carries admissible diagrams to admissible ones, and its
tautological isomorphisms assemble to `d_* : HF^∘(Y, w, s) ≅ HF^∘(Y', w', d_* s)`, the same from
every diagram: every tautological map from a diagram `H` to its image `d(H)` takes the class of `x`
at `H` to that of `d_* x` at `d(H)`.  `T d` is the sum of these isomorphisms over `s`.  Further
`id_* = id`, `(e ∘ d)_* = e_* ∘ d_*`, and isotopic diffeomorphisms have equal maps.  So the based
mapping class group acts on the sum over `s`, and the stabiliser of `s` on the summand.

Catalogue: qt-thm-w-naturality-of-heegaard-floer-homology-for-based
First proved or stated (we believe): Juhász, Thurston (2012), Naturality and mapping class groups in Heegaard Floer homology (first version, crediting Ozsváth's handleswap invariance); Juhász, Thurston, Zemke (2021), Naturality and mapping class groups in Heegaard Floer homology.
See more: jtz-naturality-mapping-class p.6
Convention: over F₂; hat has `U = 0`; `Spin^c` structures are homology classes of vector fields; diagrams carry generic paths, changes of data are moves; isotopies get triangle maps (p.100), those without admissible triple are chains; stabilisation maps need strong admissibility (Ozsváth–Szabó), else chains. -/
theorem heegaard_floer_naturality (f : HeegaardFloer.Flavour) :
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
  sorry

end FloerAnalysis
