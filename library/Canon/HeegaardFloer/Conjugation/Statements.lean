/-
Statement: the conjugation map of the minus complex is well defined up to homotopy, an involution.
-/
import Canon.StatementNotions.ChainNaturality

/-!
# The conjugation involution on `CF⁻`

For a self-conjugate `Spin^c` structure the conjugation maps at the vertices of the system of
Floer complexes form one class of endomorphisms up to homotopy, whose square is the identity.

## Main statement

* `FloerAnalysis.conjugationMap_wellDefined`.
-/

open scoped Manifold ContDiff

open HeegaardFloer StatementNotions

namespace FloerAnalysis

/-- **The conjugation involution on `CF⁻` is well defined up to homotopy and squares to the
identity.** For all based
three-manifolds `(Y, w)`, the minus flavour and all `s` equal to their conjugates: every embedded diagram at `w` that is
weakly admissible for `s` carries a generic path, the pairs so formed have complexes, any two are
joined by a composite of the chain maps of moves whose homotopy class depends on them alone, and
each has a conjugate pair, every one with `η` an isomorphism of complexes; (i) at each pair a
conjugation map `ι` exists and any two are homotopic; (ii) composites along moves commute with the
conjugation maps up to homotopy; (iii) `ι ∘ ι` is homotopic to the identity.

Catalogue: qt-thm-w-the-conjugation-involution-on-cf-is-well-defined
First proved or stated (we believe): Hendricks, Manolescu (2015), Involutive Heegaard Floer homology.
See more: hendricks-manolescu-involutive-heegaard-floer p.12
Convention: generic paths are as for naturality; for s equal to its conjugate c₁(s) is torsion, so weak admissibility gives the strong one that the minus flavour needs, a clause stated; over F₂, homotopies F₂[U]-linear, of no stated degree. -/
theorem conjugationMap_wellDefined (f : Flavour) (hf : f.levels = Set.Iio 0) :
    ∀ (X : BasedThreeManifold) (s : X.SpinClass), SmoothEulerStructure.conj s = s →
        (Nonempty (FloerVertex X f s) ∧
          ∀ D : AnalyticDiagram X.orientation, D.inclusion D.basepoint = X.basepoint →
            IsWeaklyAdmissible X.orientation D.lowerBody D.upperBody
              (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
              (D.inclusion D.basepoint) s →
              ∃ n : FloerVertex X f s, n.diagram = D) ∧
        (∀ n : FloerVertex X f s,
          n.chainDifferential * n.chainDifferential = 0 ∧
          n.chainU * n.chainDifferential = n.chainDifferential * n.chainU ∧
          (∃ (n' : FloerVertex X f s)
            (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h) ∧
          ∀ (n' : FloerVertex X f s)
            (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h →
              IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential
                (n.conjugationIso n' h) ∧
              Function.Bijective (n.conjugationIso n' h)) ∧
        (∀ n n' : FloerVertex X f s,
          (∃ Φ, IsNaturalityMap n n' Φ ∧ ∃ Ψ, n.IsHomotopyInverse n' Φ Ψ) ∧
          ∀ Φ Φ', IsNaturalityMap n n' Φ →
            IsNaturalityMap n n' Φ' → n.AreHomotopic n' Φ Φ') ∧
        (∀ n : FloerVertex X f s,
          (∃ ι, IsConjugationInvolution n n ι) ∧
          ∀ ι ι', IsConjugationInvolution n n ι → IsConjugationInvolution n n ι' →
            n.AreHomotopic n ι ι') ∧
        (∀ (n n' : FloerVertex X f s) (ι : n.Chains →ₗ[ZMod 2] n.Chains)
          (ι' : n'.Chains →ₗ[ZMod 2] n'.Chains) (Φ : n.Chains →ₗ[ZMod 2] n'.Chains),
          IsConjugationInvolution n n ι → IsConjugationInvolution n' n' ι' →
            IsNaturalityMap n n' Φ → n.AreHomotopic n' (Φ ∘ₗ ι) (ι' ∘ₗ Φ)) ∧
        ∀ (n : FloerVertex X f s) (ι : n.Chains →ₗ[ZMod 2] n.Chains),
          IsConjugationInvolution n n ι → n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id :=
  sorry

end FloerAnalysis
