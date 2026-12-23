import Canon.DerivedGeometry.IndCoherentSheaves.Statements
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.FromCover
import Canon.Lemmas.DerivedGeometry.QuasiCompactScheme.Proofs.SeparatedDiagonal

/-!
# Ind-coherent sheaves on schemes

The quasi-coherent sheaves on a scheme almost of finite type over a field of characteristic zero
carry a t-structure, and ind-coherent sheaves are the Ind-completion of the coherent ones, with
the t-structure pulled back along the extension of their inclusion.

## Main results

* `DerivedGeometry.Prestack.indCoherentSheaves_tStructure_proved`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Prestack

/-- **Ind-coherent sheaves on schemes.**

Route: the Ind-completion and its functor to quasi-coherent sheaves (1.1.2) are
`exists_indCoherentSheaves_extension`; compact generation of quasi-coherent sheaves is
`exists_compact_generators_qcoh_of_charts`, by gluing along an affine cover rather than by
Thomason–Trobaugh; the t-structure on an Ind-completion (Lemma 1.2.4) is
`InfinityCat.indCompletion_tStructure`, fed by homology at the charts; coherent sheaves generate
bounded below ones (Lemma 1.2.5) by `exists_coherent_element`; the compact objects (Corollary 1.2.8)
are `isCardinalCompact_iff_exists_coherent`; the criterion for an equivalence (Lemma 1.1.3, Remark
1.1.4) is `isCardinalCompact_of_isClassical_of_smooth` and
`isClassical_and_exists_smooth_of_compact`, the converse by extending cyclic modules from charts
rather than by citation.  The affine diagonal of a separated scheme is
`IsSchemeAlmostFiniteType.hasAffineDiagonal`. -/
theorem indCoherentSheaves_tStructure_proved {k : Type u} [Field k] [CharZero k] (Z : Prestack k)
    (hZ : IsSchemeAlmostFiniteType Z) :
    (∃ (j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}))
        (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})),
        InfinityCat.IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          InfinityCat.AreEquivalentFunctors (j ≫ Ψ) (coherentSheavesIncl Z)) ∧
    ∀ (j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}))
      (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})),
      InfinityCat.IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
      InfinityCat.AreEquivalentFunctors (j ≫ Ψ) (coherentSheavesIncl Z) →
      let P := {x | Ψ.app (op ⦋0⦌) x ∈ connectiveSheaves Z}
      let Q := InfinityCat.rightOrthogonal (indCoherentSheaves Z : SSet.{u + 1}) P
      let Q' := InfinityCat.rightOrthogonal (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z)
      (∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
        ∃ a, Nonempty (SSet.hoObj (j.app (op ⦋0⦌) a) ≅ SSet.hoObj x)) ∧
      InfinityCat.IsTStructure (indCoherentSheaves Z : SSet.{u + 1}) P Q ∧
      InfinityCat.IsTExact Ψ P Q (connectiveSheaves Z) Q' ∧
      InfinityCat.IsClosedUnderFilteredColimits.{u} (indCoherentSheaves Z : SSet.{u + 1}) Q ∧
      (∀ n : ℤ, InfinityCat.IsEquivalenceBetween Ψ
        (InfinityCat.coconnectiveUpTo (indCoherentSheaves Z : SSet.{u + 1}) Q (-n))
        (InfinityCat.coconnectiveUpTo (QCoh Z : SSet.{u + 1}) Q' (-n))) ∧
      (InfinityCat.IsEquivalence Ψ ↔ IsClassical Z ∧
        ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
          (e : (classicalPoints Z.obj).left ⟶
            nerve ((AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements),
            IsUnderlyingScheme Z.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom) :=
  indCoherentSheaves_tStructure_of_hasAffineDiagonal hZ hZ.hasAffineDiagonal

end DerivedGeometry.Prestack
