import Canon.DerivedGeometry.IndCoherentSheaves
import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityCat.TStructure
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The theorem on ind-coherent sheaves of a derived scheme
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Prestack

/-- Let `Z` be a quasi-compact separated derived scheme almost of finite type over a field `k` of
characteristic zero.  There are an Ind-completion `j : Coh(Z) ⟶ IndCoh(Z)` and a colimit-preserving
extension `Ψ : IndCoh(Z) ⟶ QCoh(Z)` of the inclusion of `Coh(Z)`, and for any such: the compact
objects of `IndCoh(Z)` are the objects of `Coh(Z)`; the objects that `Ψ` sends to connective ones
are the connective part of a t-structure, for which `Ψ` is t-exact, whose coconnective part is
closed under filtered colimits, and for which `Ψ` is an equivalence on the objects of
cohomological degrees at least `n`, for every integer `n`; and `Ψ` is an equivalence exactly when
`Z` is classical with smooth underlying scheme.

Catalogue: qt-thm-w-gl-ind-coherent-sheaves-on-schemes
First proved or stated (we believe): Krause (2005), The stable derived category of a noetherian scheme; Gaitsgory (2013), Ind-coherent sheaves.
See more: gaitsgory-rozenblyum-vol1 p.219 ; gaitsgory-rozenblyum-vol1 p.218
Convention: Z is smooth when its underlying classical scheme is smooth over k; coconnective objects are the right orthogonal of the connective ones; degrees are cohomological. -/
theorem indCoherentSheaves_tStructure {k : Type u} [Field k] [CharZero k] (Z : Prestack k)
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
  sorry

end DerivedGeometry.Prestack
