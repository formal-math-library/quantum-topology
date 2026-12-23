/-
Minimal collections of decorated curves and their uniqueness.
-/
import Canon.BorderedFloer.CurveInvariant.Witnesses.Reduction
import Canon.Lemmas.FloerLinks.ImmersedCurve.UniquenessReading

/-!
# Minimal collections of decorated curves

Several collections of decorated curves give one type D structure: two components on one curve may
be joined, and a multiple of a curve may be unwound.  Minimal collections remove this ambiguity.
Each collection of pulled tight curves is equivalent to a minimal one, and equivalent minimal
collections consist of the same curves with isomorphic local systems.

## Main results

* `BorderedFloer.DecoratedCurve.isEquivalent_iff_exists_isIsomorphic`
* `BorderedFloer.exists_isReducedCollection_and_unique`
-/

namespace BorderedFloer

open Supplements

/-- **Equivalence of minimal collections.**  Two reduced collections of pulled tight curves are
equivalent exactly when their components correspond so that the curves of partners are regularly
homotopic, one of them possibly reversed, and their local systems are isomorphic. -/
theorem DecoratedCurve.isEquivalent_iff_exists_isIsomorphic {r r' : ℕ}
    {C : Fin r → DecoratedCurve} {C' : Fin r' → DecoratedCurve} (hC : IsReducedCollection C)
    (ht : ∀ c, (C c).IsPulledTight) (hC' : IsReducedCollection C')
    (ht' : ∀ c, (C' c).IsPulledTight) :
    DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map C') ↔
      ∃ e : Fin r ≃ Fin r', ∀ c, (C c).IsIsomorphic (C' (e c)) := by
  have hi := FloerLinks.isEquivalent_singleton_iff_isIsomorphic hC ht hC' ht'
  refine ⟨fun h => ?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨e, he⟩ := FurtherNotions.BorderedCurves.exists_equiv_isEquivalent hC hC' ht' h
    exact ⟨e, fun c => (hi c (e c)).1 (he c)⟩
  · have h := CurveReduction.isEquivalent_map (fun c => (hi c (e c)).2 (he c)) Finset.univ.val
    rwa [← Function.comp_def C' e, ← Multiset.map_map, Multiset.map_univ_val_equiv] at h

/-- **Minimal collections remove the ambiguity.**  Each finite collection of pulled tight decorated
curves is equivalent to a reduced collection of pulled tight curves, and to only one, up to regular
homotopy of the curves, reversal allowed, and isomorphism of the local systems. -/
theorem exists_isReducedCollection_and_unique (S : Multiset DecoratedCurve)
    (hS : ∀ c ∈ S, c.IsPulledTight) :
    (∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsReducedCollection C ∧ (∀ c, (C c).IsPulledTight) ∧
      DecoratedCurve.IsEquivalent S (Finset.univ.val.map C)) ∧
    ∀ (r r' : ℕ) (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve),
      IsReducedCollection C → (∀ c, (C c).IsPulledTight) →
      DecoratedCurve.IsEquivalent S (Finset.univ.val.map C) →
      IsReducedCollection C' → (∀ c, (C' c).IsPulledTight) →
      DecoratedCurve.IsEquivalent S (Finset.univ.val.map C') →
        ∃ e : Fin r ≃ Fin r', ∀ c, (C c).IsIsomorphic (C' (e c)) :=
  ⟨CurveReduction.exists_isReducedCollection S hS, fun _ _ _ _ hC ht h hC' ht' h' =>
    (DecoratedCurve.isEquivalent_iff_exists_isIsomorphic hC ht hC' ht').1 (h.symm.trans _ _ _ h')⟩

end BorderedFloer
