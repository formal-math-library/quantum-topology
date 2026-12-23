import Canon.AlgebraicTopology.KTheory.Noncommutative.Additive
import Canon.Lemmas.ComplementaryLemmas.StableLocal
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.TwoCellComponents
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.StableTensorProduct

/-!
# Localization functors of stable infinity-categories

A functor from a stable infinity-category to a stable full subcategory that is left adjoint to the
inclusion is exact.  When the full subcategory is the localization at a set of morphisms, the functor
inverts them.

## Main results

* `ComplementaryLemmas.isExactFunctor_localizationFunctor`: exactness.
* `ComplementaryLemmas.isEquivalenceEdge_localizationFunctor`: the members of the set go to equivalences.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityCat

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- A localization functor to a stable full subcategory is exact. -/
theorem isExactFunctor_localizationFunctor (hX : IsStableCategory X) {L : X.Subcomplex}
    (hL : IsStableCategory (L : SSet.{u})) (γ : LocalizationFunctor X L) : IsExactFunctor γ.γ := by
  have := hX.quasicategory
  have := hL.quasicategory
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨γ.adj⟩
  exact (FurtherTheorems.PerfectStacks.isExactFunctor_iff_isRightExact hX hL).2
    ((isRightExact_iff_isColimitCocone γ.γ).2 fun K _ h x hh => adj.isColimitCocone_comp hh)

/-- The localization functor inverts the members of the set. -/
theorem isEquivalenceEdge_localizationFunctor (hX : IsStableCategory X) {S : Set (X _⦋1⦌)}
    (γ : LocalizationFunctor X (stableLocalSubcategory S)) {s : X _⦋1⦌} (hs : s ∈ S) :
    IsEquivalenceEdge (γ.γ.app _ s) := by
  have := hX.quasicategory
  have := γ.quasicategoryLocal
  let A := TwoCells.homotopyAdjunction γ.adj
  refine (isInvertibleEdge_iff_isIso_homMk (Edge.mk' _)).1
    ((isInvertibleEdge_iff_isIso_homMk ((Edge.mk' s).map γ.γ)).2
      (isIso_iff_coyoneda_map_bijective _ |>.2 fun T => ?_))
  obtain ⟨Z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective T
  have h := (forall_isShift_isLocalObject_iff hX S Z.1).1
    ((vertex_mem_fullSubcomplex_iff Z.1).1 Z.2) s hs 0 Z.1 ⟨Iso.refl _⟩
  let m : hoObj (X.δ 1 s) ⟶ hoObj (X.δ 0 s) :=
    Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated
  have key (g : hoObj (γ.γ.app _ (X.δ 0 s)) ⟶ hoObj Z) :
      (A.homEquiv (hoObj (X.δ 1 s)) (hoObj Z)).symm (m ≫ A.homEquiv (hoObj (X.δ 0 s)) (hoObj Z) g) =
        Truncated.HomotopyCategory.homMk ((Edge.mk' s).map γ.γ).toTruncated ≫ g := by
    exact (A.homEquiv_naturality_left_symm m _).trans
      (congrArg (_ ≫ ·) ((A.homEquiv (hoObj (X.δ 0 s)) (hoObj Z)).symm_apply_apply g))
  exact (funext key).symm ▸ (A.homEquiv _ _).symm.bijective.comp
    (Function.Bijective.comp h (A.homEquiv _ _).bijective)

end ComplementaryLemmas
