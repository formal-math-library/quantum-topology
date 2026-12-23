/-
A functor between monadic functors that keeps free objects is an equivalence.
-/
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.ComparisonMonadic
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Comparison of monadic functors

Let `K : D ⟶ M` be a functor, `U : M ⟶ C` monadic and `K ≫ U` conservative with preserved
realisations of the simplicial objects it splits.  If every object of `C` has a universal arrow
to `K ≫ U` which is, under `K`, universal to `U`, then `K` is an equivalence: after the
comparison of `U` with the modules over its monad it is one by the monadicity argument.

See more: Lurie, *Higher algebra*, Corollary 4.7.3.16.

## Main results

* `FieldTheoryResults.DefectTriple.isEquivalence_of_monadic_comparison`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

variable {C M : SSet.QCat.{u}} {D : SSet.{u}} [Quasicategory D] {F : C ⟶ M} {U : M ⟶ C}

/-- **A functor over a monadic functor that keeps free objects is an equivalence.** -/
theorem isEquivalence_of_monadic_comparison (adj : InfinityCat.Adjunction F U)
    (hU : IsConservative U.hom)
    (hUsplit : ∀ V : SimplicialObjectIn M.obj, IsGSplit U.hom V → HasPreservedRealization U.hom V)
    (K : D ⟶ M.obj) (hK : IsConservative (K ≫ U.hom))
    (hKsplit : ∀ V : SimplicialObjectIn D, IsGSplit (K ≫ U.hom) V →
      HasPreservedRealization (K ≫ U.hom) V)
    (hfree : ∀ x : C.obj _⦋0⦌, ∃ (d : D _⦋0⦌) (e : Edge x ((K ≫ U.hom).app _ d)),
      IsUniversalArrow (K ≫ U.hom) e ∧ IsUniversalArrow U.hom (d := K.app _ d) e) :
    IsEquivalence K := by
  have := Monadicity.quasicategory_monadModules adj.monad
  have hc : IsEquivalence adj.comparison := adj.isEquivalence_comparison hU hUsplit
  let W := monadModulesForget C.obj adj.monad
  have hW : (K ≫ adj.comparison) ≫ W = K ≫ U.hom := by
    rw [Category.assoc, adj.comparison_forget]
  refine hc.of_comp_right (isEquivalence_of_universalArrows_of_splitResolutions
    (K ≫ adj.comparison) W (hW.symm ▸ hK) (hW.symm ▸ hKsplit) (fun x => ?_)
    Monadicity.isColimitCocone_of_comp_monadModulesForget fun m => ?_)
  rotate_left
  · obtain ⟨h, hh, hs, hx⟩ := Monadicity.exists_freeResolution adj.monad m
    exact ⟨h, hh, hs, fun k => (hx k).imp fun _ ⟨e, he, _⟩ => ⟨e, he⟩⟩
  obtain ⟨d, e, heD, heM⟩ := hfree x
  have key : ∀ (H : D ⟶ C.obj) (_ : H = K ≫ U.hom) (e' : Edge x (H.app _ d)),
      e'.edge = e.edge → IsUniversalArrow H e' := by
    rintro H rfl e' h
    rwa [Edge.ext h]
  have key' : ∀ (H : M.obj ⟶ C.obj) (_ : H = U.hom) (e' : Edge x (H.app _ (K.app _ d))),
      e'.edge = e.edge → IsUniversalArrow H e' := by
    rintro H rfl e' h
    rwa [Edge.ext h]
  let η : Edge x (((K ≫ adj.comparison) ≫ W).app _ d) :=
    Edge.mk e.edge e.src_eq (e.tgt_eq.trans (congrArg (fun φ : D ⟶ C.obj => φ.app _ d) hW.symm))
  exact ⟨d, η, key _ hW η rfl,
    IsUniversalArrow.of_isEquivalence_comp hc (H := W) (d := K.app _ d)
      (e := Edge.mk e.edge e.src_eq η.tgt_eq) (key' _ adj.comparison_forget _ rfl)⟩

end FieldTheoryResults.DefectTriple
