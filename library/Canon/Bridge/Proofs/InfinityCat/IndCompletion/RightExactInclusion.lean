import Canon.Bridge.Proofs.InfinityCat.IndCompletion.OrthTransfer
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.Lemmas.InfinityCat.LocalObjects.CoconeEdges
import Canon.Lemmas.InfinityCat.LocalObjects.ColimitComparison
import Canon.Lemmas.InfinityCat.LocalObjects.LocalSubcategory
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones

/-!
# The inclusion in an Ind-completion preserves finite colimits

Let `j : C ⟶ D` exhibit an Ind-completion and let finite diagrams in `D` have colimits.  The
comparison from the colimit of a finite diagram of values to the value at a colimit in `C` is an
edge between compact objects which every value sees as invertible, `j` being fully faithful; so
every object does, filtered colimits keeping this, and the comparison is invertible.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.14.

## Main results

* `InfinityCat.IsIndCompletion.isRightExact`: the inclusion is right exact.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

/-- The inclusion in an Ind-completion with finite colimits preserves finite colimits. -/
theorem IsIndCompletion.isRightExact {C D : SSet.{u}} {j : C ⟶ D} (hj : IsIndCompletion.{w} j)
    (hD : ∀ (N : SSet.{u}) [N.Finite], HasColimitsOfShape N D) : SSet.IsRightExact j := by
  obtain ⟨_, _, -, hff, hcpt, hgen⟩ := hj
  refine (isRightExact_iff_isColimitCocone j).2 fun N _ h x hh => ?_
  obtain ⟨hx, -⟩ := id hh
  have hxj : ι₁ ≫ h ≫ j = SSet.const (j.app _ x) := by rw [← Category.assoc, hx, const_comp]
  obtain ⟨hc, c, hc₀, hhc⟩ := hD N (ι₀ ≫ h ≫ j)
  obtain ⟨hcx, -⟩ := id hhc
  obtain ⟨P, v, hP₀, hP₁, hPb, hPv, hinv⟩ := exists_comparison hhc hcx hxj hc₀.symm
  have := mono_coneBase N
  have hccpt : SSet.IsCardinalCompact.{w} ℵ₀ c :=
    hhc.isCardinalCompact Cardinal.isRegular_aleph0
      (hasCardinalLT_nonDegenerate_of_finite Cardinal.isRegular_aleph0) fun k => by
        rw [hc₀, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
        exact hcpt _
  have hS : ∀ s ∈ ({v.edge} : Set (D _⦋1⦌)), ∀ k, SSet.IsCardinalCompact.{w} ℵ₀
      ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) k) := by
    intro s hs k
    rw [Set.mem_singleton_iff] at hs
    subst hs
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [yonedaEquiv_symm_app_zero, v.src_eq]
      exact hccpt
    · rw [yonedaEquiv_symm_app_one, v.tgt_eq]
      exact hcpt x
  have hlocal : ∀ z, IsLocalObject ({v.edge} : Set (D _⦋1⦌)) z := by
    refine hgen _ (fun a => (isLocalObject_iff_isOrth _ _).2 fun s hs => ?_)
      fun K hK p d hKf hd hk => ?_
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      rw [← hPv]
      refine ((LiftsHomotopiesFromOne.altSliceOver_forget _).isOrth_coneBase_iff P _ hPb
        (hP₀ ▸ isOrth_coneBase hc c hhc hcx _)).1 ?_
      rw [hP₁, ← coneDesc_comp h x hx j hxj]
      exact (isOrth_comp_iff_of_isFullyFaithful (f := j) (isFullyFaithful_iff.2 hff) a _ _).2
        (isOrth_coneBase h x hh hx a)
    · have hd' : IsColimitCocone (coconeCylinder d) (coconeApex d) :=
        isColimitCocone_of_sset (X := D) hd
      refine isLocalObject_of_isColimitCocone Cardinal.isRegular_aleph0 hS hKf hd' fun k => ?_
      rw [ι₀_coconeCylinder]
      exact hk k
  exact hinv (IsOrth.isInvertibleEdge v ((isLocalObject_iff_isOrth _ _).1 (hlocal c) _ rfl)
    ((isLocalObject_iff_isOrth _ _).1 (hlocal (j.app _ x)) _ rfl))

end InfinityCat
