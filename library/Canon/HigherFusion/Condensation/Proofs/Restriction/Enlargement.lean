import Canon.HigherFusion.Condensation.Proofs.Calculus.Composition
import Canon.HigherFusion.Condensation.Proofs.Existence.Assembly
import Canon.HigherFusion.Condensation.Proofs.Existence.Models
import Canon.HigherFusion.Condensation.Proofs.Restriction.Reduction
import Canon.Lemmas.HigherFusion.Condensation.ModelIndependence

/-!
# Extensions from fully faithful enlargements of the target

Let a map on an exhausting full subobject of `T` into a condensation complete `D` extend to all of
`T` after a fully faithful functor from `D` into a locally condensation complete `Y`. Every object
of `T` is a condensate of one of the subobject, and the condensation monad it gives splits in `D`;
since such splittings are unique in `Y` the extension takes its values in the essential image, so
the map extends in `D` itself.

## Main results

* `HigherFusion.Condensation.exists_extension_of_enlargement`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {T D Y : NUpleSimplicialSpace.{u} (n + 1)}
  {S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1)))))}

/-- The values of strict maps in one class of coherent ones are joined. -/
theorem π₀_mk_objMap_eq_of_ofNatTrans {α β : T ⟶ D}
    (h : SSet.π₀.mk (coherentNat.ofNatTrans α) = SSet.π₀.mk (coherentNat.ofNatTrans β))
    (t : T.Obj) : SSet.π₀.mk (objMap α t) = SSet.π₀.mk (objMap β t) := by
  have := π₀_mk_evalAt_congr t h
  rwa [coherentNat.evalAt_ofNatTrans, coherentNat.evalAt_ofNatTrans] at this

/-- Classes of strict maps are carried along postcomposition. -/
theorem π₀_mk_ofNatTrans_comp_right {α β : T ⟶ D} (g : D ⟶ Y)
    (h : SSet.π₀.mk (coherentNat.ofNatTrans α) = SSet.π₀.mk (coherentNat.ofNatTrans β)) :
    SSet.π₀.mk (coherentNat.ofNatTrans (α ≫ g)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (β ≫ g)) := by
  rw [← coherentNat.postcomp_ofNatTrans, ← coherentNat.postcomp_ofNatTrans,
    ← SSet.mapπ₀_mk (f := coherentNat.postcomp T g), h, SSet.mapπ₀_mk]

/-- Classes of strict maps are carried along precomposition. -/
theorem π₀_mk_ofNatTrans_comp_left {α β : T ⟶ D} (j : Y ⟶ T)
    (h : SSet.π₀.mk (coherentNat.ofNatTrans α) = SSet.π₀.mk (coherentNat.ofNatTrans β)) :
    SSet.π₀.mk (coherentNat.ofNatTrans (j ≫ α)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (j ≫ β)) := by
  rw [← coherentNat.precomp_ofNatTrans, ← coherentNat.precomp_ofNatTrans,
    ← SSet.mapπ₀_mk (f := coherentNat.precomp j D), h, SSet.mapπ₀_mk]

variable (huniq : StrictUniqueness.{u} n) (hT : IsCompleteNFoldSegal T)
  (fT : Canon.IsInjectivelyFibrant T) (hD : IsCompleteNFoldSegal D)
  (fD : Canon.IsInjectivelyFibrant D) (cD : IsCondensationComplete D)
  (hS : ∀ t : T.Obj, ∃ s : T.Obj, SSet.π₀.mk s ∈ S ∧ Condenses T s t)
  {F : fullSub T S ⟶ D} {g : D ⟶ Y} (hY : IsCompleteNFoldSegal Y)
  (lY : IsLocallyCondensationComplete Y)

include huniq hT fT fD cD hS hY lY

/-- An extension after a functor to a locally condensation complete target has its values in the
image of the functor. -/
theorem exists_π₀_mk_objMap_eq_of_extension {ψ : T ⟶ Y}
    (e : SSet.π₀.mk (coherentNat.ofNatTrans (fullSubι T S ≫ ψ)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (F ≫ g)))
    (t : T.Obj) : ∃ d : D.Obj, SSet.π₀.mk (objMap g d) = SSet.π₀.mk (objMap ψ t) := by
  obtain ⟨R, i, hi, -⟩ := exists_fibrantModel.{u} n
  obtain ⟨s, hs, hst⟩ := hS t
  obtain ⟨σ, hσX, hσY⟩ := exists_shapeMap fT hT.1 fT.kanComplex_obj hst
  obtain ⟨c, hc⟩ := (hi.2 T hT).bijective_mapπ₀.2 (SSet.π₀.mk (coherentNat.ofNatTrans σ))
  obtain ⟨γ, rfl⟩ := exists_ofNatTrans_eq fT c
  rw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hc
  obtain ⟨ξ, hξ⟩ :=
      exists_comp_fullSubι T S (modelMonadι i ≫ γ) fun m => by
    refine (congrArg (· ∈ S) ?_).mpr hs
    refine (π₀_mk_objMap_congr γ (π₀_mk_objMap_walkingCondensationMonadι m)).trans ?_
    refine (π₀_mk_objMap_eq_of_ofNatTrans hc (condensationPresentationX (n + 1))).trans ?_
    exact congrArg SSet.π₀.mk hσX
  obtain ⟨ρc, hρ⟩ := ((isCondensationComplete_succ_iff_models D fD.kanComplex_obj).1 cD).2 R i
    hi (coherentNat.ofNatTrans (ξ ≫ F))
  obtain ⟨ρ, hρc⟩ := exists_ofNatTrans_eq fD (SSet.π₀.mk ρc)
  rw [← SSet.mapπ₀_mk, ← hρc, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hρ
  have h : SSet.π₀.mk (coherentNat.ofNatTrans (γ ≫ ψ)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (ρ ≫ g)) := by
    refine injective_mapπ₀_precomp_monadι (fun j hW hT' hD' cD' hj hj' =>
      injective_mapπ₀_precomp_of_condensatesExhaust j hW hT' hD' hj hj' huniq cD') hY lY i hi ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
      coherentNat.precomp_ofNatTrans, ← Category.assoc, ← hξ, Category.assoc]
    refine (π₀_mk_ofNatTrans_comp_left ξ e).trans ?_
    rw [← Category.assoc, ← Category.assoc]
    exact (π₀_mk_ofNatTrans_comp_right g hρ).symm
  refine ⟨objMap ρ (objMap i (condensationPresentationY (n + 1))), ?_⟩
  refine ((π₀_mk_objMap_eq_of_ofNatTrans h
    (objMap i (condensationPresentationY (n + 1)))).symm).trans ?_
  refine π₀_mk_objMap_congr ψ ?_
  exact (π₀_mk_objMap_eq_of_ofNatTrans hc (condensationPresentationY (n + 1))).trans
    (congrArg SSet.π₀.mk hσY)

include hD

/-- **A map extends when it does after a fully faithful enlargement of the target.** -/
theorem exists_extension_of_enlargement (hg : IsFullyFaithful g) {ψ : T ⟶ Y}
    (e : SSet.π₀.mk (coherentNat.ofNatTrans (fullSubι T S ≫ ψ)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (F ≫ g))) :
    ∃ G : T ⟶ D, SSet.π₀.mk (Canon.mapSpace.ofHom (fullSubι T S ≫ G)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom F) := by
  obtain ⟨Gc, hGc⟩ := exists_lift_of_isFullyFaithful g hD hY hg (coherentNat.ofNatTrans ψ)
    fun t => by
      rw [coherentNat.evalAt_ofNatTrans]
      exact exists_π₀_mk_objMap_eq_of_extension huniq hT fT fD cD hS hY lY e t
  obtain ⟨G, hG⟩ := exists_ofNatTrans_eq fD (SSet.π₀.mk Gc)
  rw [← SSet.mapπ₀_mk, ← hG, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans] at hGc
  refine ⟨G, (isWeakEquivalence_ofMapSpace (fullSub T S) fD).bijective_mapπ₀.1 ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ofMapSpace_ofHom, ofMapSpace_ofHom]
  refine injective_mapπ₀_postcomp_of_isFullyFaithful g hD hY hg _ ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans,
    coherentNat.postcomp_ofNatTrans, Category.assoc]
  exact (π₀_mk_ofNatTrans_comp_left _ hGc).trans e

end HigherFusion.Condensation
