import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Inputs
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.TensorPreserves
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.Underlying
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.FibreColimits
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.HasTransports
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.ProductColimits
import Canon.Lemmas.InfinityCat.TensorColimitsComm

/-!
# The tensor of presentable quasicategories is compatible with geometric realisations

In presentable quasicategories and colimit preserving functors small sifted colimits exist and the
tensor product preserves them in each variable (Lurie, *Higher algebra*, Remark 4.8.1.18 and
Lemma 4.8.4.2); in particular this holds for simplicial objects.

## Main results

* `FieldTheoryResults.SurfaceTFT.isCompatibleWithColimitsOfShape_prLTensor`
* `FieldTheoryResults.SurfaceTFT.isCompatibleWithColimitsOfShape_nDelta_prLTensor`
* `FieldTheoryResults.SurfaceTFT.hasTransports_prLTensor`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
  InfinityCat.PresentableFamily Limits
open SSet hiding fullSubcomplex core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- **The tensor of presentable quasicategories is compatible with small sifted colimits.** -/
theorem isCompatibleWithColimitsOfShape_prLTensor {K : SSet.{w + 2}}
    (hK : ∀ n, Small.{w} (K.obj n)) (hK' : SSet.IsSifted_o K) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{w + 2}) PrLTensor.proj.{w, w + 1} := by
  have hB : HasUniversalBilinearMaps.{w, w + 1} := hasUniversalBilinearMaps.{w, w + 1}
  have hS : HasUniversalObject.{w, w + 1} := InfinityCat.hasUniversalObject.{w}
  have hp := PrLTensor.isSymmetricMonoidal_proj hB hS
  have hH : ∀ V D : PresentableObj.{w, w + 1}, InfinityCat.IsPresentable.{w}
      (fullSubcomplex ((ihom V.carrier).obj D.carrier)
        (cocontinuousMaps.{w} V.carrier D.carrier) : SSet.{w + 1}) :=
    fun V D => isPresentable_cocontinuousMaps_of_isPresentable.{w, w} V.isPresentable
      D.isPresentable
  have := hp.isCoCartesianFibration.1
  have hcol := Unary.hasColimitsOfShape_underlying hK
  refine (isCompatibleWithColimitsOfShape_id_iff K _).2 ⟨hcol, fun n i V G hG => ?_⟩
  obtain ⟨F, T, L, hF, hT, rfl, hLi, hLj⟩ := hG
  have hTK := PairCategory.preservesColimitsOfShape_of_isAssociatedFunctor hB hS hH K hK' _ hT
  let U : SSet.{w + 2} := PairCategory.Underlying.{w, w + 1}
  have : Quasicategory U := quasicategory_fibre _ _
  have : Quasicategory (fibre PrLTensor.proj.{w, w + 1} (NFin.pt.{w + 2} n) : SSet.{w + 2}) :=
    quasicategory_fibre _ _
  let Q : Fin n → (U ⟶ U) := fun j => if h : j = i then 𝟙 U else SSet.const (V ⟨j, h⟩)
  have hQ : ∀ j, PreservesColimitsOfShape K (Q j) := fun j h x hh => by
    by_cases hj : j = i
    · simpa only [Q, dif_pos hj, Category.comp_id, NatTrans.id_app, ConcreteCategory.id_apply]
        using hh
    · simp only [Q, dif_neg hj]
      rw [SSet.comp_const, app_vertex_const]
      exact isColimitCocone_iff_isColimitCylinder.2 (hK'.isColimitCylinder_const _)
  have hLQ : ∀ j, AreNaturallyEquivalent (L ≫ F j) (Q j) := fun j => by
    by_cases hj : j = i
    · subst hj
      simpa only [Q, dif_pos] using hLi
    · simpa only [Q, dif_neg hj] using hLj ⟨j, hj⟩
  obtain ⟨G', hG', -, -, Φ, hΦ', hΦ⟩ := hp.segal n
  have hΦe : IsEquivalence Φ := ⟨inferInstance, inferInstance, Pi.lift G', hΦ.symm, hΦ'.symm⟩
  have hL : AreNaturallyEquivalent L (Pi.lift Q ≫ Φ) := by
    refine hp.areNaturallyEquivalent_of_rho (G := G') hG' fun j => ?_
    refine (((hG' j).areNaturallyEquivalent hp.isCoCartesianFibration rfl (hF j)).comp_left L).trans
      ((hLQ j).trans ?_)
    simpa using (AreNaturallyEquivalent.comp_left (hΦ.comp_right (Pi.π _ j)) (Pi.lift Q)).symm
  refine fun h x hh => ?_
  have hΦK := (preservesSmallColimits_iff Φ).1 (IsEquivalence.preservesSmallColimits hΦe) K hK
  have h₁ := preservesColimitsOfShape_pi_lift Q hQ h x hh
  have h₂ := PairCategory.preservesColimitsOfShape_congr hL.symm
    (fun g y hg => by
      have e := hΦK _ _ (preservesColimitsOfShape_pi_lift Q hQ g y hg)
      simpa only [Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply] using e) h x hh
  simpa only [Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply] using hTK _ _ h₂

/-- **The tensor of presentable quasicategories is compatible with geometric realisations.** -/
theorem isCompatibleWithColimitsOfShape_nDelta_prLTensor :
    IsCompatibleWithColimitsOfShape (NDelta.{w + 2} 1) (𝟙 NFin.{w + 2})
      PrLTensor.proj.{w, w + 1} :=
  isCompatibleWithColimitsOfShape_prLTensor (fun m =>
    have : Small.{w} (ComposableArrows (Fin 1 → SimplexCategory)ᵒᵖ m.unop.len) :=
      Small.mk' Equiv.ulift.{w}.symm
    have : Small.{w} ((SSet.uliftFunctor.{w + 2}.obj (SSet.uliftFunctor.{w + 1, 0}.obj
        (nerve (Fin 1 → SimplexCategory)ᵒᵖ))).obj m) :=
      small_map (Equiv.ulift.trans Equiv.ulift)
    small_map ((nDeltaUliftIso.{w + 1} 1).app m).toEquiv.symm) isSifted_o_nDelta_one

/-- **Modules over algebras of presentable quasicategories have transports.** -/
theorem hasTransports_prLTensor :
    commutativeModules.HasTransports PrLTensor.proj.{w, w + 1} :=
  have : IsSymmetricMonoidal PrLTensor.proj.{w, w + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{w, w + 1}
      InfinityCat.hasUniversalObject.{w}
  commutativeModules.hasTransports isCompatibleWithColimitsOfShape_nDelta_prLTensor

end FieldTheoryResults.SurfaceTFT
