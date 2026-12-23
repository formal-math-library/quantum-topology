/-
The rows of finitely cocomplete linear categories are compatible with small colimits.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Fold
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.PairTensor
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.RowColimits
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases

/-!
# The rows of finitely cocomplete linear categories are compatible with small colimits

* `ComparisonTheorems.TCPresentation.isCompatibleRows_rexProj`: finitely cocomplete linear categories have
  small colimits, the tensor product preserves them in each variable, and they are colimits in every
  row.
* `ComparisonTheorems.TCPresentation.isCompatibleRows_rexProj_realizations`: the case of geometric
  realizations.
* `ComparisonTheorems.TCPresentation.hasGoodRelativeTensorProducts_rexProj`: finitely cocomplete linear
  categories have good relative tensor products.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat HigherCat Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable (k : Type w) [CommRing k]

section

variable {K : SSet.{w + 2}} (hK : ∀ n, Small.{w} (K.obj n))
include hK

/-- The tensor product of finitely cocomplete linear categories preserves small colimits in each
variable. -/
theorem isCompatibleWithColimitsOfShape_rowProj :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{w + 2}) (rowProj k ⦋0⦌) := by
  have hp : IsSymmetricMonoidal (rowProj k ⦋0⦌) :=
    RexOp.isSymmetricMonoidal_rowsProj k (op fun _ => ⦋0⦌)
  refine isCompatibleWithColimitsOfShape_of_fold hp (hasColimitsOfShape_underlying_rowProj k hK)
    fun y => ?_
  obtain ⟨z, rfl⟩ := ((isIso_iff_bijective ((toFirstRow k).app _)).1 inferInstance).2 y
  obtain ⟨V, rfl⟩ := exists_cellVertex_eq z
  obtain ⟨F, hF⟩ := hp.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.fold 2)
  choose G hG using fun i => hp.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.rho 2 i)
  obtain ⟨L, hL, hLF⟩ := exists_isLeftAdjoint_pairRow V
  refine ⟨inv (toFirstRow k) ≫ pairRow V, F, G, hF, hG, ?_, ?_, ?_⟩
  · simpa using (areNaturallyEquivalent_pairRow_fst V (hG 0)).comp_left (inv (toFirstRow k))
  · simpa using (areNaturallyEquivalent_pairRow_snd V (hG 1)).comp_left (inv (toFirstRow k))
  · have := FoundationalLemmas.quasicategory_underlying ⟨_, rowProj k ⦋0⦌, hp⟩
    let Q : QCat.{w + 2} := ⟨duskinNerve (RexCat.{w, w, w + 1} k), inferInstance⟩
    obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (C := Q) (D := Q)
      (F := ObjectProperty.homMk L) (G := ObjectProperty.homMk (duskinMap (homPseudofunctor V))) hL
    have hc : PreservesColimitsOfShape K L := fun h x hh => adj.isColimitCocone_comp hh
    exact fun h x hh => (IsColimitCocone.comp_iff_of_areNaturallyEquivalent
      ((hLF F hF).comp_left (inv (toFirstRow k))) hh.1).2
        (hc.iso_comp_iso (asIso (toFirstRow k)).symm (asIso (toFirstRow k)) h x hh)

/-- **The rows of finitely cocomplete linear categories are compatible with small colimits.** -/
theorem isCompatibleRows_rexProj : IsCompatibleRows K (rexProj k) :=
  ⟨isCompatibleWithColimitsOfShape_rowProj k hK, exists_preservesColimitsOfShape_row k hK⟩

end

/-- The rows of finitely cocomplete linear categories are compatible with geometric realizations. -/
theorem isCompatibleRows_rexProj_realizations :
    IsCompatibleRows (nerve (DeltaCat.{w + 2} 1)ᵒᵖ) (rexProj k) :=
  isCompatibleRows_rexProj k (small_NDelta_obj 1)

/-- Finitely cocomplete linear categories have good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_rexProj {D : SSet.{w + 2}} {r : D ⟶ NDelta.{w + 2} 1}
    (hr : IsDeltaOfSymmetric ((rexProj k).app (op (zeroIndex 1))) r) :
    HasGoodRelativeTensorProducts r :=
  have : IsSymmetricMonoidal ((rexProj k).app (op (zeroIndex 1))) :=
    RexOp.isSymmetricMonoidal_rowsProj k _
  hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric (isCompatibleRows_rexProj_realizations k).1 hr

end ComparisonTheorems.TCPresentation
