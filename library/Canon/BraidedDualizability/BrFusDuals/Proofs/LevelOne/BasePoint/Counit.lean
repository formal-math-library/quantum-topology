/-
The composite of a whiskered cell with a counit as a composite over the inner algebra.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInduced
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreRestrict
import Canon.Lemmas.BraidedDualizability.Associator

/-!
# Whiskering by a free cell and composing

Let `M` be a centered bimodule category from `C₁` to `D₁`, `Q` its horizontal composite along the
vector spaces with a bimodule category free of rank one on the right, and `V` one out of the
composite of the targets, for example a counit. Seen from `C₁`, every composite of `Q` and `V` is
the composite over `D₁` of `M` and `V`.

* `BraidedDualizability.exists_hom_composite_restrict`: the equivalence.
-/

noncomputable section

namespace BraidedDualizability

open CategoryTheory PrTensor

open scoped MonoidalCategory

universe u

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

/-- Two bracketings of three composable bimodule categories are equivalent. -/
theorem exists_hom_isEquivalence_assoc {A B C D : TensCat k} {M : BimodCatB A B}
    {N : BimodCatB B C} {K : BimodCatB C D} {P : BimodCatB A C} {X : BimodCatB A D}
    {Q : BimodCatB B D} {Y : BimodCatB A D} (cP : BimodCatB.Composite M N P)
    (cX : BimodCatB.Composite P K X) (cQ : BimodCatB.Composite N K Q)
    (cY : BimodCatB.Composite M Q Y) :
    ∃ H : X ⟶ Y, H.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨a, ha, -, heq⟩ := Associator.exists_isAssociator_isEquivalence
    cP.isRelativeDeligneKellyProduct cX.isRelativeDeligneKellyProduct
    cQ.isRelativeDeligneKellyProduct cY.isRelativeDeligneKellyProduct
    cP.bimoduleStructure.2 cX.bimoduleStructure.2
    cQ.bimoduleStructure.2 cY.bimoduleStructure.2
    P.leftAction_bilinear.1 P.rightAction_bilinear.1 Q.leftAction_bilinear.1
    X.leftAction_bilinear.1 X.rightAction_bilinear.1
    Y.leftAction_bilinear.1 Y.rightAction_bilinear.1
  exact ⟨{ toBimoduleFunctor := a, preservesColimits := ha.2.2 }, heq⟩

variable {A₁ A₃ : BrTensCat k}
  {C₁ D₁ : CentralAlg A₁ (BrTensCat.vect k)} {C₂ D₂ : CentralAlg (BrTensCat.vect k) A₃}
  {CC DD : CentralAlg A₁ A₃} {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q : CenteredBimod CC DD}

/-- Let `Q` present `M ⊠ N` along the vector spaces with `N` free of rank one on the right, and let
`R` be a composite of `Q` and `V`. Restricted to `C₁`, `R` is equivalent to every composite over
`D₁` of `M` and the restriction of `V`. -/
theorem exists_hom_composite_restrict (h : CenteredBimod.HComposite M N cC cD Q) (n : N.carrier)
    [((MonoidalCategory.MonoidalRightAction.curriedAction D₂.carrier N.carrier).flip.obj
      n).IsEquivalence]
    {F : TensCat k} {V : BimodCatB DD.toTensCat F} {R : BimodCatB CC.toTensCat F}
    (cR : BimodCatB.Composite Q.toBimodCatB V R) {W : BimodCatB C₁.toTensCat F}
    (cW : BimodCatB.Composite M.toBimodCatB
      (TensBridge.restrictLeft (fstInclusion cD) (isCocontinuousLinear_fstInclusion cD) V) W) :
    ∃ H : TensBridge.restrictLeft (fstInclusion cC) (isCocontinuousLinear_fstInclusion cC) R ⟶ W,
      H.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨cP⟩ := nonempty_composite_induced h n
  obtain ⟨cX⟩ := TensBridge.nonempty_composite_restrictLeft (F := fstInclusion cC)
    (hF := isCocontinuousLinear_fstInclusion cC) cR
  obtain ⟨cQ⟩ := TensBridge.nonempty_composite_restrictLeft_regular (F := fstInclusion cD)
    (hF := isCocontinuousLinear_fstInclusion cD) V
  exact exists_hom_isEquivalence_assoc cP cX cQ cW

end BraidedDualizability

end
