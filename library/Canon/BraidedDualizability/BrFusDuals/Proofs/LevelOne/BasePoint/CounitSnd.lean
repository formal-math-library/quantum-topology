/-
The composite of a cell whiskered by a free one with a counit as a composite over the inner
algebra.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.Counit
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInducedSnd

/-!
# Whiskering by a free first factor and composing

Let `N` be a centered bimodule category from `C₂` to `D₂`, `Q` its horizontal composite along the
vector spaces with a first factor free of rank one on the right, and `V` a bimodule category out
of the composite of the targets, for example a counit. Seen from `C₂`, every composite of `Q` and
`V` is the composite over `D₂` of `N` and `V`.

* `BraidedDualizability.exists_hom_composite_restrict_snd`: the equivalence.
-/

noncomputable section

namespace BraidedDualizability

open CategoryTheory PrTensor

open scoped MonoidalCategory

universe u

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₃ : BrTensCat k}
  {C₁ D₁ : CentralAlg A₁ (BrTensCat.vect k)} {C₂ D₂ : CentralAlg (BrTensCat.vect k) A₃}
  {CC DD : CentralAlg A₁ A₃} {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q : CenteredBimod CC DD}

/-- Let `Q` present `M ⊠ N` along the vector spaces with `M` free of rank one on the right, and let
`R` be a composite of `Q` and `V`. Restricted to `C₂`, `R` is equivalent to every composite over
`D₂` of `N` and the restriction of `V`. -/
theorem exists_hom_composite_restrict_snd (h : CenteredBimod.HComposite M N cC cD Q)
    (m : M.carrier)
    [((MonoidalCategory.MonoidalRightAction.curriedAction D₁.carrier M.carrier).flip.obj
      m).IsEquivalence]
    {F : TensCat k} {V : BimodCatB DD.toTensCat F} {R : BimodCatB CC.toTensCat F}
    (cR : BimodCatB.Composite Q.toBimodCatB V R) {W : BimodCatB C₂.toTensCat F}
    (cW : BimodCatB.Composite N.toBimodCatB
      (TensBridge.restrictLeft (sndInclusion cD) (isCocontinuousLinear_sndInclusion cD) V) W) :
    ∃ H : TensBridge.restrictLeft (sndInclusion cC) (isCocontinuousLinear_sndInclusion cC) R ⟶ W,
      H.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨cP⟩ := nonempty_composite_induced_snd h m
  obtain ⟨cX⟩ := TensBridge.nonempty_composite_restrictLeft (F := sndInclusion cC)
    (hF := isCocontinuousLinear_sndInclusion cC) cR
  obtain ⟨cQ⟩ := TensBridge.nonempty_composite_restrictLeft_regular (F := sndInclusion cD)
    (hF := isCocontinuousLinear_sndInclusion cD) V
  exact exists_hom_isEquivalence_assoc cP cX cQ cW

end BraidedDualizability

end
