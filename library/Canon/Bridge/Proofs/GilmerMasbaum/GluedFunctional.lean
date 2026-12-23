/-
The values of a closed extended manifold as one functional on its skein module.
-/
import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.Bordism.LinkImages
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SkeinVector
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Units

/-!
# The skein functional of a closed extended manifold

The values `θ_p` of the framed links of a closed extended manifold, with any number of
components, are the values of one linear functional on the skein module of the manifold: the
vector of the manifold, read as a filling of the empty surface, paired with the empty cylinder.
So every relation of the skein module holds between values.

## Main results

* `WRT.exists_skeinFunctional`;
* `WRT.mk_toOtherLink_eq`: the class read on any bands sweeping the link out.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace WRT

open BordismB Skein Skein.OtherBridge

variable {p : ℕ} {A : ℂˣ} {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier]

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
/-- The class of the link of a framed link is that of the cores and widths of any bands sweeping
it out, read in the copy, and of every link isotopic to them. -/
theorem mk_toOtherLink_eq {X : ExtendedBordismB E E'} {n : ℕ}
    {b : Fin n → ℝ × ℝ → X.toBordismB.carrier} (hb : IsBandFamily (𝓡∂ (2 + 1)) b)
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hK : (K : Set X.toBordismB.carrier) = bandSet b)
    {L : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier}
    (hL : L.IsIsotopic (bandLink (X.toBordismB.isBandFamily_toOther hb).isBandGerm)) :
    Canon.SkeinModule.mk (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ℂ A
        (X.toBordismB.toOtherLink K) =
      Canon.SkeinModule.mk (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ℂ A L :=
  (Canon.SkeinModule.mk_eq_mk_of_isIsotopic (hL.trans _ _ _
    (X.toBordismB.isIsotopic_toOtherLink_of_support hb hK
      (support_bandLink_comp hb.isBandGerm (X.toBordismB.isBandFamily_toOther hb).isBandGerm
        fun _ _ => X.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _)))).symm

/-- **The values of the links of a closed extended manifold are one functional on its skein
module**, read on the link of cores and widths of the framed link; by
`BordismB.isIsotopic_toOtherLink_of_support` any link with the framed points of bands sweeping it
out has the same class. -/
theorem exists_skeinFunctional (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (X : ExtendedBordismB E E') :
    ∃ Φ : Canon.SkeinModule (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ℂ A
        →ₗ[ℂ] ℂ,
      ∀ (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
        IsExtendedValue p A X K z →
          z = Φ (Canon.SkeinModule.mk (I := Canon.collarModel 2)
            X.toBordismB.toOther.orientation ℂ A (X.toBordismB.toOtherLink K)) := by
  choose θ hθ using fun W => ((Canon.exists_bhmv_tqft_proved _ hp A hA).1 W).exists
  have : IsEmpty E.toOther.surface.carrier := inferInstanceAs (IsEmpty E.surface.carrier)
  have : IsEmpty E'.toOther.surface.carrier := inferInstanceAs (IsEmpty E'.surface.carrier)
  let x : Canon.WeightedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty :=
    ⟨X.toOtherWeighted.bordism.withEmptySource.withEmptyTarget, X.weight⟩
  have hinv : ∀ W W', Canon.LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
    fun W W' h => thetaValue_congr hp hA hθ h
  obtain ⟨q, hq⟩ := x.exists_skeinVector hθ hinv fun B _ =>
    (B.exists_pairFunctional hp hA).imp fun _ hΦ => hΦ.1
  let y : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty :=
    Canon.LinkedBordism.cylinder (Diffeomorph.refl (𝓡 2) _ ∞)
      (Canon.isOrientationPreserving_id Canon.ExtendedSurface.empty.surface.orientation)
  refine ⟨(Canon.bhmvSpace.evaluate θ y).comp q, fun K z hz => ?_⟩
  have hK := fun i t => X.toBordismB.isInterior_toOtherLink K _
    ((X.toBordismB.toOtherLink K).proj_band_mem_image i t)
  erw [LinearMap.comp_apply, hq (X.toBordismB.toOtherLink K) hK, Canon.bhmvSpace.evaluate_vector]
  rw [hinv _ _ (Canon.LinkedBordism.comp_cylinder_refl _)]
  exact hz.eq_thetaValue hp hA hθ

end WRT
