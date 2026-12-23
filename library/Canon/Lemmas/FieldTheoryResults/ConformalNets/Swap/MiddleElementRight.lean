/-
The junction interval of a fusion with an identity defect on the right, read in the collapsed
defect.
-/
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionTriangleMiddle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightTwist
import Canon.Lemmas.VonNeumann.NormalHom.Range

/-!
# The junction of a fusion with an identity defect on the right

A mirrored collapse that is the identity up to `2/3` does not move a short interval across the
junction of a fusion with an identity defect on the right. So such an interval acts on a sector
above the fusion as the black interval moved by `1/3` does, pulled back along the collapse.

## Main results

* `FieldTheoryResults.ConformalNets.exists_middleRep_mirroredCollapse`: the action of the junction interval.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {D F F' : BicolouredNet A B}

/-- **The junction interval through a mirrored collapse.** -/
theorem exists_middleRep_mirroredCollapse {c : ℝ → ℝ} {hc : IsGapCollapse c}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y)
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F}
    {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
    (hα : IsMirroredCollapseHom φ hc α)
    (H : Sector F F') {K : Interval} (hhi : K.hi < 1 / 3) (g₀ : BlackEmb K standard)
    (hg₀ : ∀ t, (g₀.toFun t : ℝ) = (t : ℝ) + 1 / 3) :
    ∃ γ : (B.alg K).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space),
      IsMiddleRep (D := D) (E := BicolouredNet.identity B)
        ((H.upper standard isUpper_standard).comp (φ.left standard).toStarAlgHom)
        ((H.upper standard isUpper_standard).comp (φ.right standard).toStarAlgHom) γ ∧
        ∀ y m, α m = D.black g₀ y → γ y = H.upper standard isUpper_standard m := by
  obtain ⟨σ, hσ, hσ'⟩ := α.exists_inverse hα.1
  have hσα : ∀ m, σ (α m) = m := fun m => congr_elements m hσ
  have hg : g₀.IsPreserving := iff_of_true (fun s t h => show (g₀.toFun s : ℝ) < g₀.toFun t by
    rw [hg₀, hg₀]; linarith [show (s : ℝ) < t from h]) rfl
  let w : NormalStarAlgHom (B.alg K).alg (D.alg standard).alg :=
    (D.black_oriented g₀).toNormalStarAlgHom hg
  refine ⟨(H.upper standard isUpper_standard).comp (σ.comp w).toStarAlgHom,
    ⟨isNormalMap_comp (φ := fun y => (σ.comp w).toStarAlgHom y) (σ.comp w).isNormal
      (H.upper_normal _ _), fun J j g hgj y => ?_, fun J j g hgj y => ?_⟩, fun y m h => ?_⟩
  · show H.upper _ isUpper_standard (σ (D.black g₀ (B.map j y))) =
      H.upper _ isUpper_standard (φ.left standard (D.black g y))
    refine congrArg (H.upper _ _) ((congrArg σ ?_).trans (hσα _))
    rw [hα.2.1, ← D.map_black, ← D.black_comp]
    refine congrArg (fun q => D.black q y) (BlackEmb.ext (funext fun t => Subtype.ext ?_))
    show (g₀.toFun (j t) : ℝ) = -c (-(g.toFun t : ℝ))
    rw [hg₀, hid, hgj, neg_neg]
    rw [hgj]
    linarith [(j t).2.2]
  · show H.upper _ isUpper_standard (σ (D.black g₀ (B.map j y))) =
      H.upper _ isUpper_standard (φ.right standard ((BicolouredNet.identity B).white g y))
    refine congrArg (H.upper _ _) ((congrArg σ ?_).trans (hσα _))
    rw [hα.2.2, ← D.black_comp]
    show _ = D.black _ (B.map _ y)
    rw [← D.black_comp]
    refine congrArg (fun q => D.black q y) (BlackEmb.ext (funext fun t => Subtype.ext ?_))
    show (g₀.toFun (j t) : ℝ) = -c (-(standard.rightPart.sign *
      (standard.rightPart.sign * (g.toFun t : ℝ)) + (unitGap : ℝ)))
    rw [← mul_assoc, sign_mul_sign, one_mul, hg₀, hid, hgj, coe_unitGap]
    · ring
    · rw [hgj, coe_unitGap]
      linarith [(j t).2.2]
  · show H.upper _ isUpper_standard (σ (D.black g₀ y)) = _
    rw [← h, hσα]

end FieldTheoryResults.ConformalNets

end
