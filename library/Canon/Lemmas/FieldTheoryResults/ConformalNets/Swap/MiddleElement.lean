/-
The junction interval of a fusion with an identity defect, read in the collapsed defect.
-/
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionTriangleMiddle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality
import Canon.Lemmas.VonNeumann.NormalHom.Range

/-!
# The junction of a fusion with an identity defect

A collapse that is the identity from `-2/3` on does not move a short interval across the junction
of a fusion with an identity defect. So such an interval acts on a sector above the fusion as the
white interval moved by `-1/3` does, pulled back along the collapse.

## Main results

* `FieldTheoryResults.ConformalNets.exists_middleRep_collapse`: the action of the junction interval.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {D F F' : BicolouredNet A B}

/-- **The junction interval through a collapse.** -/
theorem exists_middleRep_collapse {c : ℝ → ℝ} {hc : IsGapCollapse c}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg} (hα : IsCollapseHom φ hc α)
    (H : Sector F F') {K : Interval} (hlo : -(1 / 3) < K.lo) (g₀ : WhiteEmb K standard)
    (hg₀ : ∀ t, (g₀.toFun t : ℝ) = (t : ℝ) - 1 / 3) :
    ∃ γ : (A.alg K).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space),
      IsMiddleRep (D := BicolouredNet.identity A) (E := D)
        ((H.upper standard isUpper_standard).comp (φ.left standard).toStarAlgHom)
        ((H.upper standard isUpper_standard).comp (φ.right standard).toStarAlgHom) γ ∧
        ∀ y m, α m = D.white g₀ y → γ y = H.upper standard isUpper_standard m := by
  obtain ⟨σ, hσ, hσ'⟩ := α.exists_inverse hα.1
  have hσα : ∀ m, σ (α m) = m := fun m => congr_elements m hσ
  have hg : g₀.IsPreserving := iff_of_true (fun s t h => show (g₀.toFun s : ℝ) < g₀.toFun t by
    rw [hg₀, hg₀]; exact sub_lt_sub_right (show (s : ℝ) < t from h) _) rfl
  let w : NormalStarAlgHom (A.alg K).alg (D.alg standard).alg :=
    (D.white_oriented g₀).toNormalStarAlgHom hg
  refine ⟨(H.upper standard isUpper_standard).comp (σ.comp w).toStarAlgHom,
    ⟨isNormalMap_comp (φ := fun y => (σ.comp w).toStarAlgHom y) (σ.comp w).isNormal
      (H.upper_normal _ _), fun J j g hgj y => ?_, fun J j g hgj y => ?_⟩, fun y m h => ?_⟩
  · show H.upper _ isUpper_standard (σ (D.white g₀ (A.map j y))) =
      H.upper _ isUpper_standard (φ.left standard ((BicolouredNet.identity A).black g y))
    refine congrArg (H.upper _ _) ((congrArg σ ?_).trans (hσα _))
    rw [hα.2.1, ← D.white_comp]
    show _ = D.white _ (A.map _ y)
    rw [← D.white_comp]
    refine congrArg (fun q => D.white q y) (WhiteEmb.ext (funext fun t => Subtype.ext ?_))
    show (g₀.toFun (j t) : ℝ) = c (standard.leftPart.sign *
      (standard.leftPart.sign * (g.toFun t : ℝ)) + -(unitGap : ℝ))
    rw [← mul_assoc, sign_mul_sign, one_mul, hg₀, hid, hgj, coe_unitGap]
    · ring
    · rw [hgj, coe_unitGap]
      linarith [(j t).2.1]
  · show H.upper _ isUpper_standard (σ (D.white g₀ (A.map j y))) =
      H.upper _ isUpper_standard (φ.right standard (D.white g y))
    refine congrArg (H.upper _ _) ((congrArg σ ?_).trans (hσα _))
    rw [hα.2.2, ← D.map_white, ← D.white_comp]
    refine congrArg (fun q => D.white q y) (WhiteEmb.ext (funext fun t => Subtype.ext ?_))
    show (g₀.toFun (j t) : ℝ) = c (g.toFun t)
    rw [hg₀, hid, hgj]
    rw [hgj]
    linarith [(j t).2.1]
  · show H.upper _ isUpper_standard (σ (D.white g₀ y)) = _
    rw [← h, hσα]

end FieldTheoryResults.ConformalNets

end
