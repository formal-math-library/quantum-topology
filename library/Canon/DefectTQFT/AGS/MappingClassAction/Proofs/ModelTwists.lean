import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.BandSign
import Canon.Surface.Wajnryb.Proofs.Relations.Model

/-!
# The twists across the holes of the standard surface

For the orientation of the collar the left-handed twist along the curve across a hole, on the
positive side of the first axis, conjugates the loops behind the hole by the loop across it.

## Main results

* `Canon.StandardSurface.exists_arcTwist`
-/

noncomputable section

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g k : ℕ}

/-- **The twist across a hole.** A homeomorphism in the class of the left-handed twist about the
curve across a hole on the positive side, with its values on the loops. -/
theorem exists_arcTwist (hk : k < g) :
    ∃ (F : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)))
      (a : MulAut (LoopGroup g)),
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) (arcCurve g true hk).range
        (QuotientGroup.mk F) ∧
      (F : Surface g ≃ₜ Surface g).Induces (MonoidHom.id _) a ∧
      (∀ l < g, a ((loops g).x l) = (if k < l then (loops g).s k else 1) * (loops g).x l *
        if k ≤ l then ((loops g).s k)⁻¹ else 1) ∧
      ∀ l < g, a ((loops g).s l) = (if k < l then (loops g).s k else 1) * (loops g).s l *
        if k < l then ((loops g).s k)⁻¹ else 1 := by
  have he := isAnnularBand_arcBand hk true
  refine ⟨toHomeo (bandTwist he (-1)) (isOrientationPreserving_bandTwist he (-1)),
    loopAut (arcTwist g true hk (-1)) (arcTwist_base hk (-1)),
    isLeftDehnTwist_bandTwist he (isOrientationPreserving_arcBand_true hk),
    induces_loopAut (fun _ => rfl) _, fun l hl => ?_, fun l hl => ?_⟩
  · rw [loopAut_apply, (loopAction_arcTwist_front hk (-1) hl).1, zpow_neg_one, inv_inv]
  · rw [loopAut_apply, (loopAction_arcTwist_front hk (-1) hl).2, zpow_neg_one, inv_inv]

end Canon.StandardSurface
