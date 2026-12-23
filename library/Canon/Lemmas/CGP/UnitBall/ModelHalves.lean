/-
The 3-sphere from two copies of a model of the unit ball.
-/
import Canon.Lemmas.CGP.UnitBall.Halves
import Canon.Lemmas.CGP.UnitBall.Model

/-!
# The two halves of the 3-sphere

## Main results

* `CGP.UnitBall.exists_model_halves`: the 3-sphere from two copies of a model of the ball.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Filter

noncomputable section

namespace CGP.UnitBall

/-- **The two halves of the 3-sphere.**  A model of the unit ball and the same model read
backwards glue to the 3-sphere: the first by the reflection of the twisted lift of space, the
second by the lift, and the seam is the equator. -/
theorem exists_model_halves :
    ∃ (B : Model) (φ : ℝ → ℝ) (j₁ : B.W.carrier → (BordismB.sphere 2).carrier)
      (j₂ : B.W.reverse.carrier → (BordismB.sphere 2).carrier),
      ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, 1 / 16 ≤ t → φ t = t) ∧ φ 0 = 0 ∧
      BordismB.IsGluing B.W B.W.reverse (BordismB.sphere 2) j₁ j₂ ∧
      j₁ = (fun p => ballFlip (ballLift (radialTwist φ p))) ∘ B.ι ∧ j₂ = ballLift ∘ B.ι ∧
      ∀ x : (BordismB.sphere 2).carrier, x ∈ range (j₁ ∘ B.W.outEnd) ↔ ballVal x 3 = 0 := by
  obtain ⟨D, hβ, hg, -, ha⟩ := exists_ballCut
  obtain ⟨φ, j₁, hφ, hd, hR, h0, hD, hj₁⟩ := exists_isGluing_ballCut D hβ hg ha
  let B : Model := ⟨D.bordism.reverse, ballMap D, ballInv hg,
    ⟨contMDiff_ballMap hg, injective_ballMap hg, range_ballMap hg, preserves_neg_ballMap hβ hg⟩,
    fun u hu x => ballMap_inCollar_radial hβ ha u hu x, ballInv_ballMap hg,
    fun p hp => (contMDiffAt_ballInv hg hp).contMDiffWithinAt,
    fun p hp => preservesAt_neg_ballInv hβ hg hp⟩
  obtain ⟨hcont, hinj, hcover, hl₁, hl₂, hbic, hin, hout⟩ := hD
  have hglue : BordismB.IsGluing B.W B.W.reverse (BordismB.sphere 2) j₁ D.incl := by
    refine ⟨hcont, hinj, hcover, hl₁, fun w hw => ⟨(hl₂ w hw).1, ?_⟩, hbic, hin, hout⟩
    have h := (hl₂ w hw).2
    have hnn : -(-D.bordism.orientation) = D.bordism.orientation :=
      Manifold.Orientation.ext fun x => neg_neg (D.bordism.orientation.toFun x)
    show (-(-D.bordism.orientation)).PreservesAt (BordismB.sphere 2).orientation D.incl w
    rw [hnn]
    exact h
  refine ⟨B, φ, j₁, D.incl, hφ, hd, hR, h0, hglue, funext hj₁,
    funext fun w => (ballLift_ballMap hg w).symm, fun x => ?_⟩
  have hends : ∀ y, j₁ (B.W.outEnd y) = D.incl (D.bordism.inEnd y) := fun y =>
    (hcover.2 _ _).2 ⟨y, rfl, rfl⟩
  constructor
  · rintro ⟨y, rfl⟩
    show ballVal (j₁ (B.W.outEnd y)) 3 = 0
    have h : D.g (D.incl (D.bordism.inEnd y)) = 0 :=
      D.g_inCollar_zero (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
    rw [hg] at h
    rw [hends]
    have a := (ballg_nonneg_iff _).1 h.ge
    rcases a.lt_or_eq with b | b
    · exact absurd ((ballg_pos_iff _).2 b) (by linarith)
    · exact b
  · intro hx
    have h1 : 0 ≤ ballg x := (ballg_nonneg_iff x).2 hx.le
    have h2 : ¬ 0 < ballg x := fun h => by linarith [(ballg_pos_iff x).1 h]
    obtain ⟨y, hy⟩ := D.exists_inCollar_eq (x := D.point x (by rw [hg]; exact h1))
      (by rw [D.incl_point, hg]; linarith [not_lt.1 h2])
    exact ⟨y, (hends y).trans (congrArg D.incl hy)⟩

end CGP.UnitBall
