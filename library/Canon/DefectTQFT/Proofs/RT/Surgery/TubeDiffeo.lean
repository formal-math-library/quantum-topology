/-
Diffeomorphisms of a bordism supported in a tube, and the two twists of a solid torus.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Move
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Diffeomorphisms supported in a tube

A diffeomorphism of the open solid torus that is the identity far from the axis, read in a tube
in the interior of a bordism, is an equivalence of the bordism.  The turns of the disc and of the
circle near the axis are such diffeomorphisms; the exchange of the circles carries one to the
other.

## Main definitions

* `DefectTQFT.RT.discTwist ρ a`, `DefectTQFT.RT.circleTwist ρ a`: the two twists.

## Main results

* `DefectTQFT.RT.exists_tubeDiffeo`: the diffeomorphism of the bordism.
* `DefectTQFT.RT.exchangeCircles_circleTwist`: the exchange of the circles carries the turn of
  the circle to the turn of the disc.
-/

open Set Function Real BordismB
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.RT

variable {S T : ClosedOrientedManifold 2} {B : BordismB S T}

/-- **A diffeomorphism of the solid torus with compact support, read in a tube**, is an
equivalence of the bordism. -/
theorem exists_tubeDiffeo {τ : Circle × ℂ → B.carrier} (he : Topology.IsOpenEmbedding τ)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ τ)
    (hint : ∀ p, (𝓡∂ (2 + 1)).IsInteriorPoint (τ p)) {Φ : Circle × ℂ → Circle × ℂ}
    (hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Φ) (hb : Bijective Φ)
    (hd : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Φ p)) {r : ℝ}
    (hfix : ∀ p, r ≤ ‖p.2‖ → Φ p = p) :
    ∃ H : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv B B H ∧ (∀ p, H (τ p) = τ (Φ p)) ∧
        ∀ x ∉ τ '' (univ ×ˢ Metric.closedBall 0 r), H x = x := by
  set K : Set (Circle × ℂ) := univ ×ˢ Metric.closedBall 0 r
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 r)
  have hoff : ∀ p ∉ K, Φ p = p := fun p hp => hfix p
    (le_of_lt (not_le.1 fun h => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩))
  obtain ⟨F, -, hF, -, hF'⟩ := Canon.exists_diffeomorph_extend (P := ℝ) he hl.contMDiff
    (fun p => ((hl p).mfderivToContinuousLinearEquiv (by simp)).bijective) (g := fun _ => Φ)
    (hs.comp contMDiff_snd) (fun _ => hb) (fun _ => hd) hK (fun _ => hoff)
  refine ⟨F 0, ?_, hF 0, hF' 0⟩
  have hK' : IsCompact (τ '' K) := hK.image he.continuous
  obtain ⟨w, hw⟩ : ∃ w : ℂ, r < ‖w‖ :=
    ⟨((|r| + 1 : ℝ) : ℂ), (lt_add_one r).trans_le <| by
      rw [Complex.norm_real, norm_of_nonneg (by positivity)]
      linarith [le_abs_self r]⟩
  refine DGGPR.isBordismEquiv_of_eq_off (F 0) ?_ hK' ?_ (hF' 0)
  · refine Manifold.Orientation.preserves_diffeomorph_of_eq_off (n := ∞) (by simp) _ (F 0)
      (D := range τ) ?_ hK'.isClosed (image_subset_range _ _) (hF' 0) (x₀ := τ (1, w))
      (mem_range_self _) ?_
    · exact isPreconnected_range he.continuous
    · rintro ⟨p, hp, e⟩
      rw [he.injective e] at hp
      exact hw.not_ge (mem_closedBall_zero_iff.1 hp.2)
  · rintro _ ⟨p, -, rfl⟩
    exact hint p

/-- `1` for `‖w‖ ≤ 2 ρ`, `0` for `3 ρ ≤ ‖w‖`, smooth. -/
def turnCutoff (ρ : ℝ) (w : ℂ) : ℝ :=
  smoothTransition ((9 * ρ ^ 2 - ‖w‖ ^ 2) / (5 * ρ ^ 2))

/-- The disc turned by `a` near the axis. -/
def discTwist (ρ a : ℝ) (p : Circle × ℂ) : Circle × ℂ :=
  (p.1, Circle.exp (a * turnCutoff ρ p.2) * p.2)

/-- The circle turned by `a` near the axis. -/
def circleTwist (ρ a : ℝ) (p : Circle × ℂ) : Circle × ℂ :=
  (p.1 * Circle.exp (a * turnCutoff ρ p.2), p.2)

variable {ρ : ℝ}

theorem turnCutoff_of_le (hρ : 0 < ρ) {w : ℂ} (hw : ‖w‖ ≤ 2 * ρ) : turnCutoff ρ w = 1 := by
  refine smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul hw hw (norm_nonneg w) (by linarith)]

theorem turnCutoff_of_ge (hρ : 0 < ρ) {w : ℂ} (hw : 3 * ρ ≤ ‖w‖) : turnCutoff ρ w = 0 := by
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  nlinarith [mul_le_mul hw hw (by linarith) (norm_nonneg w)]

theorem contDiff_turnCutoff (ρ : ℝ) : ContDiff ℝ ∞ (turnCutoff ρ) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem contMDiff_circleExp_turnCutoff (ρ a : ℝ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
      fun p : Circle × ℂ => Circle.exp (a * turnCutoff ρ p.2) :=
  contMDiff_circleExp.comp
    ((contDiff_const.mul (contDiff_turnCutoff ρ)).contMDiff.comp contMDiff_snd)

theorem contMDiff_discTwist (ρ a : ℝ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (discTwist ρ a) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : Circle × ℂ => ((Circle.exp (a * turnCutoff ρ p.2) : Circle) : ℂ) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (contMDiff_circleExp_turnCutoff ρ a)
  exact contMDiff_fst.prodMk ((contDiff_mul.contMDiff).comp (h.prodMk_space contMDiff_snd))

theorem contMDiff_circleTwist (ρ a : ℝ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (circleTwist ρ a) :=
  (contMDiff_fst.mul (contMDiff_circleExp_turnCutoff ρ a)).prodMk contMDiff_snd

theorem turnCutoff_circle_mul (ρ : ℝ) (z : Circle) (w : ℂ) :
    turnCutoff ρ (z * w) = turnCutoff ρ w := by
  simp [turnCutoff, Circle.norm_coe]

theorem discTwist_neg (ρ a : ℝ) (p : Circle × ℂ) : discTwist ρ (-a) (discTwist ρ a p) = p := by
  refine Prod.ext rfl ?_
  simp only [discTwist, turnCutoff_circle_mul, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  simp

theorem circleTwist_neg (ρ a : ℝ) (p : Circle × ℂ) :
    circleTwist ρ (-a) (circleTwist ρ a p) = p := by
  refine Prod.ext ?_ rfl
  simp only [circleTwist, mul_assoc, ← Circle.exp_add]
  simp

theorem bijective_discTwist (ρ a : ℝ) : Bijective (discTwist ρ a) :=
  bijective_iff_has_inverse.2
    ⟨discTwist ρ (-a), discTwist_neg ρ a, fun p => by simpa using discTwist_neg ρ (-a) p⟩

theorem bijective_circleTwist (ρ a : ℝ) : Bijective (circleTwist ρ a) :=
  bijective_iff_has_inverse.2
    ⟨circleTwist ρ (-a), circleTwist_neg ρ a, fun p => by simpa using circleTwist_neg ρ (-a) p⟩

theorem bijective_mfderiv_discTwist (ρ a : ℝ) (p : Circle × ℂ) :
    Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (discTwist ρ a) p) :=
  let Φ : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    { toFun := discTwist ρ a
      invFun := discTwist ρ (-a)
      left_inv := discTwist_neg ρ a
      right_inv := fun p => by simpa using discTwist_neg ρ (-a) p
      contMDiff_toFun := contMDiff_discTwist ρ a
      contMDiff_invFun := contMDiff_discTwist ρ (-a) }
  ((Φ.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).bijective

theorem bijective_mfderiv_circleTwist (ρ a : ℝ) (p : Circle × ℂ) :
    Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (circleTwist ρ a) p) :=
  let Φ : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    { toFun := circleTwist ρ a
      invFun := circleTwist ρ (-a)
      left_inv := circleTwist_neg ρ a
      right_inv := fun p => by simpa using circleTwist_neg ρ (-a) p
      contMDiff_toFun := contMDiff_circleTwist ρ a
      contMDiff_invFun := contMDiff_circleTwist ρ (-a) }
  ((Φ.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).bijective

theorem discTwist_of_ge (hρ : 0 < ρ) (a : ℝ) {p : Circle × ℂ} (hp : 3 * ρ ≤ ‖p.2‖) :
    discTwist ρ a p = p := by
  simp [discTwist, turnCutoff_of_ge hρ hp]

theorem circleTwist_of_ge (hρ : 0 < ρ) (a : ℝ) {p : Circle × ℂ} (hp : 3 * ρ ≤ ‖p.2‖) :
    circleTwist ρ a p = p := by
  simp [circleTwist, turnCutoff_of_ge hρ hp]

/-- **The exchange of the circles carries the turn of the circle to the turn of the disc.** -/
theorem exchangeCircles_circleTwist (ρ a : ℝ) (p : Circle × ℂ) :
    Canon.exchangeCircles (circleTwist ρ a p) = discTwist ρ a (Canon.exchangeCircles p) := by
  refine Prod.ext rfl ?_
  simp only [Canon.exchangeCircles, circleTwist, discTwist, Circle.coe_mul]
  have h : turnCutoff ρ ((‖p.2‖ : ℂ) * p.1) = turnCutoff ρ p.2 := by
    simp [turnCutoff, Circle.norm_coe]
  rw [h]
  ring

end DefectTQFT.RT

end
