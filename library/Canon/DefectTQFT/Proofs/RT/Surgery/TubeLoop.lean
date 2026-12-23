/-
The new core of a surgery as a loop with coordinates.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.LoopChart
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeColours

/-!
# The new core as a loop

The coordinates about the new core of a surgery in a plane disc about it, scaled and turned a
quarter, and any loop coordinates run backwards.

## Main definitions

* `DefectTQFT.RT.TubeSurgery.tubeLoop Sg R c`: the coordinates, at the scale `R`, from the angle
  `c` on.
* `DefectTQFT.RT.reverseLoop T`: coordinates run backwards.

## Main results

* `DefectTQFT.RT.TubeSurgery.isLoopCoords_tubeLoop`, `DefectTQFT.RT.IsLoopCoords.reverse`: both
  are coordinates about a loop.
* `DefectTQFT.RT.TubeSurgery.coreFigure_turnedTube`: the core is the loop.
* `DefectTQFT.RT.IsLoopCoords.loopArc_reverse`: an arc backwards has the opposite sign.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning RibbonGraphB Set Function
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.RT

section Reverse

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
  {T : ℝ × ℝ × ℝ → X}

/-- The loop run backwards, with the same framing. -/
def reverseLoop (T : ℝ × ℝ × ℝ → X) (p : ℝ × ℝ × ℝ) : X :=
  T (-p.1, p.2.1, -p.2.2)

/-- The linear change of coordinates of a loop run backwards. -/
def reverseLinear : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))

theorem reverseLinear_apply (p : ℝ × ℝ × ℝ) : reverseLinear p = (-p.1, p.2.1, -p.2.2) :=
  rfl

/-- Backwards they are coordinates still. -/
theorem IsLoopCoords.reverse (hT : IsLoopCoords o T) : IsLoopCoords o (reverseLoop T) where
  contMDiff := hT.contMDiff.comp reverseLinear.contDiff.contMDiff
  preservesAt p := by
    refine (hT.preservesAt (reverseLinear p)).comp (preservesAt_space_of_det3_pos ?_)
      (hT.contMDiff.mdifferentiableAt (by simp))
      reverseLinear.differentiableAt.mdifferentiableAt
    rw [reverseLinear.fderiv]
    simp [reverseLinear_apply, det3]
  eq_iff p q := by
    rw [reverseLoop, reverseLoop, hT.eq_iff, Real.Angle.coe_neg, Real.Angle.coe_neg, neg_inj,
      Prod.mk.injEq, neg_inj]
    simp [Prod.ext_iff]

/-- **An arc run backwards has the opposite sign.** -/
theorem IsLoopCoords.loopArc_reverse {C : Type u} (hT : IsLoopCoords o T) (x : C) (s : Bool)
    (J : Set Real.Angle) :
    loopArc (reverseLoop T) (x, s) J = loopArc T (x, !s) (Neg.neg '' J) := by
  have hv : ∀ θ : ℝ, loopTangent (reverseLoop T) θ = -loopTangent T (-θ) ∧
      loopNormal (reverseLoop T) θ = loopNormal T (-θ) := fun θ => by
    have h : ∀ w, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (reverseLoop T) (θ, 0, 0) w :
        EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (-θ, 0, 0) (reverseLinear w) := fun w => by
      rw [show reverseLoop T = T ∘ reverseLinear from rfl,
        mfderiv_comp ((θ, 0, 0) : ℝ × ℝ × ℝ) (hT.contMDiff.mdifferentiableAt (by simp))
          reverseLinear.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        reverseLinear.fderiv, show reverseLinear ((θ, 0, 0) : ℝ × ℝ × ℝ) = (-θ, 0, 0) by
          simp [reverseLinear_apply]]
      rfl
    refine ⟨(h _).trans ?_, (h _).trans ?_⟩
    · rw [show reverseLinear ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ), (0 : ℝ)) by
        simp [reverseLinear_apply]]
      exact map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (-θ, 0, 0)) _
    · rw [show reverseLinear ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by
        simp [reverseLinear_apply]]
      rfl
  have hs : outward (!s) = -outward s := by cases s <;> simp [outward]
  have hp : ∀ θ : ℝ, reverseLoop T (θ, 0, 0) = T (-θ, 0, 0) := fun θ => by simp [reverseLoop]
  ext z
  constructor
  · rintro ⟨θ, hθ, a, ha, b, hb, c, rfl⟩
    refine ⟨-θ, ⟨_, hθ, (Real.Angle.coe_neg θ).symm⟩, a, ha, b, hb, -c, ?_⟩
    rw [(hv θ).1, (hv θ).2]
    refine figurePoint_ext (hp θ) ?_ ?_ _ <;> simp [hs]
  · rintro ⟨θ, ⟨J', hJ, e⟩, a, ha, b, hb, c, rfl⟩
    refine ⟨-θ, by rw [Real.Angle.coe_neg, ← e, neg_neg]; exact hJ, a, ha, b, hb, -c, ?_⟩
    rw [(hv (-θ)).1, (hv (-θ)).2, neg_neg]
    refine (figurePoint_ext ((hp (-θ)).trans (by rw [neg_neg])) ?_ ?_ _).symm <;> simp [hs]

end Reverse

namespace TubeSurgery

variable {S T : ClosedOrientedManifold 2} {W : BordismB S T} {τ : Circle × ℂ → W.carrier}
  (Sg : TubeSurgery W τ)

/-- The coordinates about the new core at the scale `R`, from the angle `c` on: the plane disc
turned a quarter. -/
def tubeLoop (R c : ℝ) (p : ℝ × ℝ × ℝ) : Sg.manifold.carrier :=
  Sg.newTube (Circle.exp (p.1 + c), ⟨-(R * p.2.2), -(R * p.2.1)⟩)

theorem tubeLoop_eq (R c : ℝ) (p : ℝ × ℝ × ℝ) :
    Sg.tubeLoop R c p =
      Sg.turnedTube (-(Real.pi / 2)) (Circle.exp (p.1 + c), ⟨R * p.2.1, R * p.2.2⟩) := by
  refine congrArg Sg.newTube (Prod.ext rfl (Complex.ext ?_ ?_))
  · simp [Circle.coe_exp]
  · simp [Circle.coe_exp]

theorem contMDiff_turned_cover (a : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      fun p : ℝ × ℝ × ℝ => Sg.turnedTube a (Circle.exp p.1, ⟨p.2.1, p.2.2⟩) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (⟨q.2.1, q.2.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)
  exact (Sg.contMDiff_turnedTube a).comp ((contMDiff_circleExp.comp
    (contDiff_fst : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1).contMDiff).prodMk h.contMDiff)

/-- **They are coordinates about a loop.** -/
theorem isLoopCoords_tubeLoop {R : ℝ} (hR : 0 < R) (c : ℝ) :
    IsLoopCoords Sg.manifold.orientation (Sg.tubeLoop R c) := by
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((R • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (R • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => A p + (c, 0, 0)
  have hF : ContDiff ℝ ∞ F := A.contDiff.add contDiff_const
  have e : Sg.tubeLoop R c =
      (fun p : ℝ × ℝ × ℝ => Sg.turnedTube (-(Real.pi / 2))
        (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) ∘ F :=
    funext fun p => (Sg.tubeLoop_eq R c p).trans (by simp [F, A])
  refine ⟨e ▸ (Sg.contMDiff_turned_cover _).comp hF.contMDiff, fun p => ?_, fun p q => ?_⟩
  · rw [e]
    refine (Sg.preservesAt_turnedTube _ _).comp (preservesAt_space_of_det3_pos ?_)
      ((Sg.contMDiff_turned_cover _).mdifferentiableAt (by simp))
      (hF.differentiable (by simp) p).mdifferentiableAt
    rw [show fderiv ℝ F p = A from (A.hasFDerivAt.add_const _).fderiv]
    simp [A, det3]
    positivity
  · rw [tubeLoop, tubeLoop, Sg.isOpenEmbedding_newTube.injective.eq_iff, Prod.mk.injEq,
      Complex.ext_iff, Circle.exp_eq_exp, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    simp only [neg_inj, mul_eq_mul_left_iff, hR.ne', or_false]
    constructor
    · rintro ⟨⟨m, hm⟩, h1, h2⟩
      exact ⟨⟨m, by linarith⟩, Prod.ext h2 h1⟩
    · rintro ⟨⟨m, hm⟩, h⟩
      exact ⟨⟨m, by linarith⟩, by rw [h], by rw [h]⟩

/-- **The core is the loop.** -/
theorem coreFigure_turnedTube {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {R : ℝ} (hR : 0 < R) (c : ℝ) (x : C) :
    Spanning.coreFigure (Sg.turnedTube (-(Real.pi / 2))) x =
      (loopArc (Sg.tubeLoop R c) (x, true) univ, ∅) := by
  set τ' := Sg.turnedTube (-(Real.pi / 2))
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℂ :=
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (R • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let F : ℝ × ℝ × ℝ → ℝ × ℂ := fun p => L p + (c / (2 * Real.pi), 0)
  have e : Sg.tubeLoop R c = (τ' ∘ Canon.Link.tubeCover) ∘ F := funext fun p => by
    rw [Sg.tubeLoop_eq]
    refine congrArg τ' (Prod.ext (congrArg Circle.exp ?_) ?_)
    · simp [F, L]
      field_simp
    · simp [F, L, Canon.Link.tubeCover, Complex.ext_iff]
  have hcov : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) ∞ (τ' ∘ Canon.Link.tubeCover) := by
    have h : (τ' ∘ Canon.Link.tubeCover) =
        fun q : ℝ × ℂ => τ' (Circle.exp (2 * Real.pi * q.1), q.2) := rfl
    rw [h]
    exact (Sg.contMDiff_turnedTube _).comp ((contMDiff_circleExp.comp
      (show ContDiff ℝ ∞ fun q : ℝ × ℂ => 2 * Real.pi * q.1 by fun_prop).contMDiff).prodMk
        (contDiff_snd : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2).contMDiff)
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)),
      ∀ s, M s = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ' ∘ Canon.Link.tubeCover) (s, 0) :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ θ : ℝ, ∀ w, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Sg.tubeLoop R c) (θ, 0, 0) w :
      EuclideanSpace ℝ (Fin (2 + 1))) = M ((θ + c) / (2 * Real.pi)) (L w) := fun θ w => by
    have hFd : HasFDerivAt F L (θ, 0, 0) := L.hasFDerivAt.add_const _
    rw [hM, e, mfderiv_comp ((θ, 0, 0) : ℝ × ℝ × ℝ) (hcov.mdifferentiableAt (by simp))
      hFd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hFd.fderiv,
      show F (θ, 0, 0) = ((θ + c) / (2 * Real.pi), 0) from Prod.ext (by simp [F, L]; ring)
        (by simp [F, L, Complex.ext_iff])]
    rfl
  have hv : ∀ θ : ℝ, loopTangent (Sg.tubeLoop R c) θ =
        (2 * Real.pi)⁻¹ • M ((θ + c) / (2 * Real.pi)) ((1 : ℝ), (0 : ℂ)) ∧
      loopNormal (Sg.tubeLoop R c) θ = R • M ((θ + c) / (2 * Real.pi)) ((0 : ℝ), (1 : ℂ)) := by
    refine fun θ => ⟨(hd θ _).trans ?_, (hd θ _).trans ?_⟩
    · rw [show L ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (2 * Real.pi)⁻¹ • ((1 : ℝ), (0 : ℂ)) by
        simp [L, Complex.ext_iff], map_smul]
    · rw [show L ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = R • ((0 : ℝ), (1 : ℂ)) by
        simp [L, Complex.ext_iff], map_smul]
  have hpt : ∀ θ : ℝ, Sg.tubeLoop R c (θ, 0, 0) =
      τ' (Canon.Link.tubeCover ((θ + c) / (2 * Real.pi), 0)) := fun θ => by
    rw [e]
    refine congrArg (τ' ∘ Canon.Link.tubeCover) (Prod.ext ?_ ?_)
    · simp [F, L]
      ring
    · simp [F, L, Complex.ext_iff]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨s, a, ha, b, hb, w, rfl⟩
    refine ⟨2 * Real.pi * s - c, mem_univ _, 2 * Real.pi * a, by positivity, b / R,
      div_pos hb hR, 2 * Real.pi * w, ?_⟩
    have es : (2 * Real.pi * s - c + c) / (2 * Real.pi) = s := by field_simp; ring
    obtain ⟨e1, e2⟩ := hv (2 * Real.pi * s - c)
    rw [es] at e1 e2
    refine figurePoint_ext (by rw [hpt, es]) ?_ ?_ _
    · rw [← hM, e1]
      change a • M s (1, 0) = (2 * Real.pi * a * outward true) • (2 * Real.pi)⁻¹ • M s (1, 0)
      rw [smul_smul]
      simp [outward]
      field_simp
    · rw [← hM, e1, e2]
      change b • M s (0, 1) + w • M s (1, 0) =
        (b / R) • R • M s (0, 1) + (2 * Real.pi * w) • (2 * Real.pi)⁻¹ • M s (1, 0)
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ hR.ne']
      field_simp
  · rintro ⟨θ, -, a, ha, b, hb, w, rfl⟩
    obtain ⟨e1, e2⟩ := hv θ
    refine ⟨(θ + c) / (2 * Real.pi), a * (2 * Real.pi)⁻¹, by positivity, b * R, by positivity,
      w * (2 * Real.pi)⁻¹, figurePoint_ext (hpt θ) ?_ ?_ _⟩
    · rw [← hM, e1]
      change (a * outward true) • (2 * Real.pi)⁻¹ • M _ (1, 0) =
        (a * (2 * Real.pi)⁻¹) • M _ (1, 0)
      rw [smul_smul]
      simp [outward]
    · rw [← hM, e1, e2]
      change b • R • M _ (0, 1) + w • (2 * Real.pi)⁻¹ • M _ (1, 0) =
        (b * R) • M _ (0, 1) + (w * (2 * Real.pi)⁻¹) • M _ (1, 0)
      rw [smul_smul, smul_smul]

end TubeSurgery

end DefectTQFT.RT

end
