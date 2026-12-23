/-
The balls of the two-point sphere, their diameters read in the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.InnerSpace
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OuterGraph
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.InnerMotion

/-!
# The balls read in the drawing

Moved within itself, a round ball fills a side of the shell so that it continues the radial
collar of that side and its diameter and coupon lie in the coordinates of the drawing, the
diameter framed along the framing of the drawing there.

## Main results

* `DefectTQFT.FRS.SphereSketch.ballReading_innerCoord`: away from the centre a point of a ball
  is a point of the drawing.
* `DefectTQFT.FRS.SphereSketch.exists_ballReading`: the two balls.
-/

open Set Function Filter Real RibbonGraphB
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near isLocalDiffeomorph_near)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

theorem ofSpace_eq_planePt {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) (hx : 0 < √(sqLength p) + p.1) :
    ofSpace p = planePt (p.2.1 / (√(sqLength p) + p.1), p.2.2 / (√(sqLength p) + p.1)) := by
  have h1 := sq_sqrt (sqLength_pos hp).le
  refine (ofSpace_eq_ofSpace (sqLength_pos hp) (c := 2 / (√(sqLength p) + p.1)) (by positivity)
    ?_).symm
  generalize √(sqLength p) = r at h1 hx ⊢
  simp only [sqLength] at h1
  ext <;> simp only [planeSpace, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
  linear_combination h1

/-- **Away from the centre and the negative first axis a point of a ball is a point of the
drawing.** -/
theorem ballReading_innerCoord (above : Bool) {p : ℝ × ℝ × ℝ} (hr : 1 / 20 ≤ √(sqLength p))
    (hx : 0 < √(sqLength p) + p.1) :
    ballReading above p = near (drawingSpace (innerCoord above p)) := by
  have hp : p ≠ 0 := by
    rintro rfl
    norm_num [sqLength] at hr
  rw [ballReading_of_ne above hp, innerSpace, innerTurn_apply above hp, drawingSpace_eq,
    innerHeight_of_ge above hr, ofSpace_eq_planePt hp hx, sideFlip_planePt, translateFun_planePt]
  refine congrArg (fun w => near (Knot.coords3
    (cylinderSpace (planePt w, side above * innerLevel √(sqLength p))))) ?_
  simp only [innerCoord, planeTilt_apply, shift, slot, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;> ring

/-- The coupon in the ball is the coupon in the drawing. -/
theorem innerCoord_innerRay (above : Bool) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    let p := innerRay (δ * (q.1 - 1 / 2)) ((1 - 2 * q.2) / 100)
    1 / 20 ≤ √(sqLength p) ∧ 0 < √(sqLength p) + p.1 ∧
      innerCoord above p = innerSquare above δ q := by
  intro p
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  set x := δ * (q.1 - 1 / 2) with hx
  set ζ := (1 - 2 * q.2) / 100 with hζ
  have hxb : |x| ≤ 1 / 2 := by
    rw [hx, abs_mul, abs_of_pos hδ.1]
    calc δ * |q.1 - 1 / 2| ≤ 1 * (1 / 2) :=
          mul_le_mul hδ.2.le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  obtain ⟨hx1, hx2⟩ := abs_le.1 hxb
  set N := 1 + (1 - 2 * x) ^ 2 with hN
  have hN0 : 0 < N := by positivity
  set R := 1 / 2 + ζ - x / 10 with hR
  have hR0 : 2 / 5 ≤ R ∧ R ≤ 3 / 5 := by
    constructor <;> (simp only [hR, hζ]; linarith)
  have hp : p = (R / N) • planeSpace (0, 1 - 2 * x) := rfl
  have hl : √(sqLength p) = R := by
    rw [hp, show sqLength ((R / N) • planeSpace (0, 1 - 2 * x)) =
        (R / N) ^ 2 * sqLength (planeSpace (0, 1 - 2 * x)) by
      simp only [sqLength, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring, sqLength_planeSpace,
      show (1 + ((0, 1 - 2 * x) : ℝ × ℝ).1 ^ 2 + ((0, 1 - 2 * x) : ℝ × ℝ).2 ^ 2) = N by simp [hN],
      div_pow, div_mul_cancel₀ _ (by positivity), sqrt_sq (by linarith)]
  have hp1 : √(sqLength p) + p.1 = 2 * R / N := by
    rw [hl, hp]
    simp only [planeSpace, Prod.smul_fst, smul_eq_mul]
    field_simp
    rw [hN]
    ring
  refine ⟨by linarith, hp1 ▸ div_pos (by linarith) hN0, ?_⟩
  have ha : innerSlide (innerLevel R) = 0 := innerSlide_of_le (by
    rw [innerLevel_of_le (by linarith)]
    linarith)
  have hL : innerLevel R = squareLevel δ q := by
    rw [innerLevel_of_le (by linarith), squareLevel, hR, hζ, hx]
    ring
  have hz : p.2.2 / (√(sqLength p) + p.1) = 1 - 2 * x := by
    rw [hp1, hp]
    simp only [planeSpace, Prod.smul_snd, smul_eq_mul]
    field_simp
    rw [mul_div_cancel_left₀ _ ((show (0 : ℝ) < R by linarith).ne')]
  have hy : p.2.1 = 0 := by simp [hp, planeSpace]
  simp only [innerCoord, innerSquare]
  rw [hy, hz, hl, ha, hL]
  simp [hx]

/-- Around the pushed diameter the reading is the drawing. -/
theorem ballReading_eventuallyEq_pushed (above : Bool) (w : ℝ) :
    ballReading above =ᶠ[𝓝 (innerPush w, 0, w)] near ∘ drawingSpace ∘ innerCoord above := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ => √(sqLength p) := by
    simp only [sqLength]
    fun_prop
  have hs : √(sqLength (innerPush w, 0, w)) = innerRadius w := by simp [sqLength, innerRadius]
  filter_upwards [(hc.tendsto _).eventually (eventually_gt_nhds
      (hs.symm ▸ one_div_twenty_lt_innerRadius w)),
    ((hc.add continuous_fst).tendsto _).eventually (eventually_gt_nhds
      (show 0 < √(sqLength (innerPush w, 0, w)) + innerPush w by
        rw [hs]; exact innerRadius_add_innerPush_pos _))] with p h1 h2
  exact ballReading_innerCoord above h1.le h2

theorem ballReading_pushed (above : Bool) (w : ℝ) :
    ballReading above (innerPush w, 0, w) = near (drawingSpace (innerPoint above w)) := by
  rw [(ballReading_eventuallyEq_pushed above w).eq_of_nhds, comp_apply, comp_apply,
    innerCoord_pushed]

/-- A map into the drawing moves vectors into those of the drawing. -/
theorem mfderiv_drawing_comp {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (near ∘ drawingSpace ∘ f) p v :
      EuclideanSpace ℝ (Fin (2 + 1))) = readVec (f p) (fderiv ℝ f p v) := by
  refine (mfderiv_comp_apply (g := near ∘ drawingSpace) (f := f) p
    ((isLocalDiffeomorph_near.mdifferentiable (by simp) _).comp _
      ((contDiff_drawingSpace.differentiable (by simp)) _).mdifferentiableAt)
    hf.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  exact readVec_eq _ _

/-- The reading moves the second axis to the framing. -/
theorem mfderiv_ballReading_across (above : Bool) (w : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballReading above) (innerPush w, 0, w)
      ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      readVec (innerPoint above w) ((innerRadius w + innerPush w)⁻¹ • innerFrame above) := by
  have hr : 0 < innerPush w ^ 2 + w ^ 2 := sqrt_pos.1 (innerRadius_pos w)
  have hl : 0 < sqLength (innerPush w, 0, w) := by simpa [sqLength] using hr
  have hs : √(sqLength (innerPush w, 0, w)) = innerRadius w := by simp [sqLength, innerRadius]
  have hC : DifferentiableAt ℝ (innerCoord above) (innerPush w, 0, w) :=
    (contDiffAt_innerCoord above hl
      (by rw [hs]; exact innerRadius_add_innerPush_pos _)).differentiableAt (by simp)
  have hγ : HasDerivAt (fun t : ℝ => (innerPush w, t, w)) (0, 1, 0) 0 :=
    (hasDerivAt_const 0 _).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 _))
  have hv : fderiv ℝ (innerCoord above) (innerPush w, 0, w) (0, 1, 0) =
      (innerRadius w + innerPush w)⁻¹ • innerFrame above :=
    (HasFDerivAt.comp_hasDerivAt (l := innerCoord above) 0 hC.hasFDerivAt hγ).unique
      (hasDerivAt_innerCoord_across above hr (innerRadius_add_innerPush_pos w))
  refine (DFunLike.congr_fun (ballReading_eventuallyEq_pushed above w).mfderiv_eq _).trans
    ((mfderiv_drawing_comp hC _).trans ?_)
  rw [hv, innerCoord_pushed]

/-- Near the sphere the reading runs along the collar of the side. -/
theorem ballReading_collar (above : Bool) (y : S2) {u : ℝ} (hu : |u| ≤ 1 / 1000) :
    ballReading above ((1 - u) • spherePos y) =
      near (Knot.coords3 (sideCollar above (y, u))) := by
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hl : sqLength ((1 - u) • spherePos y) = (1 - u) ^ 2 := by
    have h1 := sqLength_spherePos y
    simp only [sqLength] at h1 ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (1 - u) ^ 2 * h1
  have hs : √(sqLength ((1 - u) • spherePos y)) = 1 - u := by rw [hl, sqrt_sq (by linarith)]
  have hp : (1 - u) • spherePos y ≠ 0 := fun e => by
    rw [e] at hs
    norm_num [sqLength] at hs
    linarith
  have hy : ofSpace ((1 - u) • spherePos y) = y :=
    (ofSpace_eq_ofSpace (show 0 < sqLength (spherePos y) by rw [sqLength_spherePos]; exact one_pos)
      (show (0 : ℝ) < 1 - u by linarith) rfl).trans (ofSpace_spherePos y)
  rw [ballReading_of_ne above hp, innerSpace, innerTurn_apply above hp, hs, hy,
    innerHeight_of_ge above (by linarith), innerLevel_of_ge (by linarith),
    innerSlide_of_ge (by linarith), sideCollar_eq, slid_of_le (by linarith),
    show 1 - (2 * (1 - u) - 1) = 2 * u by ring, show 2 * (1 - u) - 1 = 1 - 2 * u by ring]

/-- **The balls read in the drawing.** -/
theorem exists_ballReading :
    ∃ (J : Bool → ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier) (g : ℝ → ℝ) (N : Set (ℝ × ℝ × ℝ)),
      ∃ δ ∈ Ioo (0 : ℝ) 1, (IsOpen N ∧ roundBall ⊆ N) ∧
      (ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧ (∀ z, 49 / 50 ≤ |z| → g z = z) ∧
        g (-(1 / 4)) = 49 / 100 ∧ g (1 / 4) = 51 / 100) ∧
      (∀ above, InjOn (J above) N ∧
        (∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (J above) p) ∧
        ∀ p ∈ N, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
          RibbonGraphB.spaceOrientation).PreservesAt (BordismB.sphere 2).orientation (J above) p) ∧
      (J true '' roundBall =
          near '' {q | ‖Skein.ofCoords3 q - shellCentre‖ ≤ exp (1 / 4)} ∧
        J false '' roundBall = (near '' {q | ‖Skein.ofCoords3 q - shellCentre‖ < 1})ᶜ) ∧
      (∀ (above : Bool) (y : S2) (u : ℝ), |u| ≤ 1 / 1000 →
        J above ((1 - u) • spherePos y) = near (Knot.coords3 (sideCollar above (y, u)))) ∧
      (∀ above, ∀ z ∈ Icc (-1 : ℝ) 1,
        J above (0, 0, z) = near (drawingSpace (innerPoint above (g z))) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (J above) (0, 0, z) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
          readVec (innerPoint above (g z)) (deriv g z • deriv (innerPoint above) (g z)) ∧
        ∃ a : ℝ, 0 < a ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (J above) (0, 0, z) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
          readVec (innerPoint above (g z)) (a • innerFrame above)) ∧
      ∀ above, ∀ q ∈ RibbonGraphB.unitSquare,
        J above (δ * (q.1 - 1 / 2), 0, 1 / 4 * (1 - 2 * q.2)) =
          near (drawingSpace (innerSquare above δ q)) := by
  obtain ⟨G, g, δ, hδ, hdet, hfix, hg, haxis, hside, hsq⟩ := exists_innerMotion
  have hGd : Differentiable ℝ G := G.contMDiff.contDiff.differentiable (by simp)
  have himage : G '' roundBall = roundBall := by
    have hout : ∀ p, p ∉ roundBall → G p = p := fun p hp => hfix p (by
      have hp' : 1 < p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := not_le.1 hp
      norm_num
      linarith)
    ext p
    refine ⟨?_, fun hp => ⟨G.symm p, ?_, G.apply_symm_apply p⟩⟩
    · rintro ⟨q, hq, rfl⟩
      by_contra hn
      exact hn ((G.injective (hout _ hn)).symm ▸ hq)
    · by_contra hn
      have := hout _ hn
      rw [G.apply_symm_apply] at this
      exact hn (this ▸ hp)
  have hd : ∀ (above : Bool) p v,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballReading above ∘ G) p v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballReading above) (G p) (fderiv ℝ G p v) :=
    fun above p v => by
    refine (mfderiv_comp_apply p
      ((isLocalDiffeomorph_ballReading above).mdifferentiable (by simp) _)
      (hGd p).mdifferentiableAt v).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  have hon : ∀ (above : Bool) z,
      ballReading above (G (0, 0, z)) = near (drawingSpace (innerPoint above (g z))) :=
    fun above z => (congrArg (ballReading above) (haxis z)).trans (ballReading_pushed above (g z))
  refine ⟨fun above => ballReading above ∘ G, g, univ, δ, hδ, ⟨isOpen_univ, subset_univ _⟩, hg,
    fun above => ⟨((injective_ballReading above).comp G.injective).injOn,
      fun p _ => (G.isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorph_ballReading above _),
      fun p _ => (preserves_ballReading above _).comp (preservesAt_space_of_det3_pos (hdet p))
        ((isLocalDiffeomorph_ballReading above).mdifferentiable (by simp) _)
        (hGd p).mdifferentiableAt⟩,
    ⟨by rw [image_comp, himage, image_upper_roundBall],
      by rw [image_comp, himage, image_lower_roundBall]⟩, ?_, ?_, ?_⟩
  · intro above y u hu
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    refine Eq.trans (congrArg (ballReading above) (hfix _ ?_)) (ballReading_collar above y hu)
    have h1 := sqLength_spherePos y
    simp only [sqLength] at h1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add, h1, mul_one]
    nlinarith
  · intro above z _
    refine ⟨hon above z, ?_, (innerRadius (g z) + innerPush (g z))⁻¹,
      inv_pos.2 (innerRadius_add_innerPush_pos _), ?_⟩
    · have hγ : HasDerivAt (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) (0, 0, 1) z :=
        (hasDerivAt_const z 0).prodMk ((hasDerivAt_const z 0).prodMk (hasDerivAt_id z))
      have hc : HasDerivAt (innerPoint above ∘ g) (deriv g z • deriv (innerPoint above) (g z)) z :=
        ((contDiff_innerPoint above).differentiable (by simp) _).hasDerivAt.scomp z
          (hg.1.differentiable (by simp) z).hasDerivAt
      have h1 := mfderiv_comp_apply z
        (((G.isLocalDiffeomorph _).comp _ _
          (isLocalDiffeomorph_ballReading above _)).mdifferentiableAt (by simp))
        hγ.hasFDerivAt.differentiableAt.mdifferentiableAt (1 : ℝ)
      have h2 := mfderiv_comp_apply z
        ((isLocalDiffeomorph_near.mdifferentiable (by simp) _).comp _
          ((contDiff_drawingSpace.differentiable (by simp)) _).mdifferentiableAt)
        hc.hasFDerivAt.differentiableAt.mdifferentiableAt (1 : ℝ)
      rw [mfderiv_eq_fderiv, hγ.hasFDerivAt.fderiv] at h1
      rw [mfderiv_eq_fderiv, hc.hasFDerivAt.fderiv] at h2
      rw [show (ballReading above ∘ G) ∘ (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) =
        (near ∘ drawingSpace) ∘ (innerPoint above ∘ g) from funext fun s => hon above s] at h1
      have h3 := h1.symm.trans h2
      have e : ∀ v : ℝ × ℝ × ℝ, ContinuousLinearMap.toSpanSingleton ℝ v (1 : ℝ) = v :=
        fun v => one_smul ℝ v
      erw [e, e] at h3
      exact h3.trans (readVec_eq _ _)
    · refine (hd above _ _).trans ?_
      rw [hside, haxis]
      exact mfderiv_ballReading_across above (g z)
  · intro above q hq
    show ballReading above (G _) = _
    obtain ⟨h1, h2, h3⟩ := innerCoord_innerRay above hδ hq
    rw [hsq q hq, ballReading_innerCoord above h1 h2, h3]

end DefectTQFT.FRS.SphereSketch

end
