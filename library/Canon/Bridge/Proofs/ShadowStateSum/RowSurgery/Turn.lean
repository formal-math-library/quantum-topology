import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.SubSystem
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique
import Canon.Other.Proofs.Lemmas.Knot.GridLinking

/-!
# Tubes turned by whole turns

An angle can turn a whole number of times over a short arc of a component and be trivial
elsewhere. Tubes turned by it keep their cores, and the framing of a positive tube grows by the
number of turns.

## Main results

* `Canon.exists_turn`: an angle of given winding, trivial off a short arc;
* `Canon.Link.IsOpenTubeFamily.isOrientedTube_of_frameDet_pos`;
* `Canon.CraneYetter.SubArches.hasTubeFramings_tube`.
-/

open Set Metric Function Topology Filter
open scoped Real ContDiff Manifold

noncomputable section

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An angle can turn any number of times along a short arc of the circle, and be trivial off
it. -/
theorem exists_turn {a c : ℝ} (hac : a < c) (hca : c ≤ a + 1) (n : ℤ) :
    ∃ (g : Circle → Circle) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ ∧ (∀ u, φ (u + 1) = φ u + n) ∧
      (∀ u, g (Circle.exp (2 * π * u)) = Circle.exp (2 * π * φ u)) ∧
      (∀ u ∈ Icc (c - 1) a, φ u = 0) ∧
      ∀ b, b ∉ (fun u => Circle.exp (2 * π * u)) '' Ioo a c → g b = 1 := by
  set w := c - a with hw
  have hw0 : 0 < w := sub_pos.2 hac
  have hw1 : w ≤ 1 := by linarith
  let β : ℝ → ℝ := fun y => Real.smoothTransition ((y - w / 4) / (w / 2))
  have hβ₀ : ∀ y, y ≤ w / 4 → β y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hβ₁ : ∀ y, 3 * w / 4 ≤ y → β y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith))
  let ψ : ℝ → ℝ := fun x => ⌊x⌋ + β (Int.fract x)
  have hψ : ∀ (k : ℤ) (x : ℝ), x ∈ Ioo (k - w / 4 : ℝ) (k + 1) → ψ x = k + β (x - k) := by
    intro k x ⟨h₁, h₂⟩
    rcases le_or_gt (k : ℝ) x with h | h
    · simp only [ψ, Int.fract]
      rw [Int.floor_eq_iff.2 ⟨h, h₂⟩]
    · have hf : ⌊x⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      simp only [ψ, Int.fract, hf]
      rw [hβ₁ _ (by push_cast; linarith), hβ₀ _ (by linarith)]
      push_cast
      ring
  have hψs : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun x => by
    refine ContDiffAt.congr_of_eventuallyEq (f := fun y => (⌊x⌋ : ℝ) + β (y - ⌊x⌋))
      (contDiff_const.add (Real.smoothTransition.contDiff.comp
        (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const _))).contDiffAt ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo ((⌊x⌋ : ℝ) - w / 4) (⌊x⌋ + 1) from
      ⟨by linarith [Int.floor_le x], Int.lt_floor_add_one x⟩)] with y hy
    exact hψ _ y hy
  let φ : ℝ → ℝ := fun u => n * ψ (u - a)
  have hφp : ∀ u, φ (u + 1) = φ u + n := fun u => by
    simp only [φ, ψ, add_sub_right_comm u 1 a, Int.floor_add_one, Int.fract_add_one]
    push_cast
    ring
  have h0 : ∀ u ∈ Icc (c - 1) a, φ u = 0 := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | h
    · simp [φ, ψ, hβ₀ 0 (by linarith)]
    · have hf : ⌊u - a⌋ = -1 := Int.floor_eq_iff.2
        ⟨by push_cast; linarith [hu.1], by push_cast; linarith⟩
      simp only [φ, ψ, Int.fract, hf]
      rw [hβ₁ _ (by push_cast; linarith [hu.1])]
      simp
  have hper : Periodic (fun u => Circle.exp (2 * π * φ u)) 1 := fun u => by
    simp only [hφp, mul_add, Circle.exp_add]
    rw [mul_comm (2 * π) (n : ℝ), ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_two_pi, one_zpow,
      mul_one]
  have hg : ∀ u, Circle.exp (2 * π * φ (Complex.arg (Circle.exp (2 * π * u) : ℂ) / (2 * π))) =
      Circle.exp (2 * π * φ u) := fun u => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * u)))
    rw [hk, show (2 * π * u + k * (2 * π)) / (2 * π) = u + k * 1 by field_simp]
    exact hper.int_mul k u
  refine ⟨fun b => Circle.exp (2 * π * φ (Complex.arg b / (2 * π))), φ,
    contDiff_const.mul (hψs.comp (contDiff_id.sub contDiff_const)), hφp, hg, h0, fun b hb => ?_⟩
  obtain ⟨v, rfl⟩ := Circle.exp_surjective b
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, c - 1 ≤ v / (2 * π) + k ∧ v / (2 * π) + k < c :=
    ⟨-⌊v / (2 * π) - (c - 1)⌋,
      by push_cast; linarith [Int.floor_le (v / (2 * π) - (c - 1))],
      by push_cast; linarith [Int.lt_floor_add_one (v / (2 * π) - (c - 1))]⟩
  have hexp : Circle.exp (2 * π * (v / (2 * π) + k)) = Circle.exp v := by
    rw [mul_add, mul_div_cancel₀ _ (by positivity), Circle.exp_add, mul_comm (2 * π) (k : ℝ),
      ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_two_pi, one_zpow, mul_one]
  show Circle.exp (2 * π * φ (Complex.arg (Circle.exp v : ℂ) / (2 * π))) = 1
  rw [← hexp, hg, h0 _ ⟨hk, le_of_not_gt fun h => hb ⟨_, ⟨h, hk'⟩, hexp⟩⟩]
  simp

namespace Link.IsOpenTubeFamily

variable {L : Link} {T : Fin L.numComponents → ℝ × ℂ → E}

/-- A tube whose velocity and two derivatives across it are a positive frame is positively
oriented. -/
theorem isOrientedTube_of_frameDet_pos (h : L.IsOpenTubeFamily T) {i : Fin L.numComponents}
    (hd : ∀ t, 0 < frameDet (deriv (L.curve i) t) (normalField T 1 i t)
      (normalField T Complex.I i t)) :
    IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T i))
      (sphereTube T i) := by
  have hl := h.isLocalDiffeomorph_sphereTube i
  have hlv : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (sphereTube T i ∘ solidTorusCoord) := fun v =>
    (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).comp _ _ (hl _)
  refine .of_preservesOrientationAt (h.isOpenEmbedding_sphereTube i) hl rfl fun v =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hlv y).contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (hlv y) (by simp)) (mem_univ 0) ?_ (mem_univ v)
  -- near the origin the tube is a positive change of coordinates
  let C : E →L[ℝ] ℝ × ℂ := ((2 * π)⁻¹ • (EuclideanSpace.proj 0 : E →L[ℝ] ℝ)).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj 1 : E →L[ℝ] ℝ).prod (EuclideanSpace.proj 2)))
  have he : sphereTube T i ∘ solidTorusCoord = toSphereThree ∘ (T i ∘ C) := funext fun w => by
    show toSphereThree (onSolidTorus (T i) (solidTorusCoord w)) = toSphereThree (T i (C w))
    rw [← onSolidTorus_tubeCover (h.periodic i)]
    refine congrArg (fun p => toSphereThree (onSolidTorus (T i) p)) (Prod.ext ?_ ?_)
    · show Circle.exp (w 0) = Circle.exp (2 * π * (C w).1)
      simp [C]
      field_simp
    · apply Complex.ext <;> simp [C, solidTorusCoord, tubeCover, Complex.equivRealProdCLM_symm_apply]
  have hTd : HasFDerivAt (T i ∘ C) ((fderiv ℝ (T i) (0, 0)).comp C) (0 : E) := by
    have := ((h.smooth i).differentiable (by simp) (C 0)).hasFDerivAt.comp (0 : E) C.hasFDerivAt
    rwa [show C 0 = ((0 : ℝ), (0 : ℂ)) from map_zero C] at this
  rw [he]
  refine (preservesOrientationAt_toSphereThree _).comp (f := T i ∘ C) ?_
    ((contMDiff_toSphereThree _).mdifferentiableAt (by simp)) hTd.differentiableAt.mdifferentiableAt
  unfold PreservesOrientationAt
  rw [show differential (𝓡 3) (𝓡 3) (T i ∘ C) 0 = (fderiv ℝ (T i) (0, 0)).comp C from
    hTd.hasMFDerivAt.mfderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  have h0 := hd 0
  have hcore : deriv (L.curve i) 0 = fderiv ℝ (T i) (0, 0) (1, 0) := by
    have h1 := h.fderiv_core i 0
    simp [h1, frameMap_apply]
  rw [hcore, frameDet] at h0
  show 0 < LinearMap.det ((fderiv ℝ (T i) (0, 0)).comp C).toLinearMap
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [Matrix.det_fin_three] at h0
  have e0 : C (EuclideanSpace.single 0 1) = (2 * π)⁻¹ • ((1 : ℝ), (0 : ℂ)) := by
    refine Prod.ext (by simp [C]) (Complex.ext ?_ ?_) <;>
      simp [C, Complex.equivRealProdCLM_symm_apply]
  have e1 : C (EuclideanSpace.single 1 1) = ((0 : ℝ), (1 : ℂ)) := by
    refine Prod.ext (by simp [C]) (Complex.ext ?_ ?_) <;>
      simp [C, Complex.equivRealProdCLM_symm_apply]
  have e2 : C (EuclideanSpace.single 2 1) = ((0 : ℝ), Complex.I) := by
    refine Prod.ext (by simp [C]) (Complex.ext ?_ ?_) <;>
      simp [C, Complex.equivRealProdCLM_symm_apply]
  simp [LinearMap.toMatrix_apply, normalField, e0, e1, e2]
    at h0 ⊢
  have hs : fderiv ℝ (T i) (0, 0) (π⁻¹ * 2⁻¹, 0) =
      (π⁻¹ * 2⁻¹) • fderiv ℝ (T i) (0, 0) (1, 0) := by
    rw [← map_smul]
    simp
  simp only [hs, PiLp.smul_apply, smul_eq_mul]
  have := mul_lt_mul_of_pos_left h0 (show (0 : ℝ) < π⁻¹ * 2⁻¹ by positivity)
  linarith

end Link.IsOpenTubeFamily

namespace CraneYetter

open Link Link.IsOpenTubeFamily

variable {L : SpatialFramedLink} {κ κ₁ : Type} {A : ArchSystem L.toLink κ}

/-- **Turned positive tubes.** If the angles have the given windings, the turned tubes have the
framings of the tubes and the windings added. -/
theorem SubArches.hasTubeFramings_tube (S : SubArches A κ₁) {f : Fin L.numComponents → ℤ}
    (hf : L.toLink.HasTubeFramings A.tube f)
    {n : Fin S.numComponents → ℤ}
    (hd : ∀ j, n j = 0 ∨ ∀ t, 0 < frameDet (deriv (L.curve (S.index j)) t)
      (Link.normalField A.tube 1 (S.index j) t) (Link.normalField A.tube Complex.I (S.index j) t)) {φ : Fin S.numComponents → ℝ → ℝ}
    (hφ : ∀ j, Continuous (φ j)) (hφp : ∀ j u, φ j (u + 1) = φ j u + n j)
    (hturn : ∀ j u, S.turn j (Circle.exp (2 * π * u)) = Circle.exp (2 * π * φ j u)) :
    S.link.toLink.HasTubeFramings S.tube fun j => f (S.index j) + n j := by
  refine ⟨S.isOpenTubeFamily_tube hf.1, fun j => ?_⟩
  set i := S.index j
  have hone : S.tube j = fun p => A.tube i (p.1, unitPoint (φ j p.1) * p.2) := funext fun p => by
    simp only [SubArches.tube, SubArches.turnAt, hturn]
    rfl
  obtain ⟨hdl, hlk⟩ := hf.2 i
  have hk := hf.1.areDisjointLoops_turned i i (n j)
  have hlin : Canon.linkingNumber hk = f i + n j := by
    rcases hd j with h0 | hpos
    · have e : (fun t => A.tube i (t, unitPoint ((n j : ℝ) * t))) = fun t => A.tube i (t, 1) :=
        funext fun t => by simp [h0, unitPoint]
      rw [show f i + n j = f i by rw [h0, add_zero], ← hlk, ← linkingNumber_comm hdl]
      simp only [e]
    · rw [hf.1.linkingNumber_turned i (hf.1.isOrientedTube_of_frameDet_pos hpos) (n j) i hk
        hdl.symm, if_pos rfl, linkingNumber_comm hdl, hlk]
  have hd' : AreDisjointLoops (L.curve i) fun t => S.tube j (t, 1) :=
    (S.isOpenTubeFamily_tube hf.1).areDisjointLoops j one_ne_zero
  refine ⟨hd', ?_⟩
  show Canon.linkingNumber hd' = f i + n j
  rw [← hlin, ← linkingNumber_comm hk]
  refine (GridPolygon.linkingNumber_eq_of_deformation hk.symm hd'
    (H := fun u t => A.tube i (t, unitPoint ((1 - u) * ((n j : ℝ) * t) + u * φ j t))) ?_
    (fun u => ?_) (fun t => by simp) (fun t => by simp [hone]) fun u t s e => ?_).symm
  · have := hφ j
    exact (hf.1.smooth i).continuous.comp (continuous_snd.prodMk
      (Continuous.comp (g := unitPoint) contDiff_unitPoint.continuous (by fun_prop)))
  · have h0 := hφp j 0
    rw [zero_add] at h0
    simp only [mul_one, mul_zero, zero_add]
    rw [h0, show (1 - u) * (n j : ℝ) + u * (φ j 0 + n j) = u * φ j 0 + n j by ring, unitPoint_add,
      show ((1 : ℝ), _) = ((0 : ℝ) + 1, _) from Prod.ext (zero_add 1).symm rfl, hf.1.periodic]
    congr 2
    simp only [unitPoint]
    rw [mul_comm (2 * π) (n j : ℝ), ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_two_pi, one_zpow,
      Circle.coe_one, mul_one]
  · exact Circle.coe_ne_zero _ (hf.1.eq_imp i i _ _ (e.symm.trans (hf.1.core i s).symm)).2.1

end CraneYetter

end Canon

end
