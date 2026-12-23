/-
The pieces of the standard crossing and of its smoothings in a ball of a thickened surface.
-/
import Canon.Bridge.Proofs.Skein.Marked.BandSides
import Canon.Bridge.Proofs.Skein.Marked.Models

/-!
# Pieces in the ball of a crossing

The face of a vector at a point of a ball is its side with respect to the plane of the first two
axes of the ball.  At the middle and near the two tips the strands of the crossing lie along this
plane, and the smoothings lie in it, so along a strand, and along a corner of a smoothing from
the tip of one strand to that of the other, sides and faces differ by one sign.  Near the tips,
outside the middle, the crossing and both smoothings are the same.

## Main definitions and results

* `Skein.MarkedBridge.faceVol`: the side with respect to the plane of the ball.
* `Skein.MarkedBridge.exists_faceVol_overStrip`, `exists_faceVol_underStrip`: along a strand.
* `Skein.MarkedBridge.IsSmoothedAt`, `exists_isSmoothedAt`: systems through a given corner.
* `Skein.MarkedBridge.exists_faceVol_corner`: along a corner of a smoothing.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- The axes of space. -/
abbrev axisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

/-! ### The strands -/

/-- The upper strand in the axes of space. -/
theorem overStrip_eq : overStrip =
    fun p : ℝ × ℝ => p.1 • axisVec 0 + (p.2 / 4) • axisVec 1 + hill p.1 • axisVec 2 := by
  funext p
  ext i
  fin_cases i <;> simp [overStrip, axisVec]

/-- The lower strand in the axes of space. -/
theorem underStrip_eq : underStrip =
    fun p : ℝ × ℝ => p.1 • axisVec 1 + (p.2 / 4) • axisVec 0 + (-hill p.1) • axisVec 2 := by
  funext p
  ext i
  fin_cases i <;> simp [underStrip, axisVec]

/-- At its top and where it has ended the hill is level. -/
theorem hasDerivAt_hill_of_flat {x : ℝ} (hx : x = 0 ∨ 1 ≤ |x|) : HasDerivAt hill 0 x := by
  have hd : deriv hill x = 0 := by
    rcases hx with rfl | hx
    · exact IsLocalMax.deriv_eq_zero
        (Filter.Eventually.of_forall fun y => hill_zero ▸ hill_le_one y)
    · exact IsLocalMin.deriv_eq_zero
        (Filter.Eventually.of_forall fun y => (hill_of_one_le hx).symm ▸ hill_nonneg y)
  exact hd ▸ (contDiff_hill.differentiable (by simp) x).hasDerivAt

/-- The differential of a strand. -/
theorem exists_hasFDerivAt_strip {h : ℝ → ℝ} {d x : ℝ} (hh : HasDerivAt h d x) (s : ℝ)
    (A B C : EuclideanSpace ℝ (Fin 3)) :
    ∃ L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun p : ℝ × ℝ => p.1 • A + (p.2 / 4) • B + h p.1 • C) L (x, s) ∧
        ∀ v, L v = v.1 • A + (v.2 / 4) • B + (d * v.1) • C := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, s) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 / 4)
      ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, s) := by
    have e : (fun p : ℝ × ℝ => p.2 / 4) = fun p : ℝ × ℝ => (1 / 4 : ℝ) * p.2 := by
      funext p; ring
    exact e ▸ hasFDerivAt_snd.const_mul (1 / 4 : ℝ)
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => h p.1) (d • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, s) :=
    hh.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.1) (x, s) h1
  refine ⟨_, ((h1.smul_const A).add (h2.smul_const B)).add (h3.smul_const C), fun v => ?_⟩
  simp [div_eq_inv_mul]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : ManifoldOrientation (𝓡∂ 2) F)
  {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}

/-- The side of a vector with respect to the plane of the first two axes of a ball. -/
def faceVol (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (p : EuclideanSpace ℝ (Fin 3)) (w : Vec3) :
    ℝ :=
  vol o (φ p).1 (mfderiv (𝓡 3) thickeningModel φ p (axisVec 0))
    (mfderiv (𝓡 3) thickeningModel φ p (axisVec 1)) w

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a map drawn in a ball. -/
theorem bandDir_comp_ball (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (v : ℝ × ℝ) :
    bandDir (φ ∘ S) v p = mfderiv (𝓡 3) thickeningModel φ (S p) (fderiv ℝ S p v) := by
  have hd : DifferentiableAt ℝ S p := (hS.differentiable (by simp)) p
  rw [bandDir, mfderiv_comp_mfderivWithin p (hφ.mdifferentiableAt (by simp))
      hd.mdifferentiableAt.mdifferentiableWithinAt (TangleStack.uniqueMDiffOn_bandRect p hp),
    mfderivWithin_eq_fderivWithin, hd.fderivWithin (uniqueDiffOn_rect p hp)]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An immersion into space drawn in a ball is a piece. -/
theorem isPiece_comp_ball (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    (hSd : ∀ p ∈ bandRect, ∀ v, fderiv ℝ S p v = 0 → v = 0) : IsPiece (φ ∘ S) := by
  refine ⟨(hφ.comp hS.contMDiff).contMDiffOn, fun p hp v w hvw => ?_⟩
  have key : ∀ x y : ℝ × ℝ, fderiv ℝ S p x = fderiv ℝ S p y → x = y := fun x y h =>
    sub_eq_zero.1 (hSd p hp _ (by rw [map_sub, sub_eq_zero]; exact h))
  exact key v w (hφd (S p) ((bandDir_comp_ball hφ hS hp v).symm.trans
    (hvw.trans (bandDir_comp_ball hφ hS hp w))))

/-- Where a piece drawn in a ball is planar its side is a multiple of the face. -/
theorem vol_comp_ball (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    {u v : ℝ × ℝ} (hu : fderiv ℝ S p (1, 0) = u.1 • axisVec 0 + u.2 • axisVec 1)
    (hv : fderiv ℝ S p (0, 1) = v.1 • axisVec 0 + v.2 • axisVec 1) (w : Vec3) :
    vol o ((φ ∘ S) p).1 (bandVel (φ ∘ S) p) (bandAcross (φ ∘ S) p) w =
      (u.1 * v.2 - u.2 * v.1) * faceVol o φ (S p) w := by
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 := mfderiv (𝓡 3) thickeningModel φ (S p)
  have e1 : bandVel (φ ∘ S) p = u.1 • D (axisVec 0) + u.2 • D (axisVec 1) :=
    (bandDir_comp_ball hφ hS hp (1, 0)).trans (by
      show D (fderiv ℝ S p (1, 0)) = _
      rw [hu, map_add, map_smul, map_smul])
  have e2 : bandAcross (φ ∘ S) p = v.1 • D (axisVec 0) + v.2 • D (axisVec 1) :=
    (bandDir_comp_ball hφ hS hp (0, 1)).trans (by
      show D (fderiv ℝ S p (0, 1)) = _
      rw [hv, map_add, map_smul, map_smul])
  rw [e1, e2, vol_combination]
  rfl

variable [T2Space F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- A strand inside a system: at its middle and beyond the hills face and side differ by factors
of one sign. -/
theorem exists_faceVol_strip (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    (h : IsBandSystem thickeningModel c a) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ x, x = 0 ∨ 1 ≤ |x| → HasDerivAt g 0 x) {i k : Fin 3}
    (hik : i = 0 ∧ k = 1 ∨ i = 1 ∧ k = 0) {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : σ = fun p : ℝ × ℝ => p.1 • axisVec i + (p.2 / 4) • axisVec k + g p.1 • axisVec 2)
    (hsub : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, φ (σ (t, s)) ∈ bandSystemSet c a) :
    ∃ r : ℝ → ℝ, (∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3, 0 < r x * r y) ∧
      ∀ x ∈ Icc (-3 : ℝ) 3, (x = 0 ∨ 1 ≤ |x|) → ∀ w,
        faceVol o φ (σ (x, 0)) w = r x * frameVol o c a (φ (σ (x, 0))) w := by
  set S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => σ (6 * p.1 - 3, p.2)
  have hσs : ContDiff ℝ ∞ σ := by
    subst hσ
    fun_prop
  have hS : ContDiff ℝ ∞ S :=
    hσs.comp (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd)
  have hDS : ∀ p : ℝ × ℝ, ∀ d, HasDerivAt g d (6 * p.1 - 3) → ∀ v : ℝ × ℝ,
      fderiv ℝ S p v =
        (6 * v.1) • axisVec i + (v.2 / 4) • axisVec k + (d * (6 * v.1)) • axisVec 2 := by
    intro p d hd v
    obtain ⟨L, hL, hLv⟩ :=
      exists_hasFDerivAt_strip hd p.2 (axisVec i) (axisVec k) (axisVec 2)
    have hA : HasFDerivAt (fun q : ℝ × ℝ => ((6 * q.1 - 3, q.2) : ℝ × ℝ))
        (((6 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((hasFDerivAt_fst.const_mul (6 : ℝ)).sub_const 3).prodMk hasFDerivAt_snd
    have hc : HasFDerivAt S _ p :=
      (hσ ▸ hL : HasFDerivAt σ L ((fun q : ℝ × ℝ => ((6 * q.1 - 3, q.2) : ℝ × ℝ)) p)).comp p hA
    rw [hc.fderiv]
    simp [hLv]
  have hmem : ∀ p ∈ bandRect, 6 * p.1 - 3 ∈ Icc (-3 : ℝ) 3 := fun p hp =>
    ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hf : IsPiece (φ ∘ S) := isPiece_comp_ball hφ hφd hS fun p _ v hv => by
    rw [hDS p _ ((hg.differentiable (by simp)) _).hasDerivAt v] at hv
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q i) hv
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q k) hv
    rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [axisVec] at h0 h1 <;>
      exact Prod.ext h0 h1
  obtain ⟨d, hd, he⟩ := exists_frameVol_piece o h hf (by
    rintro _ ⟨p, hp, rfl⟩
    exact hsub _ (hmem p hp) _ hp.2)
  obtain ⟨κ, hκ, hvol⟩ : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ p ∈ bandRect,
      (6 * p.1 - 3 = 0 ∨ 1 ≤ |6 * p.1 - 3|) → ∀ w,
        vol o ((φ ∘ S) p).1 (bandVel (φ ∘ S) p) (bandAcross (φ ∘ S) p) w =
          κ * faceVol o φ (S p) w := by
    rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨6 * (1 / 4) - 0 * 0, by norm_num, fun p hp hx w =>
        vol_comp_ball o hφ hS hp (u := (6, 0)) (v := (0, 1 / 4))
          (by simp [hDS p _ (hg0 _ hx)]) (by simp [hDS p _ (hg0 _ hx)]) w⟩
    · exact ⟨0 * 0 - 6 * (1 / 4), by norm_num, fun p hp hx w =>
        vol_comp_ball o hφ hS hp (u := (0, 6)) (v := (1 / 4, 0))
          (by simp [hDS p _ (hg0 _ hx)]) (by simp [hDS p _ (hg0 _ hx)]) w⟩
  have hq : ∀ x ∈ Icc (-3 : ℝ) 3, ((x + 3) / 6, (0 : ℝ)) ∈ bandRect := fun x hx =>
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by norm_num⟩
  refine ⟨fun x => d ((x + 3) / 6, 0) / κ, fun x hx y hy => ?_, fun x hx hflat w => ?_⟩
  · rw [div_mul_div_comm]
    exact div_pos (hd _ (hq x hx) _ (hq y hy)) (mul_self_pos.2 hκ)
  · have ex : 6 * ((x + 3) / 6) - 3 = x := by ring
    have h1 := hvol _ (hq x hx) (by rw [ex]; exact hflat) w
    rw [he _ (hq x hx)] at h1
    simp only [S, comp_apply, ex] at h1
    rw [div_mul_eq_mul_div, eq_div_iff hκ]
    linear_combination -h1

/-- Along the upper strand. -/
theorem exists_faceVol_overStrip (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    (h : IsBandSystem thickeningModel c a)
    (hsub : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      φ (overStrip (t, s)) ∈ bandSystemSet c a) :
    ∃ r : ℝ → ℝ, (∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3, 0 < r x * r y) ∧
      ∀ x ∈ Icc (-3 : ℝ) 3, (x = 0 ∨ 1 ≤ |x|) → ∀ w,
        faceVol o φ (overStrip (x, 0)) w = r x * frameVol o c a (φ (overStrip (x, 0))) w :=
  exists_faceVol_strip o hφ hφd h contDiff_hill (fun _ hx => hasDerivAt_hill_of_flat hx)
    (.inl ⟨rfl, rfl⟩) overStrip_eq hsub

/-- Along the lower strand. -/
theorem exists_faceVol_underStrip (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    (h : IsBandSystem thickeningModel c a)
    (hsub : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      φ (underStrip (t, s)) ∈ bandSystemSet c a) :
    ∃ r : ℝ → ℝ, (∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3, 0 < r x * r y) ∧
      ∀ x ∈ Icc (-3 : ℝ) 3, (x = 0 ∨ 1 ≤ |x|) → ∀ w,
        faceVol o φ (underStrip (x, 0)) w = r x * frameVol o c a (φ (underStrip (x, 0))) w :=
  exists_faceVol_strip o hφ hφd h (g := fun x => -hill x) contDiff_hill.neg
    (fun _ hx => (hasDerivAt_hill_of_flat hx).neg.congr_deriv neg_zero)
    (.inr ⟨rfl, rfl⟩) underStrip_eq hsub

/-! ### Tips and corners -/

/-- A point of the ball near a tip of a strand, outside its middle. -/
def IsTip (P : EuclideanSpace ℝ (Fin 3)) : Prop :=
  P 2 = 0 ∧ (5 / 2 ≤ |P 0| ∧ |P 0| ≤ 3 ∧ |P 1| ≤ 1 / 4 ∨
    5 / 2 ≤ |P 1| ∧ |P 1| ≤ 3 ∧ |P 0| ≤ 1 / 4)

/-- A point of the crossing in the ball is near a tip or in the middle of a strand. -/
theorem isTip_or_middle {P : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ crossingTangle ∩ standardBall) :
    IsTip P ∨ ∃ x : ℝ, |x| < 5 / 2 ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
      P = overStrip (x, s) ∨ P = underStrip (x, s) := by
  obtain ⟨hc, hb⟩ := hP
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_or_gt (5 / 2) |P 0| with hx | hx
    · exact .inl ⟨by rw [h2, hill_of_one_le (by linarith)], .inl ⟨hx, hb 0, h1⟩⟩
    · refine .inr ⟨P 0, hx, 4 * P 1,
        ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩, .inl ?_⟩
      ext i
      fin_cases i <;> simp [overStrip, h2]
  · rcases le_or_gt (5 / 2) |P 1| with hx | hx
    · exact .inl ⟨by rw [h2, hill_of_one_le (by linarith), neg_zero], .inr ⟨hx, hb 1, h1⟩⟩
    · refine .inr ⟨P 1, hx, 4 * P 0,
        ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩, .inr ?_⟩
      ext i
      fin_cases i <;> simp [underStrip, h2]

/-- Near a tip a coordinate of a band is close to the absolute value of the other one. -/
theorem abs_abs_sub_smoothAbs_le {u v : ℝ} (hu : 3 / 2 ≤ |u|)
    (h : |v - u| ≤ 1 / 2 ∨ |v + u| ≤ 1 / 2) :
    |(|v|) - smoothAbs u| ≤ 1 / 2 := by
  rw [smoothAbs_eq_abs_of_le hu]
  rcases h with h | h
  · exact (abs_abs_sub_abs_le_abs_sub v u).trans h
  · refine le_trans ?_ h
    simpa using abs_abs_sub_abs_le_abs_sub v (-u)

/-- Near the tips the crossing lies in both smoothings. -/
theorem IsTip.mem_smoothings {P : EuclideanSpace ℝ (Fin 3)} (h : IsTip P) :
    P ∈ standardBall ∧ P ∈ zeroSmoothing ∧ P ∈ inftySmoothing := by
  obtain ⟨h2, hh⟩ := h
  have hball : P ∈ standardBall := by
    intro i
    fin_cases i
    · show |P 0| ≤ 3
      rcases hh with ⟨-, h, -⟩ | ⟨-, -, h⟩ <;> linarith
    · show |P 1| ≤ 3
      rcases hh with ⟨-, -, h⟩ | ⟨-, h, -⟩ <;> linarith
    · simp [h2]
  refine ⟨hball, ⟨h2, ?_⟩, h2, ?_⟩ <;> rcases hh with ⟨hb, -, hs⟩ | ⟨hb, -, hs⟩
  · refine abs_abs_sub_smoothAbs_le ?_ (.inr ?_)
    · have := abs_sub_abs_le_abs_sub (P 0) (-(P 1))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    · rw [show P 1 - P 0 + (P 0 + P 1) = 2 * P 1 by ring, abs_mul, abs_two]; linarith
  · refine abs_abs_sub_smoothAbs_le ?_ (.inl ?_)
    · have := abs_sub_abs_le_abs_sub (P 1) (-(P 0))
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      linarith
    · rw [show P 1 - P 0 - (P 0 + P 1) = -(2 * P 0) by ring, abs_neg, abs_mul, abs_two]
      linarith
  · refine abs_abs_sub_smoothAbs_le ?_ (.inr ?_)
    · have := abs_sub_abs_le_abs_sub (P 0) (P 1)
      rw [abs_sub_comm (P 0)] at this
      linarith
    · rw [show P 0 + P 1 + (P 1 - P 0) = 2 * P 1 by ring, abs_mul, abs_two]; linarith
  · refine abs_abs_sub_smoothAbs_le ?_ (.inl ?_)
    · linarith [abs_sub_abs_le_abs_sub (P 1) (P 0)]
    · rw [show P 0 + P 1 - (P 1 - P 0) = 2 * P 0 by ring, abs_mul, abs_two]; linarith

/-- The corner of a smoothing in the quadrant of the signs `σ` and `τ`, from the tip of the upper
strand to that of the lower one. -/
def cornerPatch (σ τ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (σ * ((smoothAbs (5 * p.1 - 5 / 2) + p.2 / 2 - (5 * p.1 - 5 / 2)) / 2)) • axisVec 0 +
    (τ * ((smoothAbs (5 * p.1 - 5 / 2) + p.2 / 2 + (5 * p.1 - 5 / 2)) / 2)) • axisVec 1

/-- A system which follows the crossing outside the middle and has the corner of the signs `σ`
and `τ` inside. -/
structure IsSmoothedAt (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (L L' : Set (F × ℝ)) (σ τ : ℝ) :
    Prop where
  /-- Outside the ball it contains the link. -/
  outside : L \ φ '' standardBall ⊆ L'
  /-- It contains the tips. -/
  tips : ∀ P, IsTip P → φ P ∈ L'
  /-- It contains the corner. -/
  corner : ∀ p ∈ bandRect, φ (cornerPatch σ τ p) ∈ L'

/-- Each corner is in one of the two smoothings. -/
theorem cornerPatch_mem {σ τ : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) :
    cornerPatch σ τ p ∈ standardBall ∧
      (σ * τ = -1 → cornerPatch σ τ p ∈ zeroSmoothing) ∧
      (σ * τ = 1 → cornerPatch σ τ p ∈ inftySmoothing) := by
  set u := 5 * p.1 - 5 / 2
  set v := smoothAbs u + p.2 / 2 with hv
  have hu : |u| ≤ 5 / 2 := abs_le.2
    ⟨by simp only [u]; linarith [hp.1.1], by simp only [u]; linarith [hp.1.2]⟩
  have hs : |p.2 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hv0 : 0 ≤ v := by linarith [one_le_smoothAbs u, (abs_le.1 hs).1]
  have hA : smoothAbs u ≤ 3 := by
    have h1 : smoothAbs u * smoothAbs u ≤ 9 := by
      rw [smoothAbs_mul_self]
      nlinarith [Real.smoothTransition.le_one (2 - u * u), abs_mul_abs_self u, abs_nonneg u]
    nlinarith [smoothAbs_pos u]
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hv1 : v ≤ 7 / 2 := by linarith [(abs_le.1 hs).2]
  have e0 : cornerPatch σ τ p 0 = σ * ((v - u) / 2) := by simp [cornerPatch, axisVec, v, u]
  have e1 : cornerPatch σ τ p 1 = τ * ((v + u) / 2) := by simp [cornerPatch, axisVec, v, u]
  have e2 : cornerPatch σ τ p 2 = 0 := by simp [cornerPatch, axisVec]
  refine ⟨fun i => ?_, fun h => ⟨e2, ?_⟩, fun h => ⟨e2, ?_⟩⟩
  · fin_cases i
    · show |cornerPatch σ τ p 0| ≤ 3
      rw [e0, abs_mul, hσ, one_mul, abs_le]
      constructor <;> linarith
    · show |cornerPatch σ τ p 1| ≤ 3
      rw [e1, abs_mul, hτ, one_mul, abs_le]
      constructor <;> linarith
    · show |cornerPatch σ τ p 2| ≤ 3
      rw [e2]; simp
  all_goals
    have hA' : smoothAbs (τ * u) = smoothAbs u := by
      rcases (abs_eq zero_le_one).1 hτ with rfl | rfl <;> simp [smoothAbs_neg]
    have hvs : v - smoothAbs u = p.2 / 2 := by rw [hv]; ring
    rw [e0, e1]
  · obtain rfl : σ = -τ := by
      rcases (abs_eq zero_le_one).1 hτ with rfl | rfl <;> linarith
    rw [show τ * ((v + u) / 2) - -τ * ((v - u) / 2) = τ * v by ring,
      show -τ * ((v - u) / 2) + τ * ((v + u) / 2) = τ * u by ring, hA', abs_mul, hτ, one_mul,
      abs_of_nonneg hv0, hvs]
    exact hs
  · obtain rfl : σ = τ := by
      rcases (abs_eq zero_le_one).1 hτ with rfl | rfl <;> linarith
    rw [show σ * ((v - u) / 2) + σ * ((v + u) / 2) = σ * v by ring,
      show σ * ((v + u) / 2) - σ * ((v - u) / 2) = σ * u by ring, hA', abs_mul, hσ, one_mul,
      abs_of_nonneg hv0, hvs]
    exact hs

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace F] in
/-- One of the two smoothings follows the crossing outside the middle and has the given
corner. -/
theorem exists_isSmoothedAt {L L₀ L₁ : Set (F × ℝ)}
    (h₀ : L₀ ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (h₁ : L₁ ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (d₀ : L \ φ '' standardBall = L₀ \ φ '' standardBall)
    (d₁ : L \ φ '' standardBall = L₁ \ φ '' standardBall) {σ τ : ℝ} (hσ : |σ| = 1)
    (hτ : |τ| = 1) : IsSmoothedAt φ L L₀ σ τ ∨ IsSmoothedAt φ L L₁ σ τ := by
  have hp : σ * τ = -1 ∨ σ * τ = 1 := by
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;>
      rcases (abs_eq zero_le_one).1 hτ with rfl | rfl <;> norm_num
  rcases hp with hp | hp
  · exact .inl ⟨d₀.subset.trans sdiff_subset,
      fun P hP => (h₀.symm.subset ⟨P, ⟨hP.mem_smoothings.2.1, hP.mem_smoothings.1⟩, rfl⟩).1,
      fun p hb => (h₀.symm.subset ⟨_, ⟨(cornerPatch_mem hσ hτ hb).2.1 hp,
        (cornerPatch_mem hσ hτ hb).1⟩, rfl⟩).1⟩
  · exact .inr ⟨d₁.subset.trans sdiff_subset,
      fun P hP => (h₁.symm.subset ⟨P, ⟨hP.mem_smoothings.2.2, hP.mem_smoothings.1⟩, rfl⟩).1,
      fun p hb => (h₁.symm.subset ⟨_, ⟨(cornerPatch_mem hσ hτ hb).2.2 hp,
        (cornerPatch_mem hσ hτ hb).1⟩, rfl⟩).1⟩

/-- The ends of a corner are points of the strands. -/
theorem cornerPatch_ends (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1) :
    cornerPatch σ τ (0, 0) = overStrip (5 / 2 * σ, 0) ∧
      cornerPatch σ τ (1, 0) = underStrip (5 / 2 * τ, 0) := by
  have hA : smoothAbs (5 / 2) = 5 / 2 := by
    rw [smoothAbs_eq_abs_of_le] <;> norm_num
  have hA' : smoothAbs (-(5 / 2)) = 5 / 2 := by rw [smoothAbs_neg, hA]
  have h : ∀ {x : ℝ}, |x| = 1 → hill (5 / 2 * x) = 0 := fun {x} hx =>
    hill_of_one_le (by rw [abs_mul, hx]; norm_num)
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [cornerPatch, overStrip, underStrip, axisVec, hA, hA', h hσ, h hτ] <;> ring

/-- **Along a corner** the faces at the two tips and the sides of a system through it differ by
factors of one sign, and the two tips are in one band. -/
theorem exists_faceVol_corner (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    (h : IsBandSystem thickeningModel c a) {σ τ : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1)
    (hsub : ∀ p ∈ bandRect, φ (cornerPatch σ τ p) ∈ bandSystemSet c a) :
    ∃ r r' : ℝ, 0 < r * r' ∧
      (∀ w, faceVol o φ (overStrip (5 / 2 * σ, 0)) w =
        r * frameVol o c a (φ (overStrip (5 / 2 * σ, 0))) w) ∧
      (∀ w, faceVol o φ (underStrip (5 / 2 * τ, 0)) w =
        r' * frameVol o c a (φ (underStrip (5 / 2 * τ, 0))) w) ∧
      ∃ k, φ (overStrip (5 / 2 * σ, 0)) ∈ tangleBand c a k ∧
        φ (underStrip (5 / 2 * τ, 0)) ∈ tangleBand c a k := by
  have hS : ContDiff ℝ ∞ (cornerPatch σ τ) := by
    have := contDiff_smoothAbs
    unfold cornerPatch
    fun_prop
  have hDS : ∀ p : ℝ × ℝ, ∃ d : ℝ, ∀ v : ℝ × ℝ, fderiv ℝ (cornerPatch σ τ) p v =
      (σ * ((5 * d * v.1 + v.2 / 2 - 5 * v.1) / 2)) • axisVec 0 +
        (τ * ((5 * d * v.1 + v.2 / 2 + 5 * v.1) / 2)) • axisVec 1 := by
    intro p
    refine ⟨deriv smoothAbs (5 * p.1 - 5 / 2), fun v => ?_⟩
    have hu : HasFDerivAt (fun q : ℝ × ℝ => 5 * q.1 - 5 / 2)
        ((5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst.const_mul (5 : ℝ)).sub_const _
    have hA := ((contDiff_smoothAbs.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt
      (f := fun q : ℝ × ℝ => 5 * q.1 - 5 / 2) p hu
    have hv := hA.add ((hasFDerivAt_snd (p := p)).const_mul (1 / 2 : ℝ))
    have hx := (((hv.sub hu).const_mul (1 / 2 : ℝ)).const_mul σ).smul_const (axisVec 0)
    have hy := (((hv.add hu).const_mul (1 / 2 : ℝ)).const_mul τ).smul_const (axisVec 1)
    have hS' : HasFDerivAt (cornerPatch σ τ) _ p :=
      (hx.add hy).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
        simp only [cornerPatch, Pi.add_apply, Pi.sub_apply, comp_apply]
        ring_nf)
    rw [hS'.fderiv]
    simp
    ring_nf
  have hστ : σ * τ ≠ 0 := mul_ne_zero (fun e => by simp [e] at hσ) fun e => by simp [e] at hτ
  have hf : IsPiece (φ ∘ cornerPatch σ τ) := isPiece_comp_ball hφ hφd hS fun p _ v hv => by
    obtain ⟨d, hd⟩ := hDS p
    rw [hd] at hv
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hv
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hv
    simp [axisVec, left_ne_zero_of_mul hστ] at h0
    simp [axisVec, right_ne_zero_of_mul hστ] at h1
    have hv1 : v.1 = 0 := by linarith
    have hv2 : v.2 = 0 := by
      rw [hv1] at h0
      linarith
    exact Prod.ext hv1 hv2
  have himg : (φ ∘ cornerPatch σ τ) '' bandRect ⊆ bandSystemSet c a := by
    rintro _ ⟨p, hp, rfl⟩
    exact hsub p hp
  obtain ⟨d, hd, he⟩ := exists_frameVol_piece o h hf himg
  obtain ⟨k, hk⟩ := exists_subset_tangleBand h hf.smooth.continuousOn himg
  have hκ : ∀ p ∈ bandRect, ∀ w, vol o ((φ ∘ cornerPatch σ τ) p).1
      (bandVel (φ ∘ cornerPatch σ τ) p) (bandAcross (φ ∘ cornerPatch σ τ) p) w =
        -(5 / 4) * (σ * τ) * faceVol o φ (cornerPatch σ τ p) w := by
    intro p hp w
    obtain ⟨e, he'⟩ := hDS p
    rw [vol_comp_ball o hφ hS hp (u := (σ * ((5 * e - 5) / 2), τ * ((5 * e + 5) / 2)))
      (v := (σ / 4, τ / 4)) (by rw [he']; simp) (by rw [he']; ring_nf) w]
    ring
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := mem_bandRect_end (.inl rfl) (by norm_num)
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := mem_bandRect_end (.inr rfl) (by norm_num)
  obtain ⟨e0, e1⟩ := cornerPatch_ends σ τ hσ hτ
  set K := -(5 / 4) * (σ * τ)
  have hK : K ≠ 0 := mul_ne_zero (by norm_num) hστ
  refine ⟨d (0, 0) / K, d (1, 0) / K, ?_, fun w => ?_, fun w => ?_, k, ?_, ?_⟩
  · rw [div_mul_div_comm]
    exact div_pos (hd _ h0 _ h1) (mul_self_pos.2 hK)
  · have := hκ _ h0 w
    rw [he _ h0, comp_apply, e0] at this
    refine mul_right_cancel₀ hK (Eq.trans ?_ (mul_right_comm _ _ _))
    rw [div_mul_cancel₀ _ hK]
    linear_combination -this
  · have := hκ _ h1 w
    rw [he _ h1, comp_apply, e1] at this
    refine mul_right_cancel₀ hK (Eq.trans ?_ (mul_right_comm _ _ _))
    rw [div_mul_cancel₀ _ hK]
    linear_combination -this
  · simpa [e0] using hk (mem_image_of_mem _ h0)
  · simpa [e1] using hk (mem_image_of_mem _ h1)

end Skein.MarkedBridge
