/-
The ball of a small handle on the sheet of a parallel.
-/
import Canon.Bridge.Proofs.Lasagna.Flips.TubularHandle
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Handle.HandleBall

/-!
# The ball of a handled parallel

The cone over the parallels and the handled sheets agree outside a ball about a point of the
sheet of the handled parallel, which meets the first in the flat disc and the second in the
standard handle.

## Main results

* `Lasagna.IsRoomy.exists_handleBall`: the ball.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function
open Lasagna.LevelSheet
open FoamCat.KirbyColour (flatHandle)
open FoamCat.KirbyColour.HandledUnknot (planeHandle distSq)

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The standard handle in coordinates. -/
private theorem mem_flatHandle_iff {y : E4} : y ∈ flatHandle ↔
    ‖y‖ ≤ 1 ∧ y 3 = 0 ∧ planeHandle (y 0, y 1, y 2) = 0 := by
  have hn : ∀ z : EuclideanSpace ℝ (Fin 3), ‖(!₂[z 0, z 1, z 2, (0 : ℝ)] : E4)‖ = ‖z‖ :=
    fun z => by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  rw [flatHandle, FoamCat.KirbyColour.HandleModel.standardHandle_eq]
  constructor
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, by simpa using h2, by simpa using h3⟩
    simpa [h2, hn] using h1
  · rintro ⟨h1, h2, h3⟩
    have e : y = !₂[y 0, y 1, y 2, (0 : ℝ)] := by
      ext i
      fin_cases i <;> simp [h2]
    refine ⟨(!₂[y 0, y 1, y 2], 0), ⟨?_, rfl, by simpa using h3⟩, by simpa using e.symm⟩
    rw [← hn]
    simpa using e ▸ h1

/-- The affine coordinates of the ball about the point `3/4`. -/
private def ballPoint (ε : ℝ) (y : E4) : ℂ × ℂ :=
  ((⟨3 / 4 + ε * y 0, ε * y 1⟩ : ℂ), (⟨ε * y 2, ε * y 3⟩ : ℂ))

private theorem ballPoint_eq (ε : ℝ) (y : E4) : ballPoint ε y = ((3 / 4 : ℂ), 0) +
    (((ε * y 0 : ℝ) : ℂ) + (ε * y 1 : ℝ) * Complex.I,
      ((ε * y 2 : ℝ) : ℂ) + (ε * y 3 : ℝ) * Complex.I) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [ballPoint]

private theorem injective_ballPoint {ε : ℝ} (hε : ε ≠ 0) : Injective (ballPoint ε) := by
  intro y y' h
  simp only [ballPoint, Prod.ext_iff, Complex.ext_iff, add_right_inj,
    mul_right_inj' hε] at h
  ext i
  fin_cases i
  exacts [h.1.1, h.1.2, h.2.1, h.2.2]

private theorem hasFDerivAt_ballPoint (ε : ℝ) : ∃ Λ : E4 →L[ℝ] ℂ × ℂ,
    (∀ v, Λ v = ballPoint ε v - ballPoint ε 0) ∧ ∀ y, HasFDerivAt (ballPoint ε) Λ y := by
  let c : Fin 4 → E4 →L[ℝ] ℂ := fun i => Complex.ofRealCLM.comp (ε • EuclideanSpace.proj i)
  refine ⟨(c 0 + Complex.I • c 1).prod (c 2 + Complex.I • c 3), fun v => ?_, fun y => ?_⟩
  · refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [c, ballPoint]
  · refine ((((c 0 + Complex.I • c 1).prod (c 2 + Complex.I • c 3)).hasFDerivAt).const_add
      ((3 / 4 : ℂ), 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    rw [ballPoint_eq]
    simp [c, mul_comm]

private theorem abs_coord_le (y : E4) (i : Fin 4) : |y i| ≤ ‖y‖ :=
  PiLp.norm_apply_le y i

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)
  {σ : Type} {cmp : σ → Fin m} {place : σ → ℂ} {a : σ} {ε : ℝ}

/-- The cone over parallels, in the coordinates of their sheets. -/
theorem mem_cone_iff_sheetMap {K : SphereLink} {dir : σ → ℝ}
    (hK : Shape.IsPlaced T K cmp place dir) {y : E4} : y ∈ K.cone (1 / 2) ↔
      ∃ b, ∃ w : ℂ, 0 ≤ ringFun (w, 0) ∧ y = sheetMap T (cmp b) (place b) (w, 0) := by
  constructor
  · rintro ⟨p, hp, ρ, hρ, rfl⟩
    rw [hK.carrier_eq] at hp
    obtain ⟨b, t, rfl⟩ := hp
    have hρ0 : 0 < ρ := by linarith [hρ.1]
    refine ⟨b, (ρ : ℂ) * Complex.exp (t * Complex.I), ringFun_nonneg_iff.2 ?_, ?_⟩
    · simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0] using hρ
    · rw [sheetMap_polar T _ _ hρ0, add_zero]
      rfl
  · rintro ⟨b, w, hw, rfl⟩
    refine ⟨T (cmp b) (w.arg, place b), hK.carrier_eq ▸ ⟨b, _, rfl⟩, ‖w‖,
      ringFun_nonneg_iff.1 hw, ?_⟩
    rw [sheetMap, add_zero]
    rfl

/-- **The ball of the handle.** -/
theorem IsRoomy.exists_handleBall (h : IsRoomy cmp place a ε) (him : ∀ b, (place b).im = 0)
    {K : SphereLink} {dir : σ → ℝ} (hK : Shape.IsPlaced T K cmp place dir) :
    ∃ b : Ball (Manifold.Orientation.euclidean 4),
      b.image ⊆ Metric.ball 0 1 ∧ (∀ y ∈ b.image, 1 / 2 < ‖y‖) ∧
      handledSheets T cmp place a ε ∩ b.image = b.toFun '' flatHandle ∧
      K.cone (1 / 2) ∩ b.image = b.toFun '' flatDisc ∧
      K.cone (1 / 2) \ b.toFun '' Metric.ball 0 1 =
        handledSheets T cmp place a ε \ b.toFun '' Metric.ball 0 1 ∧
      b.toFun 0 = shellMap T (cmp a) (3 / 4, 0, place a) := by
  obtain ⟨hε, hsmall, hapart, -⟩ := h
  set A := ballPoint ε with hA
  let U : Set E4 := Metric.ball 0 2
  let φ : E4 → E4 := fun y => sheetMap T (cmp a) (place a) (A y)
  have hw : ∀ y ∈ U, 11 / 16 ≤ ‖(A y).1‖ ∧ ‖(A y).1‖ ≤ 14 / 16 := fun y hy => by
    have hy2 := (mem_ball_zero_iff.1 hy).le
    have h0 := abs_le.1 ((abs_coord_le y 0).trans hy2)
    have h1 := abs_le.1 ((abs_coord_le y 1).trans hy2)
    have hre : (A y).1.re = 3 / 4 + ε * y 0 := rfl
    have him' : (A y).1.im = ε * y 1 := rfl
    refine ⟨le_trans ?_ (Complex.re_le_norm _), ?_⟩
    · rw [hre]; nlinarith
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hre, him', abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ 3 / 4 + ε * y 0), abs_mul,
        abs_of_pos hε]
      nlinarith [abs_le.2 h1]
  have hne : ∀ y ∈ U, (A y).1 ≠ 0 := fun y hy =>
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (hw y hy).1)
  obtain ⟨Λ, hΛ, hAd⟩ := hasFDerivAt_ballPoint ε
  have hAc : ContDiff ℝ ∞ A := by
    rw [show A = fun v => ballPoint ε 0 + Λ v from funext fun v => by rw [hΛ]; simp [hA]]
    exact contDiff_const.add Λ.contDiff
  have hUo : IsOpen U := isOpen_ball
  have hφ : ContDiffOn ℝ ∞ φ U :=
    (contDiffOn_sheetMap T (cmp a) (place a)).comp hAc.contDiffOn hne
  have hφi : InjOn φ U := fun y hy y' hy' e => by
    obtain ⟨-, h1, h2⟩ := eq_of_sheetMap_eq T (hne y hy) (hne y' hy') e
    exact injective_ballPoint hε.ne' (Prod.ext h1 (add_left_cancel h2))
  obtain ⟨hV, hg⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hUo hφ hφi fun y hy => by
    have hd : fderiv ℝ φ y =
        (fderiv ℝ (sheetMap T (cmp a) (place a)) (A y)).comp Λ :=
      (((contDiffAt_sheetMap T (cmp a) (place a) (hne y hy)).differentiableAt
        (by simp)).hasFDerivAt.comp y (hAd y)).fderiv
    have hi : Injective (fderiv ℝ φ y) := by
      rw [hd]
      refine (injective_fderiv_sheetMap T (cmp a) (place a) (hne y hy)).comp fun v v' e' => ?_
      have e : Λ v = Λ v' := e'
      rw [hΛ, hΛ, sub_left_inj] at e
      exact injective_ballPoint hε.ne' e
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ φ y).toLinearMap) hi⟩
  have hcU : closedBall (0 : E4) 1 ⊆ U := closedBall_subset_ball (by norm_num)
  obtain ⟨F, b, hF, hb⟩ := exists_ball_of_leftInverse 1 (g := invFunOn φ U) hUo hcU hφ hV
    (mapsTo_image _ _) hg fun y hy => hφi.leftInvOn_invFunOn hy
  have hFn : ∀ y, ‖F y‖ = ‖y‖ := by
    rcases hF with rfl | rfl
    exacts [fun _ => rfl, norm_flipCoord 1]
  have hFF : ∀ y, F (F y) = y := by
    rcases hF with rfl | rfl
    exacts [fun _ => rfl, flipCoord_flipCoord 1]
  have himg : ∀ {s : Set E4}, (∀ y ∈ s, F y ∈ s) → b.toFun '' s = φ '' s := fun {s} hs => by
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨y, hy, rfl⟩
    · exact ⟨F y, hs y hy, (hb y).symm⟩
    · exact ⟨F y, hs y hy, by rw [hb, hFF]⟩
  have hFh : ∀ y ∈ flatHandle, F y ∈ flatHandle := by
    rcases hF with rfl | rfl
    exacts [fun _ hy => hy,
      fun y hy => (FoamCat.KirbyColour.flipCoord_mem_flatHandle (.inl rfl) y).2 hy]
  have hFd : ∀ y ∈ flatDisc, F y ∈ flatDisc := fun y hy => by
    refine ⟨(hFn y).trans_le hy.1, ?_⟩
    rcases hF with rfl | rfl
    · exact hy.2
    · simpa [flipCoord_apply] using hy.2
  have hB : b.image = φ '' closedBall 0 1 :=
    himg fun y hy => by simpa [hFn] using hy
  have hO : b.toFun '' Metric.ball 0 1 = φ '' Metric.ball 0 1 :=
    himg fun y hy => by simpa [hFn] using hy
  -- a point of the ball on a sheet
  have hon : ∀ y ∈ closedBall (0 : E4) 1, ∀ (c : σ) (w : ℂ) (x : ℝ), w ≠ 0 →
      (c = a ∨ x = 0) → φ y = sheetMap T (cmp c) (place c) (w, (x : ℂ)) →
      c = a ∧ w = (A y).1 ∧ x = ε * y 2 ∧ y 3 = 0 := by
    intro y hy c w x hw0 hcx e
    obtain ⟨hi, h1, h2⟩ := eq_of_sheetMap_eq T (hne y (hcU hy)) hw0 e
    have h2i := congrArg Complex.im h2
    have h2r := congrArg Complex.re h2
    simp only [A, ballPoint, Complex.add_im, Complex.add_re, Complex.ofReal_im,
      Complex.ofReal_re, him, zero_add, mul_eq_zero, hε.ne', false_or] at h2i h2r
    have hca : c = a := by
      by_contra hne'
      obtain rfl : x = 0 := hcx.resolve_left hne'
      have h3 := hapart c hi.symm hne'
      rw [Complex.norm_def, Complex.normSq_apply] at h3
      simp only [Complex.sub_re, Complex.sub_im, him, sub_zero, mul_zero, add_zero,
        Real.sqrt_mul_self_eq_abs] at h3
      rw [add_zero] at h2r
      rw [← h2r, add_sub_cancel_left, abs_mul, abs_of_pos hε] at h3
      nlinarith [(abs_coord_le y 2).trans (mem_closedBall_zero_iff.1 hy)]
    subst hca
    exact ⟨rfl, h1.symm, by linarith, h2i⟩
  have hlift : ∀ y : E4, y 3 = 0 →
      φ y = sheetMap T (cmp a) (place a) (lift ((A y).1, ε * y 2)) := fun y hy => by
    refine congrArg (sheetMap T (cmp a) (place a)) (Prod.ext rfl ?_)
    refine Complex.ext ?_ ?_ <;> simp [A, ballPoint, lift_apply, hy]
  have hcoord : ∀ y : E4, handleCoord ε ((A y).1, ε * y 2) = (y 0, y 1, y 2) := fun y => by
    simp [handleCoord, A, ballPoint, hε.ne']
  have hring : ∀ y ∈ closedBall (0 : E4) 1, ∀ x : ℝ, 0 ≤ ringFun ((A y).1, x) := fun y hy x => by
    obtain ⟨h1, h2⟩ := hw y (hcU hy)
    exact ringFun_nonneg_iff.2 ⟨le_trans (by norm_num) h1, h2.trans (by norm_num)⟩
  -- the coordinates of a point of the slice near the handle
  have hback : ∀ q : Slice, distSq (handleCoord ε q) < 1 →
      sheetMap T (cmp a) (place a) (lift q) ∈ φ '' Metric.ball 0 1 := fun q hq => by
    set y : E4 := !₂[ε⁻¹ * (q.1.re - 3 / 4), ε⁻¹ * q.1.im, ε⁻¹ * q.2, 0] with hy
    have e : A y = lift q := by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
        simp [A, ballPoint, hy, lift_apply, mul_inv_cancel_left₀ hε.ne']
    refine ⟨y, ?_, congrArg (sheetMap T (cmp a) (place a)) e⟩
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_four, hy, distSq, handleCoord] using hq
  refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB]
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff, norm_sheetMap]
    linarith [(hw y (hcU hy)).2]
  · rw [hB]
    rintro _ ⟨y, hy, rfl⟩
    rw [norm_sheetMap]
    linarith [(hw y (hcU hy)).1]
  · rw [hB, himg hFh]
    ext z
    constructor
    · rintro ⟨hz, y, hy, rfl⟩
      simp only [handledSheets, mem_iUnion] at hz
      obtain ⟨c, _, ⟨q, hq, rfl⟩, e⟩ := hz
      obtain ⟨rfl, h1, h2, h3⟩ := hon y hy c q.1 q.2 (fst_ne_zero_of_ringFun_nonneg hq.2)
        (by
          by_cases hca : c = a
          · exact .inl hca
          · exact .inr (by simpa [sheetEquation_of_ne hca] using hq.1)) e.symm
      refine ⟨y, mem_flatHandle_iff.2 ⟨mem_closedBall_zero_iff.1 hy, h3, ?_⟩, rfl⟩
      have h4 := hq.1
      rw [sheetEquation_self, handleLevel, show q = ((A y).1, ε * y 2) from Prod.ext h1 h2,
        hcoord] at h4
      exact h4
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2, h3⟩ := mem_flatHandle_iff.1 hy
      have hyc : y ∈ closedBall (0 : E4) 1 := mem_closedBall_zero_iff.2 h1
      refine ⟨?_, mem_image_of_mem φ hyc⟩
      simp only [handledSheets, mem_iUnion]
      refine ⟨a, lift ((A y).1, ε * y 2), ⟨_, ⟨?_, hring y hyc _⟩, rfl⟩, (hlift y h2).symm⟩
      rw [sheetEquation_self, handleLevel, hcoord]
      exact h3
  · rw [hB, himg hFd]
    ext z
    constructor
    · rintro ⟨hz, y, hy, rfl⟩
      obtain ⟨c, w, hw', e⟩ := (mem_cone_iff_sheetMap T hK).1 hz
      obtain ⟨rfl, -, h2, h3⟩ := hon y hy c w 0
        (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ringFun_nonneg_iff.1 hw').1))
        (.inr rfl) (by simpa using e)
      exact ⟨y, ⟨mem_closedBall_zero_iff.1 hy, by simpa [hε.ne'] using h2.symm, h3⟩, rfl⟩
    · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
      have hyc : y ∈ closedBall (0 : E4) 1 := mem_closedBall_zero_iff.2 h1
      refine ⟨(mem_cone_iff_sheetMap T hK).2 ⟨a, (A y).1, hring y hyc 0, ?_⟩,
        mem_image_of_mem φ hyc⟩
      rw [hlift y h3, h2, mul_zero]
      rfl
  · rw [hO]
    ext z
    simp only [mem_sdiff]
    refine and_congr_left fun hz => ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨c, w, hw', rfl⟩ := (mem_cone_iff_sheetMap T hK).1 hc
      simp only [handledSheets, mem_iUnion]
      refine ⟨c, lift (w, 0), ⟨_, ⟨?_, hw'⟩, rfl⟩, by rw [lift_apply, Complex.ofReal_zero]⟩
      by_cases hca : c = a
      · subst hca
        rw [sheetEquation_self]
        refine (handleLevel_eq_zero_iff_of_far hε ?_).2 rfl
        by_contra hfar
        exact hz (by simpa [lift_apply] using hback (w, 0) (by linarith [not_le.1 hfar]))
      · rw [sheetEquation_of_ne hca]
    · simp only [handledSheets, mem_iUnion] at hc
      obtain ⟨c, _, ⟨q, hq, rfl⟩, rfl⟩ := hc
      have hq2 : q.2 = 0 := by
        by_cases hca : c = a
        · subst hca
          have h4 := hq.1
          rw [sheetEquation_self] at h4
          refine (handleLevel_eq_zero_iff_of_far hε ?_).1 h4
          by_contra hfar
          exact hz (hback q (by linarith [not_le.1 hfar]))
        · simpa [sheetEquation_of_ne hca] using hq.1
      refine (mem_cone_iff_sheetMap T hK).2 ⟨c, q.1, ?_, by rw [lift_apply, hq2,
        Complex.ofReal_zero]⟩
      rw [ringFun] at *
      exact hq.2
  · rw [hb, map_zero]
    show sheetMap T (cmp a) (place a) (A 0) = _
    have e : A 0 = (((3 / 4 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I), (0 : ℂ)) := by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [A, ballPoint]
    rw [e, sheetMap_polar T _ _ (by norm_num), add_zero]

end Lasagna

end
