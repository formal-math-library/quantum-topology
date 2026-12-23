/-
The graph of the pants after the move, as a net in the plane.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.PortChange
import Canon.Bridge.Proofs.CGP.State.Pants.Shape
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsReading

/-!
# The image net

The move of the pants takes the ribbons and the coupon of the pants to a
square and arcs in the upper half of the plane `y = 0`, with the free ends and places of the round
pants. The arcs run against the ribbons, as reflection turns them around, and the framing of the
ribbons is taken to vectors that show the left of the ribbons to the viewer.

## Main definitions

* `CGP.PantsMoves.sourceArc`: the ribbons of the pants, run backwards, in the order of the round
  pants.
* `CGP.PantsMoves.imageArc`, `CGP.PantsMoves.imageSquare`, `CGP.PantsMoves.imagePlace`: the net.

## Main results

* `CGP.PantsMoves.IsPantsMove.track`: what the move does along the ribbons.
* `CGP.PantsMoves.IsPantsMove.isPlaneNet`: the image is a net.
* `CGP.PantsMoves.IsPantsMove.free_end`: its free ends are those of the round pants.
-/

noncomputable section

open Set Function Filter Complex
open scoped Manifold ContDiff Topology

namespace CGP.PantsMoves

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Canon (slicePoint sliceCoord slicePoint_sliceCoord sliceCoord_slicePoint slicePoint_injective)
open Canon.RoundPants (region slice slots slot slotPort offset coreX squash)
open RibbonGraphB (smoothStep contDiff_smoothStep smoothStep_of_le smoothStep_of_ge smoothStep_nonneg
  smoothStep_le_one)


/-- The ribbons of the pants of the first construction, run backwards, in the order of the round
pants. -/
def sourceArc : Fin 6 → ℝ → E3 :=
  ![fun t ↦ (-4 + t) • EuclideanSpace.single 0 1, fun t ↦ (-1 + 2 * t) • EuclideanSpace.single 0 1,
    fun t ↦ (3 + t) • EuclideanSpace.single 0 1, fun t ↦ (4 - t) • EuclideanSpace.single 2 1,
    fun t ↦ !₂[-2 + 3 / 2 * smoothStep (1 / 3) (2 / 3) (1 - t), 0, 2 - t],
    fun t ↦ !₂[2 - 3 / 2 * smoothStep (1 / 3) (2 / 3) (1 - t), 0, 2 - t]]

theorem contDiff_sourceArc (i : Fin 6) : ContDiff ℝ ∞ (sourceArc i) := by
  have := contDiff_smoothStep 3⁻¹ (2 / 3)
  fin_cases i <;> simp [sourceArc] <;>
    first
      | fun_prop
      | (refine contDiff_piLp' 2 fun j ↦ ?_
         fin_cases j <;> simp <;> fun_prop)

theorem hasDerivAt_sourceArc (i : Fin 6) (t : ℝ) :
    HasDerivAt (sourceArc i) (deriv (sourceArc i) t) t :=
  ((contDiff_sourceArc i).differentiable (by simp) t).hasDerivAt

private theorem smoothStep_eq_zero {t : ℝ} (h : 2 / 3 ≤ t) :
    smoothStep 3⁻¹ (2 / 3) (1 - t) = 0 :=
  smoothStep_of_le (by norm_num) (by linarith)

private theorem smoothStep_eq_one {t : ℝ} (h : t ≤ 1 / 3) :
    smoothStep 3⁻¹ (2 / 3) (1 - t) = 1 :=
  smoothStep_of_ge (by norm_num) (by linarith)

theorem sourceArc_one (i : Fin 6) (t : ℝ) : sourceArc i t 1 = 0 := by
  fin_cases i <;> simp [sourceArc]

/-- The points of a leg stay within the large shell and apart from the axis. -/
private theorem leg_point {i : Fin 6} (hi : i = 4 ∨ i = 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 / 2 ≤ |sourceArc i t 0| ∧ |sourceArc i t 0| ≤ 2) ∧ sourceArc i t 2 = 2 - t ∧
      (sourceArc i t 0 < 0 ↔ i = 4) ∧ ‖sourceArc i t‖ < 37 / 10 := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (1 - t)
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) (1 - t)
  have hn : ∀ p : E3, p 1 = 0 → |p 0| ≤ 2 → 0 ≤ p 2 → p 2 ≤ 2 → ‖p‖ < 37 / 10 := fun p a b c d ↦ by
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, a]
    nlinarith [abs_le.1 b]
  have e4 : sourceArc 4 t
      = !₂[-2 + 3 / 2 * smoothStep (1 / 3) (2 / 3) (1 - t), 0, 2 - t] := rfl
  have e5 : sourceArc 5 t
      = !₂[2 - 3 / 2 * smoothStep (1 / 3) (2 / 3) (1 - t), 0, 2 - t] := rfl
  rcases hi with rfl | rfl
  · have hb : 1 / 2 ≤ |sourceArc 4 t 0| ∧ |sourceArc 4 t 0| ≤ 2 :=
      ⟨le_abs.2 (Or.inr (by simp [e4] at h1 ⊢; linarith)),
        abs_le.2 ⟨by simp [e4] at h0 ⊢; linarith, by simp [e4] at h1 ⊢; linarith⟩⟩
    refine ⟨hb, by simp [e4], iff_of_true (by simp [e4] at h1 ⊢; linarith) rfl,
      hn _ (sourceArc_one _ t) hb.2 ?_ ?_⟩
    · simp [e4]; linarith [ht.2]
    · simp [e4]; linarith [ht.1]
  · have hb : 1 / 2 ≤ |sourceArc 5 t 0| ∧ |sourceArc 5 t 0| ≤ 2 :=
      ⟨le_abs.2 (Or.inl (by simp [e5] at h1 ⊢; linarith)),
        abs_le.2 ⟨by simp [e5] at h1 ⊢; linarith, by simp [e5] at h0 ⊢; linarith⟩⟩
    refine ⟨hb, by simp [e5], iff_of_false (by simp [e5] at h1 ⊢; linarith) (by decide),
      hn _ (sourceArc_one _ t) hb.2 ?_ ?_⟩
    · simp [e5]; linarith [ht.2]
    · simp [e5]; linarith [ht.1]

/-- The ribbons meet only in their own parameters. -/
theorem injOn_sourceArc :
    InjOn (fun p : Fin 6 × ℝ ↦ sourceArc p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ) 1} := by
  rintro ⟨i, s⟩ hs ⟨j, t⟩ ht e
  change s ∈ Icc (0 : ℝ) 1 at hs
  change t ∈ Icc (0 : ℝ) 1 at ht
  change sourceArc i s = sourceArc j t at e
  have e0 := congrArg (fun v : E3 ↦ v 0) e
  have e2 := congrArg (fun v : E3 ↦ v 2) e
  fin_cases i <;> fin_cases j <;> simp [sourceArc] at e0 e2 ⊢ <;>
    first
      | linarith
      | (exfalso; linarith [hs.1, hs.2, ht.1, ht.2,
          smoothStep_nonneg (1 / 3) (2 / 3) (1 - s), smoothStep_le_one (1 / 3) (2 / 3) (1 - s),
          smoothStep_nonneg (1 / 3) (2 / 3) (1 - t), smoothStep_le_one (1 / 3) (2 / 3) (1 - t)])

/-- The weights of the change of parameter of the coupon for two degrees. -/
def middleWeight (k l : ℤ) : ℝ := if k = 0 then (if l = 0 then 0 else 4) else if l = 0 then -4 else 0

/-- The second weight. -/
def sideWeight (k l : ℤ) : ℝ := if k = 0 ∨ l = 0 then 0 else 81 / 16

theorem isPortWeight (k l : ℤ) : IsPortWeight (middleWeight k l) (sideWeight k l) := by
  unfold IsPortWeight middleWeight sideWeight
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk, hl]

/-- The identity near the unit interval, with small values. -/
def clamp (u : ℝ) : ℝ := 1 / 2 + 6 / 7 * squash (7 / 6 * (u - 1 / 2))

theorem clamp_of_mem {u : ℝ} (h : |u - 1 / 2| ≤ 3 / 5) : clamp u = u := by
  rw [clamp, Canon.RoundPants.squash_of_abs_le (by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 7 / 6 by norm_num)]; linarith)]
  ring

theorem clamp_mem (u : ℝ) : clamp u ∈ Icc (-5 / 14 : ℝ) (19 / 14) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 (Canon.RoundPants.abs_squash_le_one (7 / 6 * (u - 1 / 2)))
  constructor <;> unfold clamp <;> linarith

theorem contDiff_clamp : ContDiff ℝ ∞ clamp := by
  have := Canon.RoundPants.contDiff_squash
  unfold clamp
  fun_prop

/-- The coupon of the pants in coordinates of the plane. -/
def squarePoint (q : ℝ × ℝ) : ℂ := ⟨-1 + 2 * q.1, 2 + q.2⟩

theorem contDiff_squarePoint : ContDiff ℝ ∞ squarePoint :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add contDiff_snd))

/-- The square of the net: the coupon turned by a half turn in itself, with the places moved. -/
def imageSquare (k l : ℤ) (q : ℝ × ℝ) : ℂ :=
  squarePoint (clamp (portChange (middleWeight k l) (sideWeight k l) (1 - q.1, 1 - q.2)).1,
    clamp (1 - q.2))

/-- The place of an arc of the round pants on the square. -/
def imagePlace (k l : ℤ) (i : Fin 6) : ℝ × ℝ :=
  (1 / 2 - 2 * coreX (offset k l) i 0, if i = 3 then 0 else 1)

theorem contDiff_imageSquare (k l : ℤ) : ContDiff ℝ ∞ (imageSquare k l) :=
  contDiff_squarePoint.comp ((contDiff_clamp.comp (contDiff_fst.comp
    (contDiff_portChange.comp ((contDiff_const.sub contDiff_fst).prodMk
      (contDiff_const.sub contDiff_snd))))).prodMk
    (contDiff_clamp.comp (contDiff_const.sub contDiff_snd)))

theorem imageSquare_mem_slice (k l : ℤ) (q : ℝ × ℝ) : imageSquare k l q ∈ slice := by
  obtain ⟨a₁, a₂⟩ := clamp_mem (portChange (middleWeight k l) (sideWeight k l) (1 - q.1, 1 - q.2)).1
  obtain ⟨b₁, b₂⟩ := clamp_mem (1 - q.2)
  have him : (imageSquare k l q).im = 2 + clamp (1 - q.2) := rfl
  have hre : (imageSquare k l q).re = -1 + 2 * clamp
      (portChange (middleWeight k l) (sideWeight k l) (1 - q.1, 1 - q.2)).1 := rfl
  refine Canon.RoundPants.mem_slice.2 ⟨by rw [him]; linarith, ?_, ?_, ?_⟩
  · refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, him, hre]
    nlinarith
  all_goals
    refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
    simp only [add_im, sub_im, im_ofNat, add_zero, sub_zero, him]
    exact lt_abs.2 (Or.inl (by linarith))

private theorem halfTurn_mem {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    ((1 - q.1, 1 - q.2) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 :=
  ⟨⟨by simpa using hq.2.1, by simpa using hq.2.2⟩, by simpa using hq.1.1, by simpa using hq.1.2⟩

/-- Near the square the cut-off is void. -/
theorem imageSquare_eventually (k l : ℤ) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    imageSquare k l =ᶠ[𝓝 q] fun p ↦
      squarePoint (portChange (middleWeight k l) (sideWeight k l) (1 - p.1, 1 - p.2)) := by
  have hm := (isLevelChange_portChange (isPortWeight k l)).bijOn.mapsTo (halfTurn_mem hq)
  have hc : Continuous fun p : ℝ × ℝ ↦
      portChange (middleWeight k l) (sideWeight k l) (1 - p.1, 1 - p.2) :=
    contDiff_portChange.continuous.comp (by fun_prop)
  filter_upwards [((continuous_fst.comp hc).sub continuous_const).abs.continuousAt.eventually
      (eventually_lt_nhds (show |(portChange (middleWeight k l) (sideWeight k l)
        (1 - q.1, 1 - q.2)).1 - 1 / 2| < 3 / 5 from
        abs_lt.2 ⟨by linarith [show (0 : ℝ) ≤ _ from hm.1.1],
          by linarith [show _ ≤ (1 : ℝ) from hm.2.1]⟩)),
    ((continuous_const.sub continuous_snd).sub continuous_const).abs.continuousAt.eventually
      (eventually_lt_nhds (show |(1 - q.2) - 1 / 2| < 3 / 5 from
        abs_lt.2 ⟨by linarith [show q.2 ≤ (1 : ℝ) from hq.2.2],
          by linarith [show (0 : ℝ) ≤ q.2 from hq.1.2]⟩))] with p h₁ h₂
  exact congrArg squarePoint (Prod.ext (clamp_of_mem h₁.le) (clamp_of_mem h₂.le))

theorem imageSquare_eq (k l : ℤ) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    imageSquare k l q =
      squarePoint (portChange (middleWeight k l) (sideWeight k l) (1 - q.1, 1 - q.2)) :=
  (imageSquare_eventually k l hq).self_of_nhds

private theorem hasFDerivAt_squarePoint (p : ℝ × ℝ) :
    HasFDerivAt squarePoint (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
  Complex.equivRealProdCLM.symm.hasFDerivAt.comp p
    (((hasFDerivAt_fst.const_mul (2 : ℝ)).const_add (-1)).prodMk (hasFDerivAt_snd.const_add 2))

/-- The differential of the square. -/
theorem fderiv_imageSquare (k l : ℤ) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (v : ℝ × ℝ) :
    fderiv ℝ (imageSquare k l) q v =
      (⟨-2 * (fderiv ℝ (portChange (middleWeight k l) (sideWeight k l))
          (1 - q.1, 1 - q.2) v).1,
        -(fderiv ℝ (portChange (middleWeight k l) (sideWeight k l))
          (1 - q.1, 1 - q.2) v).2⟩ : ℂ) := by
  have h : HasFDerivAt (fun p ↦
      squarePoint (portChange (middleWeight k l) (sideWeight k l) (1 - p.1, 1 - p.2))) _ q :=
    (hasFDerivAt_squarePoint _).comp q
      ((((contDiff_portChange (a := middleWeight k l) (b := sideWeight k l)).differentiable
        (by simp) _).hasFDerivAt).comp q
          ((hasFDerivAt_fst.const_sub (1 : ℝ)).prodMk (hasFDerivAt_snd.const_sub (1 : ℝ))))
  rw [(imageSquare_eventually k l hq).fderiv_eq, h.fderiv]
  have e : ((-v.1, -v.2) : ℝ × ℝ) = -v := rfl
  simp [e, map_neg]
  rfl

theorem SeenFromLeft.smul_velocity {T ν : E3} (h : SeenFromLeft T ν) {c : ℝ} (hc : 0 < c) :
    SeenFromLeft (c • T) ν := by
  refine ⟨by simp [h.1], h.2.imp id fun ⟨a, b⟩ ↦ ⟨a, ?_⟩⟩
  simp
  nlinarith [mul_pos hc b]

variable {F : E3 ≃ₘ[ℝ] E3} (hF : IsPantsMove F)

/-- The arcs of the net. -/
def imageArc (F : E3 → E3) (i : Fin 6) (t : ℝ) : ℂ := sliceCoord (F (sourceArc i t))

theorem contDiff_imageArc (F : E3 ≃ₘ[ℝ] E3) (i : Fin 6) : ContDiff ℝ ∞ (imageArc F i) :=
  sliceCoord.contDiff.comp (F.contMDiff.contDiff.comp (contDiff_sourceArc i))

theorem hasDerivAt_move (F : E3 ≃ₘ[ℝ] E3) {c : ℝ → E3} {v : E3} {t : ℝ} (h : HasDerivAt c v t) :
    HasDerivAt (fun u ↦ F (c u)) (fderiv ℝ F (c t) v) t :=
  (F.contMDiff.contDiff.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t h

theorem injective_fderiv_move (F : E3 ≃ₘ[ℝ] E3) (p : E3) : Injective (fderiv ℝ F p) := by
  have h := (F.mfderivToContinuousLinearEquiv (by simp) p).injective
  rw [← mfderiv_eq_fderiv]
  exact h

include hF

/-- Along a ribbon: the image is in the open upper half plane and shows its left, in the direction
of the ribbon, to the viewer. -/
theorem IsPantsMove.track (i : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    F (sourceArc i t) 1 = 0 ∧ 0 < F (sourceArc i t) 2 ∧
      SeenFromLeft (-fderiv ℝ F (sourceArc i t) (deriv (sourceArc i) t))
        (-fderiv ℝ F (sourceArc i t) (EuclideanSpace.single 1 1)) := by
  obtain ⟨ht0, ht1⟩ := ht
  set e₀ : E3 := EuclideanSpace.single 0 1
  set e₂ : E3 := EuclideanSpace.single 2 1
  have axis : ∀ (x c : ℝ), 0 < c → sourceArc i t = x • e₀ →
      HasDerivAt (sourceArc i) (c • e₀) t → |x| ≤ 4 → 1 ≤ |x + 2| → 1 ≤ |x - 2| →
      F (sourceArc i t) 1 = 0 ∧ 0 < F (sourceArc i t) 2 ∧
        SeenFromLeft (-fderiv ℝ F (sourceArc i t) (deriv (sourceArc i) t))
          (-fderiv ℝ F (sourceArc i t) (EuclideanSpace.single 1 1)) := by
    intro x c hc hx hd h4 ha hb
    obtain ⟨h1, h2, h3⟩ := hF.axis x h4 ha hb
    rw [hd.deriv, map_smul, hx, ← smul_neg]
    exact ⟨h1, h2, h3.smul_velocity hc⟩
  have upright : ∀ p, sourceArc i t = p → F p = p → fderiv ℝ F p e₂ = e₂ →
      HasDerivAt (sourceArc i) (-e₂) t → p 1 = 0 → 0 < p 2 →
      SeenFromLeft e₂ (-fderiv ℝ F p (EuclideanSpace.single 1 1)) →
      F (sourceArc i t) 1 = 0 ∧ 0 < F (sourceArc i t) 2 ∧
        SeenFromLeft (-fderiv ℝ F (sourceArc i t) (deriv (sourceArc i) t))
          (-fderiv ℝ F (sourceArc i t) (EuclideanSpace.single 1 1)) := by
    intro p hp hFp hd hder h1 h2 h3
    rw [hp, hder.deriv, map_neg, neg_neg, hd, hFp]
    exact ⟨h1, h2, h3⟩
  have hlin : ∀ a b : ℝ, HasDerivAt (fun u : ℝ ↦ (a + b * u) • e₀) (b • e₀) t := fun a b ↦ by
    simpa using (((hasDerivAt_id t).const_mul b).const_add a).smul_const e₀
  have hleg : ∀ j : Fin 6, j = 4 ∨ j = 5 → i = j →
      F (sourceArc i t) 1 = 0 ∧ 0 < F (sourceArc i t) 2 ∧
        SeenFromLeft (-fderiv ℝ F (sourceArc i t) (deriv (sourceArc i) t))
          (-fderiv ℝ F (sourceArc i t) (EuclideanSpace.single 1 1)) := by
    intro j hj hij
    subst hij
    obtain ⟨hx, hz, -, hn⟩ := leg_point hj ⟨ht0, ht1⟩
    by_cases h : t < 7 / 10
    · have hz' : 13 / 10 < sourceArc i t 2 := by rw [hz]; linarith
      have he : (⇑F) =ᶠ[𝓝 (sourceArc i t)] id := by
        filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
          (eventually_gt_nhds hz'), continuous_norm.continuousAt.eventually (eventually_lt_nhds hn)]
          with p a b using hF.apply_high p a b
      have hd : fderiv ℝ F (sourceArc i t) = ContinuousLinearMap.id ℝ E3 :=
        he.fderiv_eq.trans fderiv_id
      rw [he.self_of_nhds, hd]
      refine ⟨sourceArc_one i t, by rw [id, hz]; linarith, ?_, Or.inl (by simp)⟩
      have := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_sourceArc i t)).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ sourceArc_one i u))
      simpa using this
    · rw [not_lt] at h
      obtain ⟨c, hc, hci⟩ : ∃ c : E3, (c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0]) ∧
          ∀ u, 2 / 3 ≤ u → sourceArc i u = c + (2 - u) • e₂ := by
        rcases hj with rfl | rfl
        · refine ⟨_, Or.inl rfl, fun u hu ↦ ?_⟩
          ext m; fin_cases m <;> simp [sourceArc, e₂, smoothStep_eq_zero hu]
        · refine ⟨_, Or.inr rfl, fun u hu ↦ ?_⟩
          ext m; fin_cases m <;> simp [sourceArc, e₂, smoothStep_eq_zero hu]
      obtain ⟨h1, h2, h3⟩ := hF.above c hc (2 - t) ⟨by linarith, by linarith⟩
      refine upright _ (hci t (by linarith)) h1 h2 ?_ ?_ ?_ h3
      · refine (show HasDerivAt (fun u : ℝ ↦ c + (2 - u) • e₂) (-e₂) t by
          simpa using (((hasDerivAt_id t).const_sub (2 : ℝ)).smul_const e₂).const_add c)
            |>.congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds (show 2 / 3 < t by linarith)] with u hu using hci u hu.le
      all_goals rcases hc with rfl | rfl <;> simp [e₂] <;> linarith
  fin_cases i
  · refine axis (-4 + t) 1 one_pos rfl (by simpa [sourceArc] using hlin (-4) 1)
      (abs_le.2 ⟨by linarith, by linarith⟩) (le_abs.2 (Or.inr (by linarith)))
      (le_abs.2 (Or.inr (by linarith)))
  · refine axis (-1 + 2 * t) 2 two_pos rfl (hlin (-1) 2)
      (abs_le.2 ⟨by linarith, by linarith⟩) (le_abs.2 (Or.inl (by linarith)))
      (le_abs.2 (Or.inr (by linarith)))
  · refine axis (3 + t) 1 one_pos rfl (by simpa [sourceArc] using hlin 3 1)
      (abs_le.2 ⟨by linarith, by linarith⟩) (le_abs.2 (Or.inl (by linarith)))
      (le_abs.2 (Or.inl (by linarith)))
  · obtain ⟨h1, h2, h3⟩ := hF.vertical (4 - t) ⟨by linarith, by linarith⟩
    exact upright _ rfl h1 h2
      (by simpa [sourceArc] using ((hasDerivAt_id t).const_sub (4 : ℝ)).smul_const e₂)
      (sourceArc_one _ t) (by simp [sourceArc]; linarith) h3
  · exact hleg 4 (Or.inl rfl) rfl
  · exact hleg 5 (Or.inr rfl) rfl

theorem IsPantsMove.slicePoint_imageArc (i : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slicePoint (imageArc F i t) = F (sourceArc i t) :=
  slicePoint_sliceCoord (hF.track i ht).1

theorem IsPantsMove.slicePoint_deriv_imageArc (i : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slicePoint (deriv (imageArc F i) t) =
      fderiv ℝ F (sourceArc i t) (deriv (sourceArc i) t) := by
  have h := sliceCoord.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_move F (hasDerivAt_sourceArc i t))
  rw [show imageArc F i = sliceCoord ∘ fun u ↦ F (sourceArc i u) from rfl, h.deriv]
  refine slicePoint_sliceCoord ?_
  have := (hF.track i ht).2.2.1
  simpa using this

/-- The coupon does not move. -/
theorem IsPantsMove.apply_square {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    F (slicePoint (squarePoint p)) = slicePoint (squarePoint p) := by
  refine hF.apply_high _ ?_ ?_
  · simp [squarePoint]
    linarith [show (0 : ℝ) ≤ p.2 from hp.1.2]
  · rw [Canon.norm_slicePoint]
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [squarePoint]
    nlinarith [show (0 : ℝ) ≤ p.1 from hp.1.1, show p.1 ≤ (1 : ℝ) from hp.2.1,
      show (0 : ℝ) ≤ p.2 from hp.1.2, show p.2 ≤ (1 : ℝ) from hp.2.2]

/-- An inner point of a ribbon goes into the slice off the square. -/
theorem IsPantsMove.imageArc_mem (k l : ℤ) (i : Fin 6) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    imageArc F i t ∈ slice \ imageSquare k l '' Icc 0 1 := by
  have htI := Ioo_subset_Icc_self ht
  constructor
  · rw [Canon.RoundPants.slice_eq]
    refine ⟨?_, ?_⟩
    · rw [hF.slicePoint_imageArc i htI]
      have hin : sourceArc i t ∈ interior region := by
        rw [Canon.RoundPants.interior_region]
        have hsq : ∀ p : E3, ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := fun p ↦ by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp
        simp only [← sq_lt_sq₀ (norm_nonneg _) (show (0 : ℝ) ≤ 4 by norm_num),
          ← sq_lt_sq₀ (show (0 : ℝ) ≤ 1 by norm_num) (norm_nonneg _), hsq]
        simp [Canon.RoundPants.leftCentre, Canon.RoundPants.rightCentre, sourceArc_one]
        obtain ⟨h0, h1⟩ := ht
        by_cases hi : i = 4 ∨ i = 5
        · obtain ⟨⟨hx, hx'⟩, hz, -, -⟩ := leg_point hi htI
          rw [hz]
          refine ⟨?_, ?_, ?_⟩ <;> nlinarith [abs_le.1 hx', sq_nonneg (sourceArc i t 0 + 2),
            sq_nonneg (sourceArc i t 0 - 2)]
        · fin_cases i <;> simp at hi <;> simp [sourceArc] <;> (repeat' constructor) <;>
            first | nlinarith | exact lt_abs.2 (Or.inl (by linarith)) | exact lt_abs.2 (Or.inr (by linarith))
      have himg : (F.toHomeomorph : E3 → E3) '' interior region = interior region := by
        rw [Homeomorph.image_interior]
        exact congrArg interior hF.image_region
      exact himg ▸ ⟨_, hin, rfl⟩
    · have := (hF.track i htI).2.1
      simpa [imageArc] using this
  · rintro ⟨q, hq, e⟩
    have hm := (isLevelChange_portChange (isPortWeight k l)).bijOn.mapsTo (halfTurn_mem hq)
    rw [imageSquare_eq k l hq] at e
    have e' : sourceArc i t = slicePoint (squarePoint
        (portChange (middleWeight k l) (sideWeight k l) (1 - q.1, 1 - q.2))) :=
      F.injective ((hF.slicePoint_imageArc i htI).symm.trans
        ((congrArg slicePoint e).symm.trans (hF.apply_square hm).symm))
    have e2 := congrArg (fun v : E3 ↦ v 2) e'
    simp [squarePoint] at e2
    have h1 : (portChange (middleWeight k l) (sideWeight k l) (1 - q.1, 1 - q.2)).2 ≤ 1 := hm.2.2
    have h0 : 0 ≤ (portChange (middleWeight k l) (sideWeight k l) (1 - q.1, 1 - q.2)).2 := hm.1.2
    by_cases hi : i = 4 ∨ i = 5
    · rw [(leg_point hi htI).2.1] at e2
      linarith [ht.1]
    · fin_cases i <;> simp at hi <;> simp [sourceArc] at e2 <;> linarith [ht.1, ht.2]

omit hF in
private theorem turnFamily_one_side {x : ℝ} (hx : x ^ 2 = 1) :
    turnFamily 1 !₂[x, 0, 0] = (!₂[4 / 5 * x, 0, 3 / 5] : E3) := by
  rw [turnFamily_side 1 hx 0]
  have hs : √(16 / 25 : ℝ) = 4 / 5 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  simp only [Real.smoothTransition.one]
  norm_num [hs, mul_comm]

/-- The free ends are those of the round pants, with speeds in the same directions. -/
theorem IsPantsMove.free_end (δ : ℝ) (i : Fin 6) (b : Fin 2) (hb : slotPort i ≠ some b) :
    imageArc F i (b : ℕ) = sliceCoord (Canon.RoundPants.core δ i (b : ℕ)) ∧ ∃ a : ℝ, 0 < a ∧
      deriv (imageArc F i) (b : ℕ) = a • sliceCoord (Canon.RoundPants.speed δ i (b : ℕ)) := by
  have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  set e₀ : E3 := EuclideanSpace.single 0 1
  set e₂ : E3 := EuclideanSpace.single 2 1
  -- an end on the first axis, met radially
  have radial : ∀ (c : E3) (ρ : ℝ), (c = !₂[-2, 0, 0] ∧ ρ = 1 ∨ c = !₂[2, 0, 0] ∧ ρ = 1 ∨
      c = 0 ∧ ρ = 4) → ∀ (x σ : ℝ), x ^ 2 = 1 →
      (∀ u, sourceArc i u = c + (ρ + σ * (u - (b : ℕ))) • !₂[x, 0, 0]) →
      F (sourceArc i (b : ℕ)) = c + ρ • !₂[4 / 5 * x, 0, 3 / 5] ∧
        deriv (imageArc F i) (b : ℕ) = σ • sliceCoord !₂[4 / 5 * x, 0, 3 / 5] := by
    intro c ρ hc x σ hx hu
    have hnorm : ‖(!₂[x, 0, 0] : E3)‖ = 1 := SphereAdaptor.norm_eq_one_iff.2 (by simp [hx])
    have hval : ∀ s : ℝ, |s - ρ| ≤ 1 / 20 →
        F (c + s • !₂[x, 0, 0]) = c + s • !₂[4 / 5 * x, 0, 3 / 5] := by
      intro s hs
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hF.apply_small _ (Or.inl rfl) s hs _ hnorm, turnFamily_one_side hx]
      · rw [hF.apply_small _ (Or.inr rfl) s hs _ hnorm, turnFamily_one_side hx]
      · rw [zero_add, zero_add, hF.apply_large s hs _ hnorm, turnFamily_one_side hx]
    refine ⟨?_, ?_⟩
    · rw [hu, sub_self, mul_zero, add_zero, hval ρ (by simp)]
    · have he : imageArc F i =ᶠ[𝓝 ((b : ℕ) : ℝ)] fun u ↦
          sliceCoord c + (ρ + σ * (u - (b : ℕ))) • sliceCoord !₂[4 / 5 * x, 0, 3 / 5] := by
        have hcont : Continuous fun u : ℝ ↦ |σ * (u - (b : ℕ))| := by fun_prop
        filter_upwards [hcont.continuousAt.eventually
          (eventually_lt_nhds (b := (1 / 20 : ℝ)) (by simp))] with u hu'
        rw [imageArc, hu, hval _ (by simpa using hu'.le), map_add, map_smul]
      refine (HasDerivAt.congr_of_eventuallyEq ?_ he).deriv
      simpa using ((((hasDerivAt_id ((b : ℕ) : ℝ)).sub_const ((b : ℕ) : ℝ)).const_mul σ
        ).const_add ρ).smul_const (sliceCoord !₂[4 / 5 * x, 0, 3 / 5]) |>.const_add (sliceCoord c)
  -- an end on a vertical ray
  have upright : ∀ p, sourceArc i (b : ℕ) = p → F p = p → fderiv ℝ F p e₂ = e₂ →
      HasDerivAt (sourceArc i) (-e₂) (b : ℕ) →
      imageArc F i (b : ℕ) = sliceCoord p ∧ deriv (imageArc F i) (b : ℕ) = -I := by
    intro p hp hFp hd hder
    refine ⟨by rw [imageArc, hp, hFp], slicePoint_injective ?_⟩
    rw [hF.slicePoint_deriv_imageArc i hbI, hp, hder.deriv, map_neg, hd]
    ext m
    fin_cases m <;> simp [e₂]
  have leg : i = 4 ∨ i = 5 → (b : ℕ) = 1 → ∀ c : E3, (c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0]) →
      (∀ u, 2 / 3 ≤ u → sourceArc i u = c + (2 - u) • e₂) →
      imageArc F i (b : ℕ) = sliceCoord (c + (1 : ℝ) • e₂) ∧
        deriv (imageArc F i) (b : ℕ) = -I := by
    intro _ hb1 c hc hci
    obtain ⟨h1, h2, -⟩ := hF.above c hc 1 ⟨le_rfl, by norm_num⟩
    refine upright _ ?_ h1 h2 ?_
    · rw [hb1, hci _ (by norm_num), show (2 : ℝ) - ((1 : ℕ) : ℝ) = 1 by norm_num]
    · rw [hb1]
      refine (show HasDerivAt (fun u : ℝ ↦ c + (2 - u) • e₂) (-e₂) ((1 : ℕ) : ℝ) by
        simpa using (((hasDerivAt_id ((1 : ℕ) : ℝ)).const_sub (2 : ℝ)).smul_const
          e₂).const_add c).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds (show (2 / 3 : ℝ) < ((1 : ℕ) : ℝ) by norm_num)]
        with u hu using hci u hu.le
  fin_cases i <;> fin_cases b <;> simp [slotPort] at hb
  · obtain ⟨h1, h2⟩ := radial 0 4 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (-1) (-1) (by norm_num) fun u ↦ by
      ext m; fin_cases m <;> simp [sourceArc]
      ring
    refine ⟨?_, 2, two_pos, ?_⟩
    · rw [imageArc, h1]
      apply Complex.ext <;> simp [Canon.RoundPants.core, Canon.RoundPants.coreZ, coreX] <;> norm_num
    · rw [h2]
      apply Complex.ext <;> simp [Canon.RoundPants.speed, Canon.RoundPants.speedX,
        Canon.RoundPants.speedZ] <;> norm_num
  · obtain ⟨h1, h2⟩ := radial !₂[-2, 0, 0] 1 (Or.inl ⟨rfl, rfl⟩) (-1) (-1) (by norm_num) fun u ↦ by
      ext m; fin_cases m <;> simp [sourceArc]
      ring
    refine ⟨?_, 2, two_pos, ?_⟩
    · rw [imageArc, h1]
      apply Complex.ext <;> simp [Canon.RoundPants.core, Canon.RoundPants.coreZ, coreX] <;> norm_num
    · rw [h2]
      apply Complex.ext <;> simp [Canon.RoundPants.speed, Canon.RoundPants.speedX,
        Canon.RoundPants.speedZ] <;> norm_num
  · obtain ⟨h1, h2⟩ := radial !₂[-2, 0, 0] 1 (Or.inl ⟨rfl, rfl⟩) 1 2 (by norm_num) fun u ↦ by
      ext m; fin_cases m <;> simp [sourceArc]
      ring
    refine ⟨?_, 2 / 3, by norm_num, ?_⟩
    · rw [imageArc, h1]
      apply Complex.ext <;> simp [Canon.RoundPants.core, Canon.RoundPants.coreZ, coreX,
        Canon.RoundPants.bend]
      norm_num
    · rw [h2]
      apply Complex.ext <;> simp [Canon.RoundPants.speed, Canon.RoundPants.speedX,
        Canon.RoundPants.speedZ] <;> norm_num
  · obtain ⟨h1, h2⟩ := radial !₂[2, 0, 0] 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (-1) (-2) (by norm_num)
      fun u ↦ by
        ext m; fin_cases m <;> simp [sourceArc]
        ring
    refine ⟨?_, 2 / 3, by norm_num, ?_⟩
    · rw [imageArc, h1]
      apply Complex.ext <;> simp [Canon.RoundPants.core, Canon.RoundPants.coreZ, coreX,
        Canon.RoundPants.bend] <;> norm_num
    · rw [h2]
      apply Complex.ext <;> simp [Canon.RoundPants.speed, Canon.RoundPants.speedX,
        Canon.RoundPants.speedZ] <;> norm_num
  · obtain ⟨h1, h2⟩ := radial !₂[2, 0, 0] 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) 1 1 (by norm_num)
      fun u ↦ by
        ext m; fin_cases m <;> simp [sourceArc]
        ring
    refine ⟨?_, 2, two_pos, ?_⟩
    · rw [imageArc, h1]
      apply Complex.ext <;> simp [Canon.RoundPants.core, Canon.RoundPants.coreZ, coreX]
      norm_num
    · rw [h2]
      apply Complex.ext <;> simp [Canon.RoundPants.speed, Canon.RoundPants.speedX,
        Canon.RoundPants.speedZ] <;> norm_num
  · obtain ⟨h1, h2⟩ := radial 0 4 (Or.inr (Or.inr ⟨rfl, rfl⟩)) 1 1 (by norm_num) fun u ↦ by
      ext m; fin_cases m <;> simp [sourceArc]
      ring
    refine ⟨?_, 2, two_pos, ?_⟩
    · rw [imageArc, h1]
      apply Complex.ext <;> simp [Canon.RoundPants.core, Canon.RoundPants.coreZ, coreX] <;> norm_num
    · rw [h2]
      apply Complex.ext <;> simp [Canon.RoundPants.speed, Canon.RoundPants.speedX,
        Canon.RoundPants.speedZ] <;> norm_num
  · obtain ⟨h1, h2, -⟩ := hF.vertical 4 ⟨by norm_num, le_rfl⟩
    obtain ⟨h3, h4⟩ := upright _ (by ext m; fin_cases m <;> simp [sourceArc]) h1 h2
      (by simpa [sourceArc] using ((hasDerivAt_id (0 : ℝ)).const_sub (4 : ℝ)).smul_const e₂)
    refine ⟨?_, 4 / 5, by norm_num, ?_⟩
    · rw [h3]
      apply Complex.ext <;> simp [Canon.RoundPants.core, Canon.RoundPants.coreZ, coreX]
    · rw [h4]
      apply Complex.ext <;> simp [Canon.RoundPants.speed, Canon.RoundPants.speedX,
        Canon.RoundPants.speedZ, Canon.RoundPants.squareHalf]
      norm_num
  · obtain ⟨h3, h4⟩ := leg (Or.inl rfl) rfl !₂[-2, 0, 0] (Or.inl rfl) fun u hu ↦ by
      ext m; fin_cases m <;> simp [sourceArc, e₂, smoothStep_eq_zero hu]
    refine ⟨?_, 4 / 5, by norm_num, ?_⟩
    · rw [h3]
      apply Complex.ext <;> simp [Canon.RoundPants.core, Canon.RoundPants.coreZ, coreX, e₂,
        Canon.RoundPants.squareHalf] <;> ring
    · rw [h4]
      apply Complex.ext <;> simp [Canon.RoundPants.speed, Canon.RoundPants.speedX,
        Canon.RoundPants.speedZ, Canon.RoundPants.squareHalf]
      norm_num
  · obtain ⟨h3, h4⟩ := leg (Or.inr rfl) rfl !₂[2, 0, 0] (Or.inr rfl) fun u hu ↦ by
      ext m; fin_cases m <;> simp [sourceArc, e₂, smoothStep_eq_zero hu]
    refine ⟨?_, 4 / 5, by norm_num, ?_⟩
    · rw [h3]
      apply Complex.ext <;> simp [Canon.RoundPants.core, Canon.RoundPants.coreZ, coreX, e₂,
        Canon.RoundPants.squareHalf]
      ring
    · rw [h4]
      apply Complex.ext <;> simp [Canon.RoundPants.speed, Canon.RoundPants.speedX,
        Canon.RoundPants.speedZ, Canon.RoundPants.squareHalf]
      norm_num

/-- An end on the coupon: the place, the point and the direction there. -/
theorem IsPantsMove.port_end (k l : ℤ) (i : Fin 6) (hi : i ∈ slots k l) (b : Fin 2)
    (hb : slotPort i = some b) :
    (imagePlace k l i).1 ∈ Ioo (0 : ℝ) 1 ∧ (imagePlace k l i).2 ∈ ({0, 1} : Set ℝ) ∧
      imageArc F i (b : ℕ) = imageSquare k l (imagePlace k l i) ∧
      (∃ a : ℝ, 0 < a ∧ deriv (imageArc F i) (b : ℕ) =
        a • fderiv ℝ (imageSquare k l) (imagePlace k l i) (0, 1)) ∧
      ∃ κ : ℝ, 0 < κ ∧ I * fderiv ℝ (imageSquare k l) (imagePlace k l i) (1, 0) =
        κ • fderiv ℝ (imageSquare k l) (imagePlace k l i) (0, 1) := by
  set A := middleWeight k l
  set B := sideWeight k l
  set p := imagePlace k l i
  have hw := isPortWeight k l
  -- the point, once the place is known
  have finish : ∀ (x y z : ℝ), p = (x, y) → x ∈ Ioo (0 : ℝ) 1 → (y = 0 ∨ y = 1) →
      portChange A B (1 - x, 1 - y) = ((z + 1) / 2, 1 - y) →
      sourceArc i (b : ℕ) = slicePoint (⟨z, 3 - y⟩ : ℂ) →
      HasDerivAt (sourceArc i) (-EuclideanSpace.single 2 1) (b : ℕ) →
      (imagePlace k l i).1 ∈ Ioo (0 : ℝ) 1 ∧ (imagePlace k l i).2 ∈ ({0, 1} : Set ℝ) ∧
        imageArc F i (b : ℕ) = imageSquare k l p ∧
        (∃ a : ℝ, 0 < a ∧ deriv (imageArc F i) (b : ℕ) =
          a • fderiv ℝ (imageSquare k l) p (0, 1)) ∧
        ∃ κ : ℝ, 0 < κ ∧ I * fderiv ℝ (imageSquare k l) p (1, 0) =
          κ • fderiv ℝ (imageSquare k l) p (0, 1) := by
    intro x y z hp hx hy hport hsrc hder
    have hyI : y ∈ Icc (0 : ℝ) 1 := by rcases hy with rfl | rfl <;> simp
    have hpI : p ∈ Icc (0 : ℝ × ℝ) 1 := by
      rw [hp]; exact ⟨⟨hx.1.le, hyI.1⟩, hx.2.le, hyI.2⟩
    have hlev : ((1 - p.1, 1 - p.2) : ℝ × ℝ).2 = 0 ∨ ((1 - p.1, 1 - p.2) : ℝ × ℝ).2 = 1 := by
      rw [hp]; rcases hy with rfl | rfl <;> simp
    have hsq : squarePoint ((z + 1) / 2, 1 - y) = ⟨z, 3 - y⟩ := by
      apply Complex.ext <;> simp [squarePoint] <;> ring
    have hzI : ((z + 1) / 2, 1 - y) ∈ Icc (0 : ℝ × ℝ) 1 := hport ▸
      (isLevelChange_portChange hw).bijOn.mapsTo (halfTurn_mem (q := (x, y)) (hp ▸ hpI))
    have hFfix : F (sourceArc i (b : ℕ)) = sourceArc i (b : ℕ) := by
      rw [hsrc, ← hsq]; exact hF.apply_square hzI
    have hd : fderiv ℝ F (sourceArc i (b : ℕ)) = ContinuousLinearMap.id ℝ E3 := by
      refine (Filter.EventuallyEq.fderiv_eq ?_).trans fderiv_id
      have h1 : 13 / 10 < sourceArc i (b : ℕ) 2 := by rw [hsrc]; simp; linarith [hyI.2]
      have h2 : ‖sourceArc i (b : ℕ)‖ < 37 / 10 := by
        rw [hsrc, Canon.norm_slicePoint]
        refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h₁ : 0 ≤ (z + 1) / 2 := hzI.1.1
        have h₂ : (z + 1) / 2 ≤ 1 := hzI.2.1
        simp
        nlinarith [hyI.1, hyI.2]
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
        (eventually_gt_nhds h1), continuous_norm.continuousAt.eventually (eventually_lt_nhds h2)]
        with q a c using hF.apply_high q a c
    have hderiv : deriv (imageArc F i) (b : ℕ) = -I := slicePoint_injective (by
      rw [hF.slicePoint_deriv_imageArc i (by fin_cases b <;> simp), hd, hder.deriv]
      ext m; fin_cases m <;> simp)
    have h01 : fderiv ℝ (imageSquare k l) p (0, 1) = -I := by
      rw [fderiv_imageSquare k l hpI, fderiv_portChange hlev]
      apply Complex.ext <;> simp
    refine ⟨by show p.1 ∈ _; rw [hp]; exact hx, by show p.2 ∈ _; rw [hp]; simpa using hy, ?_,
      ⟨1, one_pos, by rw [h01, hderiv, one_smul]⟩, 2 *
        (1 + (1 - Real.smoothTransition (1 - p.2)) * deriv (portShift A B) (1 - p.1)),
      mul_pos two_pos (portChange_slope_pos hw ⟨by rw [hp]; linarith [hx.2],
        by rw [hp]; linarith [hx.1]⟩ _), ?_⟩
    · rw [imageArc, hFfix, hsrc, sliceCoord_slicePoint, imageSquare_eq k l hpI, hp, hport, hsq]
    · rw [h01, fderiv_imageSquare k l hpI, fderiv_portChange hlev]
      apply Complex.ext <;> simp [A, B]
  have hδ := Canon.RoundPants.offset_mem k l
  rw [Canon.RoundPants.mem_slots] at hi
  fin_cases i <;> fin_cases b <;> simp [slotPort] at hb
  · refine finish (1 / 2) 0 0 (by simp [p, imagePlace, coreX]) ⟨by norm_num, by norm_num⟩
      (Or.inl rfl) ?_ ?_ ?_
    · rw [show (1 : ℝ) - 0 = 1 by norm_num, portChange_top]
      norm_num
    · ext m; fin_cases m <;> simp [sourceArc]
      norm_num
    · simpa [sourceArc] using ((hasDerivAt_id (1 : ℝ)).const_sub (4 : ℝ)).smul_const
        (EuclideanSpace.single 2 1 : E3)
  all_goals simp [Canon.RoundPants.legDegree] at hi
  · refine finish (1 / 2 + 2 * offset k l) 1 (-1 / 2)
      (by simp [p, imagePlace, coreX, Canon.RoundPants.step_zero])
      ⟨by linarith [hδ.1], by linarith [hδ.2, Canon.RoundPants.portOffset_le]⟩ (Or.inr rfl) ?_ ?_ ?_
    · rw [sub_self, portChange_bottom]
      refine Prod.ext ?_ rfl
      by_cases hl : l = 0 <;>
        simp [A, B, middleWeight, sideWeight, portShift, offset, hi, hl,
          Canon.RoundPants.portOffset] <;> norm_num
    · have h1 : smoothStep (1 / 3) (2 / 3) 1 = 1 := smoothStep_of_ge (by norm_num) (by norm_num)
      rw [show ((⟨0, by norm_num⟩ : Fin 2) : ℕ) = 0 from rfl, Nat.cast_zero]
      ext m; fin_cases m <;> simp [sourceArc] <;> norm_num [h1]
    · refine (show HasDerivAt (fun u : ℝ ↦ (!₂[-1 / 2, 0, 2] : E3) + (-u) •
          EuclideanSpace.single 2 1) (-EuclideanSpace.single 2 1) ((0 : ℕ) : ℝ) by
        simpa using ((hasDerivAt_id ((0 : ℕ) : ℝ)).neg.smul_const
          (EuclideanSpace.single 2 1 : E3)).const_add (!₂[-1 / 2, 0, 2] : E3)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds (show ((0 : ℕ) : ℝ) < 1 / 3 by norm_num)] with u hu
      ext m; fin_cases m <;> simp [sourceArc, smoothStep_eq_one hu.le] <;> ring
  · refine finish (1 / 2 - 2 * offset k l) 1 (1 / 2)
      (by simp [p, imagePlace, coreX, Canon.RoundPants.step_zero])
      ⟨by linarith [hδ.2, Canon.RoundPants.portOffset_le], by linarith [hδ.1]⟩ (Or.inr rfl) ?_ ?_ ?_
    · rw [sub_self, portChange_bottom]
      refine Prod.ext ?_ rfl
      by_cases hk : k = 0 <;>
        simp [A, B, middleWeight, sideWeight, portShift, offset, hi, hk,
          Canon.RoundPants.portOffset] <;> norm_num
    · have h1 : smoothStep (1 / 3) (2 / 3) 1 = 1 := smoothStep_of_ge (by norm_num) (by norm_num)
      rw [show ((⟨0, by norm_num⟩ : Fin 2) : ℕ) = 0 from rfl, Nat.cast_zero]
      ext m; fin_cases m <;> simp [sourceArc] <;> norm_num [h1]
    · refine (show HasDerivAt (fun u : ℝ ↦ (!₂[1 / 2, 0, 2] : E3) + (-u) •
          EuclideanSpace.single 2 1) (-EuclideanSpace.single 2 1) ((0 : ℕ) : ℝ) by
        simpa using ((hasDerivAt_id ((0 : ℕ) : ℝ)).neg.smul_const
          (EuclideanSpace.single 2 1 : E3)).const_add (!₂[1 / 2, 0, 2] : E3)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds (show ((0 : ℕ) : ℝ) < 1 / 3 by norm_num)] with u hu
      ext m; fin_cases m <;> simp [sourceArc, smoothStep_eq_one hu.le] <;> ring

/-- The image is a net in the slice. -/
theorem IsPantsMove.isPlaneNet (k l : ℤ) :
    Canon.RoundPants.IsPlaneNet (imageSquare k l)
      (fun j : Fin (slots k l).length ↦ imageArc F (slot k l j))
      (fun j ↦ slotPort (slot k l j)) fun j ↦ imagePlace k l (slot k l j) where
  contDiff_square := contDiff_imageSquare k l
  injOn_square p hp q hq e := by
    rw [imageSquare_eq k l hp, imageSquare_eq k l hq] at e
    have e' := (isLevelChange_portChange (isPortWeight k l)).bijOn.injOn (halfTurn_mem hp)
      (halfTurn_mem hq) (Prod.ext (by have := congrArg Complex.re e; simp [squarePoint] at this; linarith)
        (by have := congrArg Complex.im e; simp [squarePoint] at this; linarith))
    simp only [Prod.mk.injEq, sub_right_inj] at e'
    exact Prod.ext e'.1 e'.2
  injective_fderiv p hp := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    rw [fderiv_imageSquare k l hp] at hv
    have h1 := congrArg Complex.re hv
    have h2 := congrArg Complex.im hv
    simp at h1 h2
    have hL := isLevelChange_portChange (isPortWeight k l)
    have hm := halfTurn_mem hp
    set q : ℝ × ℝ := (1 - p.1, 1 - p.2)
    set D := fderiv ℝ (portChange (middleWeight k l) (sideWeight k l)) q
    have hsnd : (D v).2 = v.2 := by
      have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp q
        ((contDiff_portChange (a := middleWeight k l) (b := sideWeight k l)).differentiable
          (by simp) q).hasFDerivAt
      exact DFunLike.congr_fun (h.unique (hasFDerivAt_snd (p := q))) v
    rw [hsnd] at h2
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [h2])
    rw [e, map_smul, Prod.smul_fst, smul_eq_mul, mul_eq_zero] at h1
    exact Prod.ext (h1.resolve_right (hL.pos q hm).ne') h2
  mapsTo_square p _ := imageSquare_mem_slice k l p
  contDiff_arc j := contDiff_imageArc F _
  deriv_ne_zero j t ht h := by
    have h' := hF.slicePoint_deriv_imageArc (slot k l j) ht
    rw [h, map_zero] at h'
    have h0 := injective_fderiv_move F _ (h'.symm.trans (map_zero _).symm)
    obtain ⟨-, -, hT, hν⟩ := hF.track (slot k l j) ht
    rw [h0, map_zero, neg_zero] at hν
    have hder := hasDerivAt_sourceArc (slot k l j) t
    rw [h0] at hder
    revert hder
    generalize slot k l j = i
    intro hder
    fin_cases i
    all_goals
      have hz := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hder)
      have hx := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hder)
      simp [sourceArc, Function.comp_def] at hz hx
      first
        | (have := hz.unique ((hasDerivAt_id' t).const_sub 4); norm_num at this)
        | (have := hz.unique ((hasDerivAt_id' t).const_sub 2); norm_num at this)
        | (have := hx.unique ((hasDerivAt_id' t).const_add (-4)); norm_num at this)
        | (have := hx.unique ((hasDerivAt_id' t).const_add 3); norm_num at this)
        | (have := hx.unique ((hasDerivAt_id' t).const_mul (2 : ℝ)); norm_num at this)
  injOn_arc := by
    rintro ⟨a, s⟩ hs ⟨c, t⟩ ht e
    change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    have e' : F (sourceArc (slot k l a) s) = F (sourceArc (slot k l c) t) := by
      rw [← hF.slicePoint_imageArc _ hs, ← hF.slicePoint_imageArc _ ht]
      exact congrArg slicePoint e
    have := injOn_sourceArc (x₁ := (slot k l a, s)) hs (x₂ := (slot k l c, t)) ht (F.injective e')
    simp only [Prod.mk.injEq] at this
    exact Prod.ext ((Canon.RoundPants.nodup_slots k l).injective_get this.1) this.2
  arc_mem j t ht := hF.imageArc_mem k l _ ht
  free_end j b hb := by
    obtain ⟨h1, a, ha, h2⟩ := hF.free_end (offset k l) (slot k l j) b hb
    obtain ⟨a₂, ha₂, h3⟩ := Canon.RoundPants.exists_radial_speed (offset k l) (slot k l j) b hb
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have hpos : 0 < (imageArc F (slot k l j) (b : ℕ)).im := by
      have := (hF.track (slot k l j) hbI).2.1
      simpa [imageArc] using this
    refine ⟨hpos, ?_, ?_, a * a₂, mul_ne_zero ha.ne' ha₂,
      by rw [h2, h3, h1, smul_smul]⟩
    · rw [hF.slicePoint_imageArc _ hbI]
      refine hF.image_region.subset ⟨_, ?_, rfl⟩
      revert hb
      generalize slot k l j = i
      intro hb
      fin_cases i <;> fin_cases b <;> simp [slotPort] at hb <;>
        simp [sourceArc, Canon.RoundPants.region, Canon.RoundPants.leftCentre,
          Canon.RoundPants.rightCentre, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three,
          Real.sqrt_le_iff] <;>
        (try rw [smoothStep_of_le (by norm_num) (by norm_num)]) <;> norm_num
    · intro hm
      obtain ⟨-, h4, h5, h6⟩ := Canon.RoundPants.mem_slice.1 hm
      rw [h1] at h4 h5 h6
      revert hb h4 h5 h6
      generalize slot k l j = i
      intro hb h4 h5 h6
      rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply] at h4
      rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at h5 h6
      fin_cases i <;> fin_cases b <;> simp [slotPort] at hb <;>
        simp [Canon.RoundPants.core, coreX, Canon.RoundPants.coreZ, Canon.RoundPants.bend,
          Canon.RoundPants.squareHalf] at h4 h5 h6 <;>
        (ring_nf at h4 h5 h6) <;> 
        first | (norm_num at h4; done) | (norm_num at h5; done) | norm_num at h6
  port_end j b hb := hF.port_end k l _ (Canon.RoundPants.slot_mem k l j) b hb

end CGP.PantsMoves

end
