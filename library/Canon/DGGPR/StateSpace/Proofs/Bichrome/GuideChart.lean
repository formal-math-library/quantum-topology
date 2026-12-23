import Canon.DGGPR.StateSpace.Proofs.Bichrome.LinkedWord
import Canon.DGGPR.StateSpace.Proofs.Bichrome.GuideArch

/-!
# The arch of a site in the cube of a word

Two strands on the right of a word go down to the marks of a site.  There the cube of the word is
the collar over the plane of the site.

## Main definitions

* `FieldTheoryResults.DGGPR.guidePlace`: the right half of the place of a word.
* `FieldTheoryResults.DGGPR.guideHeight`: the heights of the collar in the cube of a word.

## Main results

* `FieldTheoryResults.DGGPR.eventually_cofillingChart_guideWindow`: near the arch the window in the cube of a
  word is the collar over the plane of the site.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory RibbonGraphB Set Filter Function Manifold
open DGGPR DGGPR.Finger
open CGP (tubeWidth)
open DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (cubePlace closeMap closeMap_cubePlace half_lt_cubePlace)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable (g : ℕ) (b : Bool) (δ ε : ℝ)

/-- The right half of the place of a word. -/
def guidePlace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  wordPlace g δ (p.1, 1 / 2 + p.2.1 / 2, p.2.2)

/-- The height in the cube of a word of a height of the window, when the collar is cut down to
the height `ε`. -/
def guideHeight (u : ℝ) : ℝ :=
  32 * cofillingTime g (SmoothReparam.shrink ε (1 - u)) - 18

theorem contDiff_guideHeight : ContDiff ℝ ∞ (guideHeight g ε) :=
  (contDiff_const.mul (contDiff_const.mul (((contDiff_collarHeightAt g).comp
    ((SmoothReparam.contDiff_shrink ε).comp (contDiff_const.sub contDiff_id)).neg).sub
      contDiff_const))).sub contDiff_const

variable {ε}

theorem deriv_guideHeight_neg (hε : 0 < ε) (u : ℝ) : deriv (guideHeight g ε) u < 0 := by
  have h1 : HasDerivAt (fun u => -SmoothReparam.shrink ε (1 - u))
      (-(deriv (SmoothReparam.shrink ε) (1 - u) * -1)) u :=
    (((SmoothReparam.contDiff_shrink ε).differentiable (by simp) _).hasDerivAt.comp u
      ((hasDerivAt_id u).const_sub 1)).neg
  have h : HasDerivAt (guideHeight g ε) (32 * (5 / 2 * (deriv (collarHeightAt g)
      (-SmoothReparam.shrink ε (1 - u)) * -(deriv (SmoothReparam.shrink ε) (1 - u) * -1)))) u :=
    (((((((contDiff_collarHeightAt g).differentiable (by simp) _).hasDerivAt.comp u h1).sub_const
      _).const_mul (5 / 2)).const_mul 32).sub_const 18)
  rw [h.deriv]
  have := SmoothReparam.deriv_shrink_pos hε (1 - u)
  have := mul_neg_of_neg_of_pos
    (deriv_collarHeightAt_neg g (-SmoothReparam.shrink ε (1 - u))) this
  linarith

theorem guideHeight_one (hε : 0 < ε) : guideHeight g ε 1 = -18 := by
  simp [guideHeight, cofillingTime, SmoothReparam.shrink_zero hε]

variable {δ}

/-- **Near the arch the window in the cube of a word is the collar over the plane of the site.** -/
theorem eventually_cofillingChart_guideWindow (hδ : 0 < δ) (hε : 0 < ε)
    (hε' : cofillingTime g ε ≤ 1 / 8) {t : ℝ} (ht : t ^ 2 < 1 / 2) :
    ∀ᶠ p in 𝓝 (arch t), guidePlace g δ (guideWindow g b δ (guideHeight g ε) p) ∈
        cofillingNhd g (Shrink.half b) ∧
      cofillingChart g (Shrink.half b) (guidePlace g δ (guideWindow g b δ (guideHeight g ε) p)) =
        shrunkCollar (Complement.bordism g).inCollar ε
          (halfLineMk (1 - p 2), (siteDisc g 1 b).map g (squash (tubeWidth 1) (planePart p))) := by
  set P : E3 → ℝ × ℝ := fun p => (siteDisc g 1 b).place (squash (tubeWidth 1) (planePart p))
    with hP
  have hPc : Continuous P := ((siteDisc g 1 b).contDiff_place.comp
    ((contDiff_squash (tubeWidth 1)).comp planePart.contDiff)).continuous
  have hPa : P (arch t) = (9 / 25 * halfSign b + legOffset (arch t 1), 27 / 10) := by
    rw [hP]
    simp only
    rw [place_siteDisc_axis g 1 b (w := planePart (arch t)) (by simp), planePart_apply_one]
  have hR := rowScale_pos g
  have hf := abs_lt.1 (abs_legOffset_lt (arch t 1))
  have hcont : Continuous fun p => (1 / 2 + (27 / 10 - (P p).2) / rowScale g,
      5 / 3 * ((P p).1 - 9 / 25 * halfSign b)) := by fun_prop
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-(9 / 10) : ℝ) (9 / 10)) := isOpen_Ioo.prod isOpen_Ioo
  have harch : (1 / 2 + (27 / 10 - (P (arch t)).2) / rowScale g,
      5 / 3 * ((P (arch t)).1 - 9 / 25 * halfSign b)) ∈
        Ioo (0 : ℝ) 1 ×ˢ Ioo (-(9 / 10) : ℝ) (9 / 10) := by
    rw [hPa]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> simp <;> linarith
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds harch),
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt
      (Iio_mem_nhds ((arch_height_lt_one_iff t).2 ht))] with p hp hu
  obtain ⟨hx, hy⟩ := hp
  simp only at hx hy
  have hu' : p 2 < 1 := hu
  set q : ℝ × ℝ := (1 / 2 + (27 / 10 - (P p).2) / rowScale g,
    cubePlace g (5 / 3 * ((P p).1 - 9 / 25 * halfSign b))) with hq
  have hg := g.cast_nonneg (α := ℝ)
  have hfoot : cofillingFoot g (Shrink.half b) q = P p := by
    refine Prod.ext ?_ ?_
    · show (Shrink.half b).extend (closeMap g (q.1, q.2, 0)).1 = _
      rw [hq, closeMap_cubePlace, (Shrink.half b).extend_of_abs_le (abs_le.2 ⟨hy.1.le, hy.2.le⟩)]
      simp
      ring
    · show 27 / 10 - rowScale g * (q.1 - 1 / 2) = _
      simp only [hq]
      field_simp
      ring
  have hmem : q ∈ cofillingBottomFace g (Shrink.half b) := by
    obtain ⟨c1, c2⟩ := half_lt_cubePlace g (q := 5 / 3 * ((P p).1 - 9 / 25 * halfSign b))
      (by linarith [hy.1]) (by linarith [hy.2])
    refine ⟨⟨⟨hx, by linarith, c2⟩, ?_⟩, ?_⟩
    · show (closeMap g (q.1, q.2, 0)).1 < 1
      rw [hq, closeMap_cubePlace]
      linarith [hy.2]
    · show cofillingFoot g (Shrink.half b) q ∈ topRegion
      rw [hfoot]
      exact (siteDisc g 1 b).place_mem _
  have hv : 0 < SmoothReparam.shrink ε (1 - p 2) := by
    rw [← SmoothReparam.shrink_zero hε]
    exact SmoothReparam.strictMono_shrink hε (by linarith)
  have hk : cofillingTime g (SmoothReparam.shrink ε (1 - p 2)) ≤ 1 / 8 := by
    refine le_trans ?_ hε'
    unfold cofillingTime
    have := (strictAnti_collarHeightAt g).antitone
      (neg_le_neg (SmoothReparam.shrink_lt hε (1 - p 2)).le)
    linarith
  have e : guidePlace g δ (guideWindow g b δ (guideHeight g ε) p) =
      (q.1, q.2, cofillingTime g (SmoothReparam.shrink ε (1 - p 2))) := by
    simp only [guidePlace, wordPlace, guideWindow, guideHeight, hq, hP]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      field_simp
      ring
    · simp only
      congr 1
      ring
    · simp only
      ring
  obtain ⟨h1, h2⟩ := cofillingChart_cofillingTime g (Shrink.half b) hmem hv hk
  rw [e]
  refine ⟨h1, h2.trans ?_⟩
  rw [hfoot]
  refine congrArg (fun r => (Complement.bordism g).inCollar (r, _)) ?_
  show _ = halfLineMk (SmoothReparam.shrink ε (halfLineCoord (halfLineMk (1 - p 2))))
  rw [halfLineCoord_mk_of_nonneg (by linarith)]

end FieldTheoryResults.DGGPR

end
