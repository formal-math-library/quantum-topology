/-
The frame in which the rays from the poles are upright.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.FanPath
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PathFamily

/-!
# The ray frame

The tilt of the fan coordinate grows with the height over the line of the slots, so the straight
lines through a pole are not quite upright in it.  With a tilt that is constant high over and
deep under that line they are upright there, and the strands of the row keep their order.  A path
of the plane over the upright copy of the page goes through the fan coordinate to this frame.

## Main definitions

* `FieldTheoryResults.Orbifold.fanSide`: the tilt, constant outside a band.
* `FieldTheoryResults.Orbifold.fanRay`: the coordinate.

## Main results

* `FieldTheoryResults.Orbifold.fanRay_of_high`: outside the band it depends only on the line through the pole.
* `FieldTheoryResults.Orbifold.fanRay_restPath_lt`: the order of the strands.
* `FieldTheoryResults.Orbifold.exists_rayPath`: the path.
-/

open Set Filter Real RibbonGraphB
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath number isUpperIndex)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- **The tilt that is constant outside a band** about the line of the slots. -/
def fanSide (n : ℕ) (v : ℝ) : ℝ :=
  (2 * smoothTransition ((v / (300 * ((n : ℝ) + 1)) + 1) / 2) - 1) / 210

/-- **The coordinate in which the rays from the poles are upright.** -/
def fanRay (n : ℕ) (z : ℂ) : ℝ :=
  fanPoint n z + fanSide n z.im * sweepWeight n (fanPoint n z)

/-- The tilt is smooth. -/
theorem contDiff_fanSide (n : ℕ) : ContDiff ℝ ∞ (fanSide n) :=
  ((contDiff_const.mul (smoothTransition.contDiff.comp
    (((contDiff_id.div_const _).add contDiff_const).div_const _))).sub contDiff_const).div_const _

/-- The tilt is small. -/
theorem abs_fanSide_le (n : ℕ) (v : ℝ) : |fanSide n v| ≤ 1 / 210 := by
  have h₀ := smoothTransition.nonneg ((v / (300 * ((n : ℝ) + 1)) + 1) / 2)
  have h₁ := smoothTransition.le_one ((v / (300 * ((n : ℝ) + 1)) + 1) / 2)
  rw [fanSide, abs_le]
  constructor <;> linarith

/-- High over and deep under the line of the slots the tilt is constant. -/
theorem fanSide_of_high {v : ℝ} (b : Bool) (h : 300 * ((n : ℝ) + 1) ≤ outward b * v) :
    fanSide n v = outward b / 210 := by
  have hn : (0 : ℝ) < 300 * ((n : ℝ) + 1) := by positivity
  cases b <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h ⊢
  · rw [fanSide, smoothTransition.zero_of_nonpos]
    · ring
    · linarith [(div_le_iff₀ hn).2 (show v ≤ -1 * (300 * ((n : ℝ) + 1)) by linarith)]
  · rw [fanSide, smoothTransition.one_of_one_le]
    · ring
    · linarith [(le_div_iff₀ hn).2 (show 1 * (300 * ((n : ℝ) + 1)) ≤ v by linarith)]

/-- **Outside the band only the line through the pole counts.** -/
theorem fanRay_of_high {z : ℂ} (b : Bool) (h : 300 * ((n : ℝ) + 1) ≤ outward b * z.im) :
    fanRay n z = (fun u => u + outward b / 210 * sweepWeight n u)
      (mid n + (z.re - mid n) / (1 - |z.im| / peak n)) := by
  have hn : (300 : ℝ) ≤ 300 * ((n : ℝ) + 1) := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h1 : 1 ≤ |100 * z.im| := by
    have : outward b * z.im ≤ |z.im| := by
      cases b <;> simp [outward, le_abs_self, neg_le_abs]
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 100 by norm_num)]
    linarith
  have hst : smoothTransition (2 * (100 * z.im) ^ 2 - 1) = 1 := by
    refine smoothTransition.one_of_one_le ?_
    have := pow_le_pow_left₀ zero_le_one h1 2
    rw [sq_abs] at this
    linarith
  rw [fanRay, fanPoint, hst, mul_one, fanSide_of_high b h]

/-- A small tilt keeps the order. -/
theorem strictMono_tilted {c : ℝ} (hc : |c| ≤ 1 / 70) :
    StrictMono fun u => u + c * sweepWeight n u := fun u v h => by
  have hl := abs_sweepWeight_sub_le n v u
  rw [abs_of_pos (sub_pos.2 h)] at hl
  have := (le_abs_self _).trans ((abs_mul c (sweepWeight n u - sweepWeight n v)).le.trans
    (mul_le_mul hc ((abs_sub_comm _ _).le.trans hl) (abs_nonneg _) (by norm_num)))
  rw [mul_sub] at this
  simp only
  linarith

/-- **The strands of the row in this frame.** -/
theorem abs_fanRay_restPath_le (x : PageStrand n) :
    |fanRay n (restPath n x) - segPlace n x| ≤ 41 / 20000 := by
  have h := abs_fanAcross_restPath_le x
  suffices hd : |fanRay n (restPath n x) - fanAcross n (restPath n x)| ≤ 1 / 20000 by
    have := abs_sub_le (fanRay n (restPath n x)) (fanAcross n (restPath n x)) (segPlace n x)
    linarith
  rcases x with i | k
  swap
  · have e : (restPath n (.inr k : PageStrand n)).im = 0 := by
      simp [restPath, DefectTQFT.SurgeryHQFT.OpenBook.Stages.slots]
    have h0 : fanSide n 0 = 0 := by
      have h2 : smoothTransition (1 / 2) = 1 / 2 := by
        have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        field_simp
        ring
      rw [fanSide, zero_div, zero_add, h2]
      norm_num
    simp [fanRay, fanAcross, e, h0]
  obtain ⟨y, rfl⟩ := (number n).surjective i
  obtain ⟨-, him⟩ := restPath_triangle y
  obtain ⟨b, hb⟩ : ∃ b, isUpperIndex y = b := ⟨_, rfl⟩
  rw [hb] at him
  obtain ⟨i₁, i₂⟩ := abs_le.1 him
  set z := restPath n (.inl (number n y))
  have hp : 1000 * ((n : ℝ) + 1) = peak n := rfl
  have hn := (n.cast_nonneg : (0 : ℝ) ≤ n)
  have hhigh : 300 * ((n : ℝ) + 1) ≤ outward b * z.im := by
    cases b <;> simp [outward] at i₁ i₂ ⊢ <;> linarith
  have htilt : |fanSide n z.im - z.im / (70 * peak n)| ≤ 1 / 100000 := by
    have hpk : 0 < 210 * peak n := by linarith
    rw [fanSide_of_high b hhigh, show outward b / 210 - z.im / (70 * peak n) =
      (outward b * peak n - 3 * z.im) / (210 * peak n) by
        have : peak n ≠ 0 := by linarith
        field_simp
        ring, abs_div,
      abs_of_pos hpk, div_le_iff₀ hpk]
    refine le_trans ?_ (show (2 : ℝ) ≤ 1 / 100000 * (210 * peak n) by linarith)
    rw [abs_le]
    cases b <;> simp [outward] at i₁ i₂ ⊢ <;> constructor <;> linarith
  rw [fanRay, fanAcross, add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
  exact (mul_le_mul htilt (abs_sweepWeight_le n _) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

/-- **The order of the strands in this frame** is that of their places. -/
theorem fanRay_restPath_lt {x x' : PageStrand n} (h : segPlace n x < segPlace n x') :
    fanRay n (restPath n x) < fanRay n (restPath n x') := by
  have := segPlace_apart (n := n) (fun e : x = x' => h.ne (by rw [e]))
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)] at this
  obtain ⟨a₁, a₂⟩ := abs_le.1 (abs_fanRay_restPath_le x)
  obtain ⟨b₁, b₂⟩ := abs_le.1 (abs_fanRay_restPath_le x')
  linarith

/-- **The path to the ray frame**: through the fan coordinate, keeping the depth. -/
theorem exists_rayPath (n : ℕ) :
    ∃ R, IsPlanePath fanDomain R ∧ R (1 / 2) = fanMove n 1 ∧
      (∀ t, ∀ q ∈ fanDomain, (R t q).1 = q.1) ∧
      ∀ z ∈ openHexagon n, R 1 (pagePlace n z) = ((pagePlace n z).1, fanHeight n (fanRay n z)) := by
  have hs := straightScale_pos n
  have hp : 1000 * ((n : ℝ) + 1) = peak n := rfl
  have hn := (n.cast_nonneg : (0 : ℝ) ≤ n)
  have hp0 : 0 < peak n := by linarith
  have hps : straightScale n * peak n = 1 / 8 := by rw [straightScale]; field_simp
  have hs8 : straightScale n ≤ 1 / 8000 := by
    rw [straightScale, div_le_iff₀ (by linarith)]
    linarith
  have hδ : 0 < straightScale n / 100 := div_pos hs (by norm_num)
  set a : ℝ × ℝ → ℝ := fun q => 1 - fanCut (straightScale n / 100) q.1 with ha
  set u : ℝ × ℝ → ℝ := fun q => mid n + 3 / 4 * (q.2 - 1 / 2) / a q / straightScale n with hu
  set c : ℝ → ℝ × ℝ → ℝ := fun s q => (1 - s) * ((1 / 2 - q.1) / straightScale n / (70 * peak n)) +
    s * fanSide n ((1 / 2 - q.1) / straightScale n) with hc
  set F : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q =>
    (q.1, fanHeight n (u q + c s q * sweepWeight n (u q))) with hF
  have hF0 : F 0 = fanMove n 1 := funext fun q => Prod.ext rfl (by
    simp only [F, c, u, a, fanMove, fanHeight, fanTilt]
    field_simp
    ring)
  have hapos : ∀ q ∈ fanDomain, 0 < a q := fun q hq => fanFactor_pos hq _
  have hcI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ fanDomain, |c s q| ≤ 1 / 70 := fun s hs' q hq => by
    have h₁ : |(1 / 2 - q.1) / straightScale n / (70 * peak n)| ≤ 1 / 70 := by
      rw [div_div, abs_div, abs_sub_comm, abs_of_pos (show 0 < straightScale n * (70 * peak n) by
        positivity), div_le_iff₀ (by positivity), show 1 / 70 * (straightScale n * (70 * peak n)) =
          straightScale n * peak n by ring, hps]
      exact hq.1.le
    obtain ⟨h₂, h₂'⟩ := abs_le.1 ((abs_fanSide_le n ((1 / 2 - q.1) / straightScale n)).trans
      (by norm_num : (1 : ℝ) / 210 ≤ 1 / 70))
    obtain ⟨h₁, h₁'⟩ := abs_le.1 h₁
    rw [abs_le]
    constructor <;> simp only [c] <;> nlinarith [hs'.1, hs'.2]
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (univ ×ˢ fanDomain) := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have ha' : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => a z.2) z :=
      (contDiff_const.sub ((contDiff_fanCut hδ).comp contDiff_snd.fst)).contDiffAt
    have hu' : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => u z.2) z :=
      contDiffAt_const.add (((contDiffAt_const.mul (contDiffAt_snd.snd.sub contDiffAt_const)).div
        ha' (hapos _ hz.2).ne').div_const _)
    have hc' : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => c z.1 z.2) :=
      ((contDiff_const.sub contDiff_fst).mul
        (((contDiff_const.sub contDiff_snd.fst).div_const _).div_const _)).add
        (contDiff_fst.mul ((contDiff_fanSide n).comp
          ((contDiff_const.sub contDiff_snd.fst).div_const _)))
    have hw := (contDiff_sweepWeight n).contDiffAt.comp z hu'
    exact contDiffAt_snd.fst.prodMk ((contDiffAt_const.mul (contDiffAt_const.mul
      ((hu'.add (hc'.contDiffAt.mul hw)).sub contDiffAt_const))).add contDiffAt_const)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (F s) fanDomain openSquare := fun s hs' q hq => by
    have hq' := hq
    obtain ⟨hx, hy⟩ := hq'
    have hap := hapos q hq
    have h1 : |(q.2 - 1 / 2) / a q| ≤ 1 / 20 := by
      rw [abs_div, abs_of_pos hap, div_le_iff₀ hap]
      have := (fanCut_le (δ := straightScale n / 100) q).1
      simp only [a]
      linarith
    have h2 : |4 / 3 * straightScale n * (c s q * sweepWeight n (u q))| ≤ 1 / 1000 := by
      rw [abs_mul, abs_mul (c s q), abs_of_pos (show 0 < 4 / 3 * straightScale n by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hs8 (by norm_num))
        (mul_le_mul (hcI s hs' q hq) (abs_sweepWeight_le n _) (abs_nonneg _) (by norm_num))
        (by positivity) (by norm_num)).trans (by norm_num)
    have e : (F s q).2 = (q.2 - 1 / 2) / a q + 1 / 2 +
        4 / 3 * straightScale n * (c s q * sweepWeight n (u q)) := by
      simp only [F, u, fanHeight]
      field_simp
      ring
    obtain ⟨b₁, b₂⟩ := abs_le.1 h1
    obtain ⟨d₁, d₂⟩ := abs_le.1 h2
    obtain ⟨x₁, x₂⟩ := abs_lt.1 hx
    exact ⟨⟨by simp only [F]; linarith, by simp only [F]; linarith⟩,
      ⟨by rw [e]; linarith, by rw [e]; linarith⟩⟩
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (F s) fanDomain := fun s hs' q hq q' hq' e => by
    simp only [F, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    have ea : a q' = a q := by simp only [a, e₁]
    have ec : c s q' = c s q := by simp only [c, e₁]
    rw [ec] at e₂
    have eu := (strictMono_tilted (hcI s hs' q hq)).injective (strictMono_fanHeight.injective e₂)
    simp only [u, ea] at eu
    refine Prod.ext e₁ ?_
    have := (hapos q hq).ne'
    field_simp at eu
    linarith
  have hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ fanDomain, 0 < (fderiv ℝ (F s) q).det :=
    fun s hs' q hq => by
    have hap := hapos q hq
    have hdiff : DifferentiableAt ℝ (fun r : ℝ × ℝ => (F s r).2) q :=
      (((hsm.contDiffAt ((isOpen_univ.prod isOpen_fanDomain).mem_nhds ⟨mem_univ s, hq⟩)).comp q
        (contDiff_const.prodMk contDiff_id).contDiffAt).snd).differentiableAt (by simp)
    set w' := deriv (sweepWeight n) (u q)
    have hw := (((contDiff_sweepWeight n).differentiable (by simp)) (u q)).hasDerivAt
    have hu' : HasDerivAt (fun y => u (q.1, y)) (3 / 4 / a q / straightScale n) q.2 := by
      have := ((((hasDerivAt_id q.2).sub_const (1 / 2)).const_mul (3 / 4)).div_const
        (a q)).div_const (straightScale n)
      simpa [u, a] using this.const_add (mid n)
    have hd : HasDerivAt (fun y => (F s (q.1, y)).2) (4 / 3 * (straightScale n *
        (3 / 4 / a q / straightScale n + c s q * (w' * (3 / 4 / a q / straightScale n))))) q.2 :=
      ((((hu'.add ((hw.comp_of_eq q.2 hu' rfl).const_mul (c s q))).sub_const (mid n)).const_mul
        (straightScale n)).const_mul (4 / 3)).add_const (1 / 2)
    rw [show F s = fun r => (r.1, (F s r).2) from rfl, det_fderiv_keep_fst hdiff hd]
    have hlip : LipschitzWith 15 (sweepWeight n) := LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq] using abs_sweepWeight_sub_le n x y
    have hw' : |w'| ≤ 15 := by
      simpa using norm_deriv_le_of_lipschitz (x₀ := u q) hlip
    have hcw : |c s q * w'| ≤ 15 / 70 := by
      rw [abs_mul]
      exact (mul_le_mul (hcI s hs' q hq) hw' (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [show 4 / 3 * (straightScale n * (3 / 4 / a q / straightScale n +
      c s q * (w' * (3 / 4 / a q / straightScale n)))) = (1 + c s q * w') / a q by field_simp]
    exact div_pos (by linarith [(abs_le.1 hcw).1]) hap
  obtain ⟨Q, hQ, hQF⟩ := exists_pathOfFamily isOpen_fanDomain hsm hmem hinj hdet
  rw [hF0] at hQ hQF
  have hm : MapsTo (fanMove n 1) fanDomain (fanMove n 1 '' fanDomain) := mapsTo_image _ _
  refine ⟨_, (isPlanePath_fanMove n).then hQ hm,
    by rw [thenPath_of_le le_rfl, smoothTransition.one_of_one_le (by norm_num)],
    fun t q hq => ?_, fun z hz => ?_⟩
  · rcases (isPlanePath_fanMove n).then_cases hQ hm t hq with ⟨s, -, e, -⟩ | ⟨s, -, e, -⟩
    · rw [e]; rfl
    · rw [e, (hQF s q hq).1]
  · have hq := pagePlace_mem_fanDomain hz
    rw [thenPath_one, Function.comp_apply, (hQF 1 _ hq).1]
    refine Prod.ext rfl ?_
    have hcut : fanCut (straightScale n / 100) (pagePlace n z).1 =
        |z.im| / peak n * smoothTransition (2 * (100 * z.im) ^ 2 - 1) := by
      have h8 : 8 * straightScale n = 1 / peak n := by rw [straightScale]; field_simp
      simp only [fanCut, pagePlace]
      rw [show 1 / 2 - straightScale n * z.im - 1 / 2 = -(straightScale n * z.im) by ring,
        abs_neg, abs_mul, abs_of_pos hs, ← mul_assoc, h8,
        show -(straightScale n * z.im) / (straightScale n / 100) = -(100 * z.im) by field_simp,
        neg_sq]
      ring
    have hu0 : u (pagePlace n z) = fanPoint n z := by
      simp only [u, a, hcut, fanPoint]
      simp only [pagePlace]
      field_simp
      ring
    have hv : (1 / 2 - (pagePlace n z).1) / straightScale n = z.im := by
      simp only [pagePlace]
      field_simp
      ring
    simp only [F, c, hu0, hv, fanRay]
    ring_nf

end FieldTheoryResults.Orbifold

end
