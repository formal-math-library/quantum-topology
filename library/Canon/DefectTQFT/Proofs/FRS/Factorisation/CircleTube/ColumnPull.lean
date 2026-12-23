/-
The column chart in the new tube and the map which pulls the figures to their drawing.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.BentArc
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RisingShear

/-!
# The column in the new tube and the pull to the drawing

The chart `Horseshoe.loopChart ε` read in the coordinates of the new tube is a positive chart of
the slab, so also of the column.  The drawing of a figure is made by a diffeomorphism of the slab
which is the bend, the middle turn undone, the shear and the bend undone.  It has compact support
inside the column, so it extends to an equivalence of the new bordism.

## Main definitions

* `DefectTQFT.FRS.slabPlace Sg ε`: the chart of the slab.
* `DefectTQFT.FRS.tubeColumn Sg ε`: the column of the chart about the upper arc of the new core.

## Main results

* `DefectTQFT.FRS.isChart_tubeColumn`: it is a positive chart of the column.
* `DefectTQFT.FRS.exists_tubePull`: an equivalence for every pull in the slab.
* `DefectTQFT.FRS.exists_columnPull`: the equivalence which takes the tube to the drawing.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Real
open DGGPR.Spanning (column columnSlab)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

namespace Horseshoe

variable {ε R : ℝ}

/-- The weight of the middle turn in the height: `1` up to `4 / 5`, `0` from `9 / 10` on. -/
def middleFade (η : ℝ) : ℝ :=
  π / 2 * smoothTransition ((81 / 100 - η ^ 2) * (100 / 17))

theorem contDiff_middleFade : ContDiff ℝ ∞ middleFade :=
  contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))

theorem middleFade_of_le {η : ℝ} (h : |η| ≤ 4 / 5) : middleFade η = π / 2 := by
  rw [middleFade, smoothTransition.one_of_one_le (by nlinarith [sq_abs η, abs_nonneg η]), mul_one]

theorem middleFade_of_ge {η : ℝ} (h : 9 / 10 ≤ |η|) : middleFade η = 0 := by
  rw [middleFade, smoothTransition.zero_of_nonpos (by nlinarith [sq_abs η, abs_nonneg η]),
    mul_zero]

theorem isOpen_loopDomain : IsOpen (loopDomain ε) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const))

theorem columnCoord_columnUndo (hε : 0 < ε) {p : ℝ × ℝ × ℝ}
    (hp : p.2.1 ∈ Ioo (-(1 / 8)) (π + 1 / 8)) : columnCoord ε (columnUndo ε p) = p := by
  have hπ := pi_pos
  have h0 : 0 < artanh (π / 2 / (π / 2 + 1 / 8)) := artanh_pos columnRatio_mem
  set r := (p.2.1 - π / 2) / (π / 2 + 1 / 8) with hr
  have hr1 : r ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(lt_div_iff₀ (by positivity)).2 (by linarith [hp.1]),
      (div_lt_one (by positivity)).2 (by linarith [hp.2])⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [columnUndo, columnCoord]
    ring
  · simp only [columnUndo, columnCoord, columnPlace, ← hr, add_sub_cancel_left]
    rw [mul_div_cancel₀ _ (by positivity), tanh_artanh hr1, hr,
      mul_div_cancel₀ _ (by positivity)]
    ring
  · simp only [columnUndo, columnCoord]
    field_simp
    ring

/-- The places over the support of the shear are inside the column. -/
theorem columnUndo_place_mem {p : ℝ × ℝ × ℝ}
    (hp : p.2.1 ∈ Icc (-(1 / 10)) (π + 1 / 10)) : (columnUndo ε p).2.1 ∈ Icc (0 : ℝ) 1 := by
  have hπ := pi_gt_three
  obtain ⟨ht0, ht1⟩ := columnRatio_mem
  set t := π / 2 / (π / 2 + 1 / 8) with ht
  set s := (π / 2 + 1 / 10) / (π / 2 + 1 / 8) with hs
  have hA : 0 < π / 2 + 1 / 8 := by positivity
  have hs1 : s < 1 := (div_lt_one hA).2 (by linarith)
  have hs0 : 0 ≤ s := by positivity
  have ha : artanh s ≤ 2 * artanh t := by
    rw [artanh_eq_half_log ⟨by linarith, hs1.le⟩, artanh_eq_half_log ⟨by linarith, ht1.le⟩]
    have e1 : (1 + s) / (1 - s) = 40 * π + 9 := by
      rw [hs]
      field_simp
      ring
    have e2 : (1 + t) / (1 - t) = 8 * π + 1 := by
      rw [ht]
      field_simp
      ring
    rw [e1, e2]
    have h := log_le_log (show 0 < 40 * π + 9 by positivity)
      (show 40 * π + 9 ≤ (8 * π + 1) ^ 2 by nlinarith)
    rw [log_pow] at h
    push_cast at h
    linarith
  set r := (p.2.1 - π / 2) / (π / 2 + 1 / 8) with hr
  have hr1 : r ≤ s := div_le_div_of_nonneg_right (by linarith [hp.2]) hA.le
  have hr0 : -s ≤ r := by
    rw [hs, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [hp.1]) hA.le
  have hneg : artanh (-s) = -artanh s := by
    rw [artanh_eq_half_log ⟨by linarith, by linarith⟩, artanh_eq_half_log ⟨by linarith, hs1.le⟩,
      ← mul_neg, ← log_inv, inv_div]
    ring_nf
  have h1 := artanh_le_artanh (show -1 < r by linarith) hs1 hr1
  have h2 := artanh_le_artanh (show -1 < -s by linarith) (show r < 1 by linarith) hr0
  have ht' : 0 < 4 * artanh t := mul_pos four_pos (artanh_pos ⟨ht0, ht1⟩)
  simp only [columnUndo, ← hr, ← ht]
  constructor
  · have : -(1 / 2 : ℝ) ≤ artanh r / (4 * artanh t) := (le_div_iff₀ ht').2 (by linarith)
    linarith
  · have : artanh r / (4 * artanh t) ≤ 1 / 2 := (div_le_iff₀ ht').2 (by linarith)
    linarith

/-- The derivative of the place along the column is positive. -/
theorem exists_hasDerivAt_columnPlace (Y : ℝ) : ∃ d > 0, HasDerivAt columnPlace d Y := by
  set k := 4 * artanh (π / 2 / (π / 2 + 1 / 8))
  have hk : 0 < k := mul_pos four_pos (artanh_pos columnRatio_mem)
  have hd : ∀ u, HasDerivAt tanh (1 / cosh u ^ 2) u := fun u => by
    rw [show tanh = fun t => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
    refine ((hasDerivAt_sinh u).div (hasDerivAt_cosh u) (cosh_pos u).ne').congr_deriv ?_
    rw [← cosh_sq_sub_sinh_sq u]
    ring
  refine ⟨(π / 2 + 1 / 8) * (1 / cosh (k * (Y - 1 / 2)) ^ 2 * k), ?_,
    (((hd _).comp Y (((hasDerivAt_id' Y).sub_const (1 / 2)).const_mul k)).congr_deriv
      (by ring)).const_mul _ |>.const_add (π / 2)⟩
  have := cosh_pos (k * (Y - 1 / 2))
  positivity

/-- The coordinates of the column keep the orientation. -/
theorem det3_columnCoord_pos (hε : 0 < ε) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (columnCoord ε) p (1, 0, 0)) (fderiv ℝ (columnCoord ε) p (0, 1, 0))
      (fderiv ℝ (columnCoord ε) p (0, 0, 1)) := by
  obtain ⟨d, hd, hY⟩ := exists_hasDerivAt_columnPlace p.2.1
  have h : HasFDerivAt (columnCoord ε)
      (((12 / 5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((d • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((50 * ε) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    ((hasFDerivAt_fst.sub_const _).const_mul _).prodMk
      ((hY.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.2.1) p
          (hasFDerivAt_fst.comp p hasFDerivAt_snd)).prodMk
        (((hasFDerivAt_snd.comp p hasFDerivAt_snd).sub_const _).const_mul _))
  rw [h.fderiv]
  simp [det3]
  positivity

/-- Where the stages of a pull between the bends may act: over the shear, down to `-ε / 8`, and
in a box about the middle. -/
def pullSupport (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (-(ε / 8)) 1 ×ˢ Icc (-(1 / 10) : ℝ) (π + 1 / 10) ×ˢ Icc (-(20 * ε)) (20 * ε) ∪
    Icc (-1 : ℝ) 1 ×ˢ Icc (π / 2 - 4 * ε) (π / 2 + 4 * ε) ×ˢ Icc (-(20 * ε)) (20 * ε)

/-- A turn about the middle with the fade in the height acts in the box about the middle only. -/
theorem discTurn_fade_of_notMem {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hrε : r ≤ ε)
    (hφ : ∀ η, 9 / 10 ≤ |η| → φ η = 0) {p : ℝ × ℝ × ℝ} (hp : p ∉ pullSupport ε) :
    discTurn (π / 2) φ (middleRadius r) p = p := by
  refine discTurn_of_zero ?_
  by_cases h1 : 9 / 10 ≤ |p.1|
  · rw [hφ _ h1, zero_mul]
  by_cases h2 : (4 * r) ^ 2 ≤ (p.2.1 - π / 2) ^ 2 + p.2.2 ^ 2
  · rw [middleRadius_of_ge hr h2, mul_zero]
  exfalso
  have h3 := abs_le.1 (abs_le_of_sq_le_sq (a := p.2.1 - π / 2) (b := 4 * r)
    (by nlinarith [sq_nonneg p.2.2]) (by positivity))
  have h4 := abs_le.1 (abs_le_of_sq_le_sq (a := p.2.2) (b := 4 * r)
    (by nlinarith [sq_nonneg (p.2.1 - π / 2)]) (by positivity))
  obtain ⟨h5, h6⟩ := abs_lt.1 (not_le.1 h1)
  exact hp (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩)

/-- The shears vanish off the support. -/
theorem apply_eq_self_of_notMem (hε : 0 < ε) {w : ℝ × ℝ × ℝ → ℝ}
    (hw : ∀ p, lowerWeight (p.1 / ε) = 1 → w p = 0)
    (hw' : ∀ p : ℝ × ℝ × ℝ, 1 ≤ |p.1| ∨ p.2.1 ∉ Ioo (-(1 / 10)) (π + 1 / 10) ∨
      20 * ε ≤ |p.2.2| → w p = 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∉ pullSupport ε) : w p = 0 := by
  by_cases h : 1 ≤ |p.1| ∨ p.2.1 ∉ Ioo (-(1 / 10)) (π + 1 / 10) ∨ 20 * ε ≤ |p.2.2|
  · exact hw' p h
  simp only [not_or, not_le, not_not] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hlow : p.1 < -(ε / 8) := by
    by_contra hn
    exact hp (Or.inl ⟨⟨not_lt.1 hn, (abs_lt.1 h1).2.le⟩, ⟨h2.1.le, h2.2.le⟩,
      (abs_lt.1 h3).1.le, (abs_lt.1 h3).2.le⟩)
  have hl : lowerWeight (p.1 / ε) = 1 :=
    (cubeWeights_of_low ((div_le_iff₀ hε).2 (by linarith))).2
  exact hw p hl

/-- **A pull in the slab.**  For a diffeomorphism `S` which acts inside `pullSupport ε`, one with
compact support in the column is the bend undone, `S`, the middle turn undone and the bend. -/
theorem exists_slabPull (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (S : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (hS : ∀ p ∉ pullSupport ε, S p = p) :
    ∃ (φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧ K ⊆ loopDomain ε ∧
      (∀ p ∈ K, columnUndo ε p ∈ columnSlab) ∧ (∀ p ∉ K, φ p = p) ∧
      (∀ x, 0 < det3 (fderiv ℝ φ x (1, 0, 0)) (fderiv ℝ φ x (0, 1, 0))
        (fderiv ℝ φ x (0, 0, 1))) ∧
      ∀ q : ℝ × ℝ × ℝ, |(spiralsUndo (tubeUndo q)).1| ≤ 4 / 5 →
        φ (loopUndo ε q) = bendUndo ε (S (polesUndo ε (spiralsUndo (tubeUndo q)))) := by
  let Bd : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := bendStep ε
      invFun := bendUndo ε
      left_inv := bendUndo_bendStep
      right_inv := bendStep_bendUndo
      contMDiff_toFun := contDiff_bendStep.contMDiff
      contMDiff_invFun := contDiff_bendUndo.contMDiff }
  let Mt : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := discTurn (π / 2) middleFade (middleRadius ε)
      invFun := discTurn (π / 2) (fun η => -middleFade η) (middleRadius ε)
      left_inv := discTurn_neg _ _ _
      right_inv := discTurn_neg' _ _ _
      contMDiff_toFun :=
        (contDiff_discTurn _ contDiff_middleFade (contDiff_middleRadius hε)).contMDiff
      contMDiff_invFun :=
        (contDiff_discTurn _ contDiff_middleFade.neg (contDiff_middleRadius hε)).contMDiff }
  let φ := ((Bd.trans Mt).trans S).trans Bd.symm
  have happ : ∀ p, φ p =
      bendUndo ε (S (discTurn (π / 2) middleFade (middleRadius ε) (bendStep ε p))) :=
    fun p => rfl
  -- the support after the bend
  set A := Icc (-(ε / 8)) 1 ×ˢ Icc (-(1 / 10) : ℝ) (π + 1 / 10) ×ˢ Icc (-(20 * ε)) (20 * ε)
  set B := Icc (-1 : ℝ) 1 ×ˢ Icc (π / 2 - 4 * ε) (π / 2 + 4 * ε) ×ˢ Icc (-(20 * ε)) (20 * ε)
  have hπ := pi_gt_three
  have hπ' := pi_lt_four
  have hAB : ∀ p ∉ A ∪ B, S (discTurn (π / 2) middleFade (middleRadius ε) p) = p := fun p hp => by
    rw [discTurn_fade_of_notMem hε le_rfl (fun η => middleFade_of_ge) hp, hS p hp]
  have hfix : ∀ p ∉ bendUndo ε '' (A ∪ B), φ p = p := fun p hp => by
    rw [happ, hAB _ fun h => hp ⟨_, h, bendUndo_bendStep p⟩, bendUndo_bendStep]
  have hbound : ∀ w ∈ A ∪ B, |w.1| ≤ 1 ∧ w.2.1 ∈ Icc (-(1 / 10)) (π + 1 / 10) ∧
      |w.2.2 + w.1 * lowerWeight (w.1 / ε) * bendCutoff w.2.1| ≤ 21 * ε := by
    rintro ⟨η, x, z⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> dsimp only at h1 h2 h3 ⊢
    · refine ⟨abs_le.2 ⟨by linarith [h1.1], h1.2⟩, h2, ?_⟩
      have hb := bendCutoff_mem x
      have hl0 : 0 ≤ lowerWeight (η / ε) := smoothTransition.nonneg _
      have hl1 : lowerWeight (η / ε) ≤ 1 := smoothTransition.le_one _
      have hw : |η * lowerWeight (η / ε) * bendCutoff x| ≤ ε := by
        rcases le_total 0 η with h | h
        · rw [lowerWeight_div_of_ge hε (by linarith), mul_zero, zero_mul, abs_zero]
          exact hε.le
        · rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hl0, mul_assoc]
          exact (mul_le_of_le_one_right (abs_nonneg η) (mul_le_one₀ hl1 hb.1 hb.2)).trans
            (abs_le.2 ⟨by linarith [h1.1], by linarith⟩)
      exact (abs_add_le _ _).trans (by linarith [abs_le.2 ⟨h3.1, h3.2⟩])
    · refine ⟨abs_le.2 h1, ⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_⟩
      rw [bendCutoff_of_mem ⟨by linarith [h2.1], by linarith [h2.2]⟩, mul_zero, add_zero]
      exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hK : ∀ p ∈ bendUndo ε '' (A ∪ B), |p.1| ≤ 1 + 21 * ε ∧
      p.2.1 ∈ Icc (-(1 / 10)) (π + 1 / 10) ∧ |p.2.2| ≤ 21 * ε := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hbound w hw
    refine ⟨(abs_add_le _ _).trans (add_le_add h1 ?_), h2, h3⟩
    set z := w.2.2 + w.1 * lowerWeight (w.1 / ε) * bendCutoff w.2.1
    obtain ⟨d0, d1⟩ := cubeDepth_mem (z / ε)
    rw [abs_mul, abs_of_pos hε, abs_of_nonneg d0, mul_comm 21]
    refine mul_le_mul_of_nonneg_left (d1.trans ?_) hε.le
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
    exact h3
  have hKc : IsCompact (bendUndo ε '' (A ∪ B)) :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).union
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).image
        contDiff_bendUndo.continuous
  refine ⟨φ, _, hKc, fun p hp => ?_, fun p hp => ?_, hfix, ?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hK p hp
    exact ⟨h1.trans_lt (by linarith), ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      h3.trans_lt (by linarith)⟩
  · obtain ⟨h1, h2, h3⟩ := hK p hp
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 h3
    obtain ⟨b1, b2⟩ := columnUndo_place_mem (ε := ε) h2
    refine ⟨⟨⟨?_, ?_⟩, b1, b2⟩, ?_, ?_⟩ <;> simp only [columnUndo]
    · linarith
    · linarith
    · have : -(3 / 2 : ℝ) < p.2.2 / (50 * ε) := (lt_div_iff₀ (by positivity)).2 (by linarith)
      linarith
    · have : p.2.2 / (50 * ε) < 3 / 2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
      linarith
  · refine Skein.det3_fderiv_pos_of_leftInverse (G := φ.symm) (φ.contDiff.of_le (by simp))
      (φ.symm.contDiff.differentiable (by simp)) φ.symm_apply_apply (p₀ := ((3 : ℝ), 0, 0)) ?_
    have hev : (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =ᶠ[𝓝 ((3 : ℝ), (0 : ℝ), (0 : ℝ))] id := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h =>
        absurd (hK _ h).1 (not_le.2 (show 1 + 21 * ε < |(3 : ℝ)| by norm_num; linarith))] with p hp
      exact hfix p hp
    rw [hev.fderiv_eq, fderiv_id]
    simp [GaussLinking.det3]
  · have hh : (bendStep ε (loopUndo ε q)).1 = (spiralsUndo (tubeUndo q)).1 := by
      simp only [loopUndo, Function.comp_apply, bendStep_bendUndo]
      rfl
    have e : discTurn (π / 2) middleFade (middleRadius ε) (bendStep ε (loopUndo ε q)) =
        discTurn (π / 2) (fun _ => π / 2) (middleRadius ε) (bendStep ε (loopUndo ε q)) := by
      simp only [discTurn, hh, middleFade_of_le hq]
    have e' : bendStep ε (loopUndo ε q) = discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius ε)
        (polesUndo ε (spiralsUndo (tubeUndo q))) := by
      simp only [loopUndo, Function.comp_apply, bendStep_bendUndo]
      rfl
    rw [happ, e, e', discTurn_neg' (π / 2) (fun _ => π / 2)]

end Horseshoe

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {P Q : DecoratedSurface C} {W : BordismB P.surface Q.surface} {τ : Circle × ℂ → W.carrier}

/-- The chart of the slab in the new tube. -/
def slabPlace (Sg : RT.TubeSurgery W τ) (ε : ℝ) : ℝ × ℝ × ℝ → Sg.manifold.carrier :=
  tubePlace Sg ∘ Horseshoe.loopChart ε

/-- The column of the chart about the upper arc of the new core. -/
def tubeColumn (Sg : RT.TubeSurgery W τ) (ε : ℝ) : ℝ × ℝ × ℝ → Sg.manifold.carrier :=
  tubePlace Sg ∘ Horseshoe.loopChart ε ∘ Horseshoe.columnCoord ε

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The slab is a positive chart. -/
theorem isChart_slabPlace (Sg : RT.TubeSurgery W τ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (slabPlace Sg ε) ∧
      InjOn (slabPlace Sg ε) (Horseshoe.loopDomain ε) ∧
      ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        Sg.manifold.orientation (slabPlace Sg ε) p := by
  have htube : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (tubePlace Sg) :=
    Sg.isLocalDiffeomorph_newTube.contMDiff.comp
      ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
        ((Complex.equivRealProdCLM.symm.contDiff).comp contDiff_snd).contMDiff)
  refine ⟨htube.comp (Horseshoe.contDiff_loopChart hε).contMDiff, fun p hp p' hp' h => ?_,
    fun p => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ Sg.isOpenEmbedding_newTube.injective h
    have hπ := pi_gt_three
    have e := Circle.exp_injOn_Icc (a := -(3 / 5)) (b := π + 3 / 5) (by linarith)
      (Horseshoe.loopChart_fst_mem hε hε1 ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩)
      (Horseshoe.loopChart_fst_mem hε hε1 ⟨by linarith [hp'.2.1.1], by linarith [hp'.2.1.2]⟩) h1
    rw [Complex.ext_iff] at h2
    exact Horseshoe.injective_loopChart (Prod.ext e (Prod.ext h2.1 h2.2))
  · let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => ((Horseshoe.loopChart ε q).1,
      (Horseshoe.loopChart ε q).2.1, -(Horseshoe.loopChart ε q).2.2)
    have hF : ContDiff ℝ ∞ F := (Horseshoe.contDiff_loopChart hε).fst.prodMk
      ((Horseshoe.contDiff_loopChart hε).snd.fst.prodMk
        (Horseshoe.contDiff_loopChart hε).snd.snd.neg)
    have e : slabPlace Sg ε =
        (fun p : ℝ × ℝ × ℝ => Sg.newTube (Circle.exp p.1, ⟨p.2.1, -p.2.2⟩)) ∘ F :=
      funext fun q => by simp [slabPlace, tubePlace, F]
    have hdet : 0 < det3 (fderiv ℝ F p (1, 0, 0)) (fderiv ℝ F p (0, 1, 0))
        (fderiv ℝ F p (0, 0, 1)) :=
      (Horseshoe.det_loopChart_pos hε hε1 p).trans_eq (det3_eq_det _).symm
    rw [e]
    refine (Sg.preservesAt_newTube (F p)).comp (preservesAt_space_of_det3_pos hdet) ?_
      (hF.differentiable (by simp) p).mdifferentiableAt
    have hneg : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, -q.2.2) := by fun_prop
    exact ((htube.comp hneg.contMDiff).mdifferentiableAt (by simp))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **It is a positive chart of the column.** -/
theorem isChart_tubeColumn (Sg : RT.TubeSurgery W τ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    let U := Horseshoe.columnCoord ε ⁻¹' Horseshoe.loopDomain ε
    IsOpen U ∧ column ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (tubeColumn Sg ε) U ∧
      InjOn (tubeColumn Sg ε) U ∧
      ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        Sg.manifold.orientation (tubeColumn Sg ε) p := by
  obtain ⟨hs, hinj, hpos⟩ := isChart_slabPlace Sg hε hε1
  have hc := (Horseshoe.contDiff_columnCoord (ε := ε)).contMDiff
  refine ⟨Horseshoe.isOpen_loopDomain.preimage Horseshoe.contDiff_columnCoord.continuous,
    fun p hp => Horseshoe.columnCoord_mem hε hp, (hs.comp hc).contMDiffOn,
    fun p hp p' hp' h => Horseshoe.injective_columnCoord hε (hinj hp hp' h), fun p _ => ?_⟩
  exact (hpos _).comp (preservesAt_space_of_det3_pos (Horseshoe.det3_columnCoord_pos hε p))
    (hs.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A pull in the slab gives an equivalence supported in the column which takes the tube to the
column by it. -/
theorem exists_tubePull (Sg : RT.TubeSurgery W τ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (S : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (hS : ∀ p ∉ Horseshoe.pullSupport ε, S p = p) :
    ∃ H : Sg.manifold.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Sg.manifold.carrier,
      CGP.IsBordismEquiv Sg.manifold Sg.manifold H ∧
      (∀ y ∉ tubeColumn Sg ε '' columnSlab, ∀ᶠ y' in 𝓝 y, H y' = y') ∧
      ∀ q : ℝ × ℝ × ℝ, Horseshoe.loopUndo ε q ∈ Horseshoe.loopDomain ε →
        |(Horseshoe.spiralsUndo (Horseshoe.tubeUndo q)).1| ≤ 4 / 5 →
          H (tubePlace Sg q) = tubeColumn Sg ε (Horseshoe.columnUndo ε (Horseshoe.bendUndo ε
            (S (Horseshoe.polesUndo ε (Horseshoe.spiralsUndo (Horseshoe.tubeUndo q)))))) := by
  obtain ⟨φ, K, hK, hKU, hKslab, hfix, hdet, hφ⟩ := Horseshoe.exists_slabPull hε hε1 S hS
  obtain ⟨hs, hinj, hpos⟩ := isChart_slabPlace Sg hε hε1
  obtain ⟨H, hH, happ, hmaps, hout⟩ := exists_chartDiffeo Horseshoe.isOpen_loopDomain
    hs.contMDiffOn hinj (fun p _ => hpos p) φ hdet hK hKU hfix
  have hcol : ∀ p : ℝ × ℝ × ℝ, p.2.1 ∈ Ioo (-(1 / 8)) (π + 1 / 8) →
      tubeColumn Sg ε (Horseshoe.columnUndo ε p) = slabPlace Sg ε p := fun p hp =>
    congrArg (slabPlace Sg ε) (Horseshoe.columnCoord_columnUndo hε hp)
  have hsub : ∀ y ∈ slabPlace Sg ε '' K, y ∈ tubeColumn Sg ε '' columnSlab := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hKslab p hp, hcol p (hKU hp).2.1⟩
  refine ⟨H, hH, fun y hy => ?_, fun q hq hh => ?_⟩
  · filter_upwards [((hK.image hs.continuous).isClosed.isOpen_compl.mem_nhds
      fun h => hy (hsub y h))] with y' hy' using hout y' hy'
  · have e : tubePlace Sg q = slabPlace Sg ε (Horseshoe.loopUndo ε q) :=
      congrArg (tubePlace Sg) (Horseshoe.loopChart_loopUndo q).symm
    rw [e, happ _ hq, ← hcol _ (hmaps _ hq).2.1, hφ q hh]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The member map.**  An equivalence supported in the column takes the tube to the drawing. -/
theorem exists_columnPull (Sg : RT.TubeSurgery W τ) {ε R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (hR : 0 < R) (hRε : R ≤ ε / 32) :
    ∃ H : Sg.manifold.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Sg.manifold.carrier,
      CGP.IsBordismEquiv Sg.manifold Sg.manifold H ∧
      (∀ y ∉ tubeColumn Sg ε '' columnSlab, ∀ᶠ y' in 𝓝 y, H y' = y') ∧
      ∀ q : ℝ × ℝ × ℝ, Horseshoe.loopUndo ε q ∈ Horseshoe.loopDomain ε →
        |(Horseshoe.spiralsUndo (Horseshoe.tubeUndo q)).1| ≤ 4 / 5 →
          H (tubePlace Sg q) = tubeColumn Sg ε (Horseshoe.risingPull ε R q) := by
  obtain ⟨S, hS, -, -⟩ := Horseshoe.exists_risingShear hε hR hRε
  obtain ⟨H, hH, hout, hval⟩ := exists_tubePull Sg hε hε1 S fun p hp => by
    rw [hS, Horseshoe.risingShear, Horseshoe.apply_eq_self_of_notMem hε
      (w := Horseshoe.shearWeight ε R) (fun q hq => by simp [Horseshoe.shearWeight, hq])
      (fun q => Horseshoe.shearWeight_eq_zero hε) hp, add_zero]
  refine ⟨H, hH, hout, fun q hq hh => ?_⟩
  rw [hval q hq hh, hS]
  rfl

end DefectTQFT.FRS

end
