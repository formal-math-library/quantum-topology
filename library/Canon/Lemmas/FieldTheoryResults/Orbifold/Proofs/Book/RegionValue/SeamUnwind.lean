/-
The screen at the seam unwound to the straight page, strand by strand.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.FanRow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PageBox
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PathFamily

/-!
# The seam unwound

The move across at the seam, the move in depth and the slant are undone one after the other.  On
the way the framings of the strands of the row keep their first coordinate, and two strands meet
across only at different depths, the upper of them behind.

## Main definitions

* `FieldTheoryResults.Orbifold.restFraming`: the framings of the strands of the row, at a slot the upright
  one of the screen.
* `FieldTheoryResults.Orbifold.frameSlope`: their slopes on the page.

## Main results

* `FieldTheoryResults.Orbifold.restPath_shifted_ne`: strands of one depth do not meet in any slant.
* `FieldTheoryResults.Orbifold.exists_seamUnwind`: the path from the screen to the page.
-/

open Set Filter Function Topology Real RibbonGraphB
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene laneFraming)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPoint seamPlace seamSlope plateauSum
  plateauSum_near straightPos straightPos_eq straightScale straightScale_pos slant slant_re
  openHexagon restPath_mem_openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath slots rowTable number isUpperIndex)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- The framing of a strand of the row; at a slot the direction upright on the screen. -/
def restFraming (n : ℕ) : PageStrand n → ℂ :=
  Sum.elim (fun i => laneFraming (slots n) (rowTable n i)) fun _ => ⟨1 / 20, -1⟩

/-- The framings point backwards. -/
theorem restFraming_im_neg (x : PageStrand n) : (restFraming n x).im < 0 := by
  rcases x with i | k
  · exact Stages.laneFraming_rowTable_im_neg i
  · exact neg_one_lt_zero

/-- The slope of a framing on the page. -/
def frameSlope (n : ℕ) (x : PageStrand n) : ℝ :=
  -(4 / 3) * (restFraming n x).re / (restFraming n x).im

/-- **Strands of one depth do not meet in any slant.** -/
theorem restPath_shifted_ne {x x' : PageStrand n} (hne : x ≠ x')
    (hd : segDepth n x = segDepth n x') {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (restPath n x).re + c / 20 * (restPath n x).im ≠
      (restPath n x').re + c / 20 * (restPath n x').im := by
  rcases x with i | k <;> rcases x' with i' | k'
  · obtain ⟨y, rfl⟩ := (number n).surjective i
    obtain ⟨y', rfl⟩ := (number n).surjective i'
    intro e
    have hb : isUpperIndex y = isUpperIndex y' := by
      simp only [segDepth, Sum.elim_inl, Equiv.symm_apply_apply] at hd
      cases h : isUpperIndex y <;> cases h' : isUpperIndex y' <;> simp_all
    have hy : y ≠ y' := fun h => hne (by rw [h])
    have hap : 1 / 4 ≤ |baseMiddle y - baseMiddle y'| := baseMiddle_apart
      (fun k b b' ⟨h, h'⟩ => hy (by subst h h'; simp only [isUpperIndex] at hb; rw [hb]))
      (fun g b b' ⟨h, h'⟩ => hy (by subst h h'; simp only [isUpperIndex] at hb; rw [hb])) hy
    obtain ⟨e₁, h₁⟩ := restPath_triangle y
    obtain ⟨e₂, h₂⟩ := restPath_triangle y'
    rw [hb] at h₁
    obtain ⟨a₁, a₂⟩ := abs_le.1 h₁
    obtain ⟨b₁, b₂⟩ := abs_le.1 h₂
    have hc₁ : |c / 20 * ((restPath n (.inl (number n y))).im -
        (restPath n (.inl (number n y'))).im)| ≤ 1 / 15 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hc.1 (by norm_num))]
      have : |(restPath n (.inl (number n y))).im - (restPath n (.inl (number n y'))).im| ≤ 4 / 3 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [hc.2, hc.1, abs_nonneg ((restPath n (.inl (number n y))).im -
        (restPath n (.inl (number n y'))).im)]
    obtain ⟨c₁, c₂⟩ := abs_le.1 hc₁
    rcases le_abs.1 hap with h | h <;> linarith
  · simp only [segDepth, Sum.elim_inl, Sum.elim_inr] at hd
    revert hd
    cases isUpperIndex _ <;> simp
  · simp only [segDepth, Sum.elim_inl, Sum.elim_inr] at hd
    revert hd
    cases isUpperIndex _ <;> simp
  · intro e
    simp [restPath, slots] at e
    exact hne (by rw [Fin.ext (show (k : ℕ) = k' by exact_mod_cast e)])

variable {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack} (E : BookScene C)

/-- The slope across at a strand at the seam: the slant makes the framing upright. -/
theorem exists_seamSpreads (x : PageStrand n) : ∃ T : ℝ,
    (slant (restFraming n x)).re = T * (restFraming n x).im ∧
      ∀ v, |v - (seamPoint n x).re| ≤ E.seamRoom →
        seamDepth E v = (seamPoint n x).im ∧ seamTurn E v = T := by
  have hq : Pairwise fun i j : Fin (4 * (n + 1)) =>
      3 * E.seamRoom ≤ |(seamPoint n (.inl i)).re - (seamPoint n (.inl j)).re| :=
    fun i j hij => E.seam_apart (by simpa using hij)
  rcases x with i | k
  · refine ⟨seamSlope n i, ?_, fun v hv => ⟨plateauSum_near _ E.seamRoom_pos hq hv,
      plateauSum_near _ E.seamRoom_pos hq hv⟩⟩
    simp only [restFraming, Sum.elim_inl, seamSlope]
    rw [div_mul_cancel₀ _ (Stages.laneFraming_rowTable_im_neg i).ne]
  · refine ⟨0, by simp [restFraming, slant_re]; norm_num, fun v hv => ?_⟩
    obtain ⟨h₁, h₂⟩ := seamDepth_eq_zero_near_slot E k hv
    refine ⟨h₁.trans ?_, h₂⟩
    simp [seamPoint, restPath, slots, slant, straightPos_eq]

/-- The proportions on the way: the move across, the move in depth and the slant end in turn. -/
theorem unwind_proportions (t : ℝ) :
    (smoothTransition (3 * t) = 1 ∨ smoothTransition (3 * t - 1) = 0 ∧
        smoothTransition (3 * t - 2) = 0) ∧
      (smoothTransition (3 * t - 1) = 1 ∨ smoothTransition (3 * t - 2) = 0) := by
  constructor
  · rcases le_or_gt 1 (3 * t) with h | h
    · exact .inl (smoothTransition.one_of_one_le h)
    · exact .inr ⟨smoothTransition.zero_of_nonpos (by linarith),
        smoothTransition.zero_of_nonpos (by linarith)⟩
  · rcases le_or_gt 2 (3 * t) with h | h
    · exact .inl (smoothTransition.one_of_one_le (by linarith))
    · exact .inr (smoothTransition.zero_of_nonpos (by linarith))

/-- **A strand and its framing on the way**: the move in depth only acts before the slant goes,
and the move across only before the move in depth goes. -/
theorem seamPath_strand (x : PageStrand n) {a b c : ℝ} (hab : a = 0 ∨ b = 1 ∧ c = 1)
    (hbc : b = 0 ∨ c = 1) :
    seamPath E a b c (restPath n x) =
        (1 / 2 - (1 - b) * (straightPos n (restPath n x)).im,
          4 / 3 * (seamAcross n c (restPath n x) - mid n) + 1 / 2) ∧
      ∃ T : ℝ, (slant (restFraming n x)).re = T * (restFraming n x).im ∧
        fderiv ℝ (fun q : ℝ × ℝ => seamPath E a b c ⟨q.1, q.2⟩)
            ((restPath n x).re, (restPath n x).im)
            ((restFraming n x).re, (restFraming n x).im) =
          (-(straightScale n * (restFraming n x).im), 4 / 3 * straightScale n *
            ((restFraming n x).re + c / 20 * (restFraming n x).im -
              a * (T * (restFraming n x).im))) := by
  set z := restPath n x
  set F := restFraming n x
  set S := straightScale n
  obtain ⟨T, hT, hspread⟩ := exists_seamSpreads E x
  have hpos : ∀ h : ℝ, (straightPos n (z + h • F)).re = (straightPos n z).re + h * (S * F.re) ∧
      (straightPos n (z + h • F)).im = (straightPos n z).im + h * (S * F.im) := fun h => by
    simp [straightPos_eq, S]
    constructor <;> ring
  set A := seamAcross n c z
  have hA : ∀ h : ℝ, seamAcross n c (z + h • F) = A + h * (S * (F.re + c / 20 * F.im)) :=
    fun h => by
      simp only [A, seamAcross, (hpos h).1, (hpos h).2]
      ring
  have hA1 : c = 1 → A = (seamPoint n x).re := fun hc => by
    subst hc
    simp only [A, z, seamAcross, seamPoint, slant_re]
    ring
  have him : (seamPoint n x).im = (straightPos n z).im := by simp [seamPoint, slant, z]
  set H₀ := (1 - b) * (straightPos n z).im
  have hev : ∀ᶠ h : ℝ in 𝓝 0, seamPath E a b c (z + h • F) =
      (1 / 2 - H₀ - h * (S * F.im),
        4 / 3 * (A + h * (S * (F.re + c / 20 * F.im)) - a * T * (h * (S * F.im)) - mid n)
          + 1 / 2) := by
    have hroom := E.seamRoom_pos
    have hsat := E.saturation_pos
    filter_upwards [((continuous_id.mul continuous_const).abs.tendsto (0 : ℝ)).eventually
        (Iio_mem_nhds (show |(0 : ℝ) * (S * (F.re + c / 20 * F.im))| < E.seamRoom by simpa)),
      ((continuous_id.mul continuous_const).abs.tendsto (0 : ℝ)).eventually
        (Iio_mem_nhds (show |(0 : ℝ) * (S * F.im)| < E.saturation by simpa))] with h h₁ h₂
    simp only [id, Pi.mul_apply] at h₁ h₂
    have hH : seamHeightAt E b c (z + h • F) = H₀ + h * (S * F.im) := by
      rcases hbc with hb | hc
      · rw [seamHeightAt, (hpos h).2]
        simp [H₀, hb]
      · rw [seamHeightAt, hA, (hspread _ (by rw [hA1 hc, add_sub_cancel_left]; exact h₁.le)).1,
          (hpos h).2, him]
        ring
    simp only [seamPath, hH, hA]
    refine Prod.ext (by ring) ?_
    rcases hab with ha | ⟨hb, hc⟩
    · simp [ha]
    · subst hb
      rw [(hspread _ (by rw [hA1 hc, add_sub_cancel_left]; exact h₁.le)).2,
        show H₀ + h * (S * F.im) = h * (S * F.im) by simp [H₀],
        smoothSaturation.of_abs_le hsat h₂.le]
  refine ⟨?_, T, hT, ?_⟩
  · have := hev.self_of_nhds
    simpa [H₀, A] using this
  · have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => seamPath E a b c ⟨q.1, q.2⟩) (z.re, z.im) :=
      (((contDiff_seamPath E).comp
        ((contDiff_const (c := (a, b, c))).prodMk contDiff_id)).differentiable (by simp)) _
    have hline : HasDerivAt (fun h : ℝ => ((z.re, z.im) : ℝ × ℝ) + h • (F.re, F.im))
        (F.re, F.im) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((F.re, F.im) : ℝ × ℝ)).const_add
        ((z.re, z.im) : ℝ × ℝ)
    refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique
      (HasDerivAt.congr_of_eventuallyEq ?_ (hev.mono fun h hh => by
        simp only [Function.comp_apply]
        exact (congrArg (seamPath E a b c) (Complex.ext (by simp) (by simp))).trans hh))
    have hlin : ∀ k : ℝ, HasDerivAt (fun h : ℝ => h * k) k 0 := fun k => by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const k
    refine (((hlin _).const_sub (1 / 2 - H₀)).prodMk
      (((((hlin _).const_add A).sub ((hlin _).const_mul (a * T))).sub_const (mid n)).const_mul
        (4 / 3 : ℝ) |>.add_const (1 / 2))).congr_deriv ?_
    refine Prod.ext rfl ?_
    show 4 / 3 * (S * (F.re + c / 20 * F.im) - a * T * (S * F.im)) = _
    ring

/-- The seam reads a strand at its place. -/
theorem seamRead_restPath (x : PageStrand n) : seamRead E (restPath n x) = seamPlace n x := by
  rw [← seamPath_one, (seamPath_strand E x (.inr ⟨rfl, rfl⟩) (.inr rfl)).1]
  simp only [seamAcross, seamPlace, seamPoint, slant_re, sub_self, zero_mul, sub_zero]
  ring_nf

/-- **The seam unwound**: a path on the screen of the hexagon to the page, on which the framings
of the strands keep the first coordinate one and end with their slopes, and two strands meet
across only at different depths, the upper one behind. -/
theorem exists_seamUnwind : ∃ P,
    IsPlanePath ((fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) '' {q | ⟨q.1, q.2⟩ ∈ openHexagon n}) P ∧
      (∀ z ∈ openHexagon n, P 1 (seamRead E z) = pagePlace n z) ∧
      (∀ x, (∀ t, (fderiv ℝ (P t) (seamPlace n x) (1, 0)).1 = 1) ∧
        P 1 (seamPlace n x) = pagePlace n (restPath n x) ∧
        fderiv ℝ (P 1) (seamPlace n x) (1, 0) = (1, frameSlope n x)) ∧
      ∀ t x x', x ≠ x' → (P t (seamPlace n x)).2 = (P t (seamPlace n x')).2 →
        segDepth n x ≠ segDepth n x' ∧ (segDepth n x < segDepth n x' →
          (P t (seamPlace n x)).1 < (P t (seamPlace n x')).1) := by
  let a := fun t : ℝ => 1 - smoothTransition (3 * t)
  let b := fun t : ℝ => 1 - smoothTransition (3 * t - 1)
  let c := fun t : ℝ => 1 - smoothTransition (3 * t - 2)
  have hab : ∀ t, a t = 0 ∨ b t = 1 ∧ c t = 1 := fun t =>
    (unwind_proportions t).1.imp (fun h => by simp [a, h]) fun h => by simp [b, c, h.1, h.2]
  have hbc : ∀ t, b t = 0 ∨ c t = 1 := fun t =>
    (unwind_proportions t).2.imp (fun h => by simp [b, h]) fun h => by simp [c, h]
  have hI : ∀ u : ℝ, 1 - smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨sub_nonneg.2 (smoothTransition.le_one u), sub_le_self _ (smoothTransition.nonneg u)⟩
  let F := fun (t : ℝ) (q : ℝ × ℝ) => seamPath E (a t) (b t) (c t) ⟨q.1, q.2⟩
  have hF : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => F z.1 z.2 :=
    (contDiff_seamPath E).comp
      (((contDiff_const.sub (smoothTransition.contDiff.comp
          (contDiff_const.mul contDiff_fst))).prodMk
        ((contDiff_const.sub (smoothTransition.contDiff.comp
            ((contDiff_const.mul contDiff_fst).sub contDiff_const))).prodMk
          (contDiff_const.sub (smoothTransition.contDiff.comp
            ((contDiff_const.mul contDiff_fst).sub contDiff_const))))).prodMk contDiff_snd)
  set D : Set (ℝ × ℝ) := {q | ⟨q.1, q.2⟩ ∈ openHexagon n}
  have hD : IsOpen D := (Coordinates.isOpen_openHexagon n).preimage
    Complex.equivRealProdCLM.symm.continuous
  have hF0 : F 0 = fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩ := funext fun q => by
    simp [F, a, b, c, smoothTransition.zero_of_nonpos, seamPath_one]
  have hF1 : ∀ z : ℂ, F 1 (z.re, z.im) = pagePlace n z := fun z => by
    have h := fun u (hu : (1 : ℝ) ≤ u) => smoothTransition.one_of_one_le hu
    simp [F, a, b, c, h 3 (by norm_num), h (3 - 1) (by norm_num), h (3 - 2) (by norm_num),
      seamPath_zero]
  obtain ⟨P, hP, hPF⟩ := exists_pathOfFamily hD (F := F) hF.contDiffOn
    (fun t _ q hq => seamPath_mem_openSquare E (hI _) (hI _) (hI _) hq)
    (fun t _ q _ q' _ e => by
      have := seamPath_injective E (hI _) (b t) (c t) e
      exact Prod.ext (congrArg Complex.re this) (congrArg Complex.im this))
    (fun t _ q _ => by
      rw [det_eq_det₂]
      exact area_seamPath_pos E (hI _) (b t) (c t) q)
  rw [hF0] at hP
  have hrest : ∀ x : PageStrand n, ((restPath n x).re, (restPath n x).im) ∈ D := fun x =>
    restPath_mem_openHexagon x
  have hat : ∀ x, seamPlace n x = F 0 ((restPath n x).re, (restPath n x).im) := fun x => by
    rw [hF0]
    exact (seamRead_restPath E x).symm
  have hpos : ∀ t x, P t (seamPlace n x) = (1 / 2 - (1 - b t) * (straightPos n (restPath n x)).im,
      4 / 3 * (seamAcross n (c t) (restPath n x) - mid n) + 1 / 2) := fun t x => by
    rw [hat x, (hPF t _ (hrest x)).1]
    exact (seamPath_strand E x (hab t) (hbc t)).1
  refine ⟨P, hP, fun z hz => ?_, fun x => ?_, fun t x x' hne e => ?_⟩
  · have := (hPF 1 (z.re, z.im) hz).1
    rw [hF1, hF0] at this
    exact this
  · set G := restFraming n x
    set S := straightScale n
    have hk : (-(S * G.im)) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero (straightScale_pos n).ne' (restFraming_im_neg x).ne)
    have hstart : fderiv ℝ (F 0) ((restPath n x).re, (restPath n x).im) (G.re, G.im) =
        (-(S * G.im)) • ((1 : ℝ), (0 : ℝ)) := by
      obtain ⟨-, T, hT, h⟩ := seamPath_strand E x (hab 0) (hbc 0)
      refine h.trans (Prod.ext (by simp [G, S]) ?_)
      simp only [a, c, mul_zero, zero_sub, smoothTransition.zero_of_nonpos le_rfl,
        smoothTransition.zero_of_nonpos (show (-2 : ℝ) ≤ 0 by norm_num), sub_zero, slant_re] at hT ⊢
      simp only [Prod.smul_snd, smul_eq_mul, mul_zero, one_mul]
      rw [← hT]
      ring
    have hvec : ∀ t, fderiv ℝ (P t) (seamPlace n x) (1, 0) = (-(S * G.im))⁻¹ •
        fderiv ℝ (F t) ((restPath n x).re, (restPath n x).im) (G.re, G.im) := fun t => by
      rw [hat x, ← (hPF t _ (hrest x)).2, hstart, map_smul, inv_smul_smul₀ hk]
    refine ⟨fun t => ?_, ?_, ?_⟩
    · obtain ⟨-, T, -, h⟩ := seamPath_strand E x (hab t) (hbc t)
      rw [hvec, h, Prod.smul_fst, smul_eq_mul, inv_mul_cancel₀ hk]
    · rw [hat x, (hPF 1 _ (hrest x)).1, hF1]
    · obtain ⟨-, T, -, h⟩ := seamPath_strand E x (hab 1) (hbc 1)
      rw [hvec, h]
      have h1 := fun u (hu : (1 : ℝ) ≤ u) => smoothTransition.one_of_one_le hu
      have hG := (restFraming_im_neg x).ne
      have hS := (straightScale_pos n).ne'
      refine Prod.ext (inv_mul_cancel₀ hk) ?_
      simp [a, c, h1 3 (by norm_num), h1 (3 - 2) (by norm_num), frameSlope, G, S]
      field_simp
  · rw [hpos, hpos] at e ⊢
    have hS := straightScale_pos n
    rcases hbc t with hb | hc
    · have hc' : c t ∈ Icc (0 : ℝ) 1 := hI _
      simp only [seamAcross, straightPos_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        smul_eq_mul, hb, sub_zero, one_mul] at e ⊢
      have e' : (restPath n x).re + c t / 20 * (restPath n x).im =
          (restPath n x').re + c t / 20 * (restPath n x').im :=
        mul_left_cancel₀ hS.ne' (by linear_combination 3 / 4 * e)
      refine ⟨fun h => restPath_shifted_ne hne h hc' e', fun h => ?_⟩
      have := mul_lt_mul_of_pos_left (restPath_im_lt h) hS
      linarith
    · exfalso
      simp only [hc] at e
      have hap : 3 * E.seamRoom ≤ |(seamPoint n x).re - (seamPoint n x').re| := E.seam_apart hne
      have : (seamPoint n x).re = (seamPoint n x').re := by
        simp only [seamAcross] at e
        simp only [seamPoint, slant_re]
        linarith
      rw [this, sub_self, abs_zero] at hap
      linarith [E.seamRoom_pos]

end FieldTheoryResults.Orbifold

end
