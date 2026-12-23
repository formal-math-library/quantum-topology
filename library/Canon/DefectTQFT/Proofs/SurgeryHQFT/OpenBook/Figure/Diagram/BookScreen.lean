/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookIsotopy
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowMoves

/-!
# The map of the book to the box

On the screen the flattening at the seam and the correction in the columns are a diffeomorphism
that keeps the height.  After the moves of the spiders in their windows, cut off to a smooth map
of space, and the screen it maps the straight picture into the box, turning the orientation, and
the round closure of this map is the isotopy of the open book.

## Main definitions

* `Coordinates.screenPage`, `Coordinates.screenTime`: the page point and time of a screen point.
* `Coordinates.seamScreen`, `Coordinates.flatScreen`: the flattening and the whole correction on
  the screen.
* `Cell.IsMoved`: a smooth map that is the move of each spider in its window and else the identity.

## Main results

* `Coordinates.exists_flatScreen_regular`: a diffeomorphism keeping the orientation.
* `Cell.exists_isMoved`: the cut-off moves.
* `Cell.IsMoved.injOn_screen`, `Cell.IsMoved.sign`, `Cell.IsMoved.flatScreen_mem`: on the picture.
* `Cell.IsMoved.exists_bookScreen`: the isotopy reads this map in the box.
-/

open Set Filter Function Topology RibbonGraphB Manifold
open scoped ContDiff Topology Real

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Model (mid)
open Cell (straightPoint)

variable {n : ℕ}

/-! ### Determinants -/

private theorem det3_comp {F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    det3 (fderiv ℝ (F ∘ G) x (1, 0, 0)) (fderiv ℝ (F ∘ G) x (0, 1, 0))
        (fderiv ℝ (F ∘ G) x (0, 0, 1)) =
      det3 (fderiv ℝ F (G x) (1, 0, 0)) (fderiv ℝ F (G x) (0, 1, 0))
          (fderiv ℝ F (G x) (0, 0, 1)) *
        det3 (fderiv ℝ G x (1, 0, 0)) (fderiv ℝ G x (0, 1, 0)) (fderiv ℝ G x (0, 0, 1)) := by
  rw [fderiv_comp x hF hG]
  simp only [ContinuousLinearMap.comp_apply]
  exact det3_map _ _ _ _

private theorem det3_depthShift {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (x : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (fun y : ℝ × ℝ × ℝ => (y.1 + g y.2, y.2)) x (1, 0, 0))
      (fderiv ℝ (fun y : ℝ × ℝ × ℝ => (y.1 + g y.2, y.2)) x (0, 1, 0))
      (fderiv ℝ (fun y : ℝ × ℝ × ℝ => (y.1 + g y.2, y.2)) x (0, 0, 1)) = 1 := by
  have h : HasFDerivAt (fun y : ℝ × ℝ × ℝ => (y.1 + g y.2, y.2)) _ x :=
    (hasFDerivAt_fst.add ((hg x.2).hasFDerivAt.comp x hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  rw [h.fderiv]
  simp [det3, Prod.mk_zero_zero]

private theorem det3_acrossShift {h : ℝ × ℝ × ℝ → ℝ} (hh : Differentiable ℝ h) {x : ℝ × ℝ × ℝ}
    {d : ℝ} (hd : HasDerivAt (fun s => h (x.1, s, x.2.2)) d x.2.1) :
    det3 (fderiv ℝ (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1 - h y, y.2.2)) x (1, 0, 0))
      (fderiv ℝ (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1 - h y, y.2.2)) x (0, 1, 0))
      (fderiv ℝ (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1 - h y, y.2.2)) x (0, 0, 1)) = 1 - d := by
  have hf : HasFDerivAt (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1 - h y, y.2.2)) _ x :=
    hasFDerivAt_fst.prodMk ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.sub (hh x).hasFDerivAt).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
  have e : fderiv ℝ h x (0, 1, 0) = d := by
    have hl : HasDerivAt (fun s : ℝ => (x.1, s, x.2.2)) ((0, 1, 0) : ℝ × ℝ × ℝ) x.2.1 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    exact ((hh x).hasFDerivAt.comp_hasDerivAt x.2.1 hl).unique hd
  rw [hf.fderiv]
  simp [det3, e]

/-! ### The screen -/

theorem screen_injective (n : ℕ) {ε : ℝ} (hε : 1 - 2 * ε ≠ 0) : Injective (screen n ε) := by
  intro p p' e
  rw [screen_eq_add n ε p p', screen_eq_add n ε p p] at e
  have h0 : screenFrame p p = 0 := by simp [screenFrame, Prod.ext_iff]
  rw [h0] at e
  have hs := (straightScale_pos n).ne'
  simp [Prod.ext_iff, screenFrame, hs, hε] at e
  obtain ⟨e₁, e₂, e₃⟩ := e
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linarith
  · linarith
  · linarith

/-- **The screen turns the orientation.** -/
theorem det3_screen_neg (n : ℕ) {ε : ℝ} (hε : 0 < 1 - 2 * ε) (x : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (screen n ε) x (1, 0, 0)) (fderiv ℝ (screen n ε) x (0, 1, 0))
      (fderiv ℝ (screen n ε) x (0, 0, 1)) < 0 := by
  have hd : ∀ v, fderiv ℝ (screen n ε) x v = (straightScale n * (screenFrame 0 v).1,
      4 / 3 * straightScale n * (screenFrame 0 v).2.1,
      (screenFrame 0 v).2.2 / (1 - 2 * ε)) := fun v => by
    refine (((contDiff_screen n ε).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).unique
      ?_
    show HasDerivAt (fun s : ℝ => screen n ε (x + s • v)) _ 0
    have e : ∀ s : ℝ, screen n ε (x + s • v) = screen n ε x +
        s • (straightScale n * (screenFrame 0 v).1, 4 / 3 * straightScale n * (screenFrame 0 v).2.1,
          (screenFrame 0 v).2.2 / (1 - 2 * ε)) := fun s => by
      rw [screen_eq_add n ε x]
      refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [screenFrame] <;> ring
    simp only [e]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul _ _)
  rw [hd, hd, hd]
  have hs := straightScale_pos n
  simp [det3, screenFrame]
  rw [neg_div]
  nlinarith [mul_pos (mul_pos hs hs) (div_pos one_pos hε)]

/-- A point of the upright copy is strictly within a quarter of the middle in depth. -/
theorem abs_im_straightPos_lt {z : ℂ} (hz : z ∈ openHexagon n) :
    |(straightPos n z).im| < 1 / 4 := by
  have hc : ∀ᶠ s : ℝ in 𝓝 0, z + s * Complex.I ∈ openHexagon n :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto' (0 : ℝ) z
      (by simp) |>.eventually ((isOpen_openHexagon n).mem_nhds hz)
  obtain ⟨r, hr₀, hr₁⟩ := Metric.eventually_nhds_iff.1 hc
  have key : ∀ s : ℝ, |s| < r → |(straightPos n z).im + straightScale n * s| ≤ 1 / 4 :=
    fun s hs => by
      have := (abs_slanted_le (hr₁ (show dist s 0 < r by simpa [Real.dist_eq] using hs))
        (r := 0) ⟨le_rfl, zero_le_one⟩).2
      simpa [straightPos, mul_add, add_assoc] using this
  have hs := straightScale_pos n
  have h₀ := abs_le.1 (key (r / 2) (by rw [abs_of_pos (half_pos hr₀)]; linarith))
  have h₁ := abs_le.1 (key (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr₀)]; linarith))
  have := mul_pos hs (half_pos hr₀)
  rw [abs_lt]
  constructor <;> linarith

/-! ### The correction on the screen -/

/-- The point of the slanted page of a point of the screen. -/
def screenPage (n : ℕ) (x : ℝ × ℝ × ℝ) : ℂ :=
  ⟨mid n + 3 / 4 * (x.2.1 - 1 / 2), 1 / 2 - x.1⟩

/-- The time of the height of a point of the screen. -/
def screenTime (ε : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  1 - ε - (1 - 2 * ε) * x.2.2

theorem screenTime_screen (n : ℕ) {ε : ℝ} (hε : 1 - 2 * ε ≠ 0) (p : ℝ × ℝ × ℝ) :
    screenTime ε (screen n ε p) = p.2.2 := by
  simp only [screenTime, screen]
  rw [mul_div_cancel₀ _ hε]
  ring

theorem screenPage_screen (n : ℕ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    screenPage n (screen n ε p) = slant (straightPos n (straightPoint p)) := by
  apply Complex.ext <;> simp [screenPage, screen]
  ring

/-- The round closure of a point of the screen. -/
theorem boxMap_eq_spot (τ : ℝ → ℝ) (x : ℝ × ℝ × ℝ) :
    boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ x = spot n (screenPage n x) (τ x.2.2) := by
  rw [boxMap, spot_eq]
  have e : (n : ℝ) / 2 + 7 / 8 - 3 / 4 * x.2.1 = n - (screenPage n x).re := by
    simp only [screenPage, mid]
    ring
  rw [e]
  simp [screenPage]

section Flat

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ℕ) (ε : ℝ) (q : ι → ℂ) (m : ι → ℝ)
  (ε' ρ' η : ℝ) (qc : κ → ℂ) (t₀ : κ → ℝ) (a : κ → ℝ × ℝ) (ρ v : ℝ)

/-- **The flattening at the seam on the screen.** -/
def seamScreen (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let u := seamShift q m ε' ρ' η 1 (screenTime ε x) (screenPage n x)
  (1 / 2 - u.im, 4 / 3 * (u.re - mid n) + 1 / 2, x.2.2)

/-- **The flattening and the correction on the screen.** -/
def flatScreen (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  columnScreen n ε qc t₀ a ρ v (seamScreen n ε q m ε' ρ' η x)

theorem screenPage_seamScreen (x : ℝ × ℝ × ℝ) :
    screenPage n (seamScreen n ε q m ε' ρ' η x) =
      seamShift q m ε' ρ' η 1 (screenTime ε x) (screenPage n x) := by
  apply Complex.ext <;> simp [screenPage, seamScreen]
  ring

theorem screenPage_columnScreen (x : ℝ × ℝ × ℝ) :
    screenPage n (columnScreen n ε qc t₀ a ρ v x) =
      columnShift qc t₀ a ρ v 1 (screenTime ε x) (screenPage n x) := by
  apply Complex.ext <;> simp [screenPage, columnScreen, columnShift, screenTime]
  ring

theorem screenPage_flatScreen (x : ℝ × ℝ × ℝ) :
    screenPage n (flatScreen n ε q m ε' ρ' η qc t₀ a ρ v x) =
      flatPage q m ε' ρ' η qc t₀ a ρ v (screenTime ε x) (screenPage n x) := by
  rw [flatScreen, screenPage_columnScreen, screenPage_seamScreen]
  rfl

/-- **The round closure reads the flattened screen.** -/
theorem boxMap_flatScreen {ε : ℝ} {τ : ℝ → ℝ} {x : ℝ × ℝ × ℝ}
    (hτ : τ x.2.2 = screenTime ε x) :
    boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ (flatScreen n ε q m ε' ρ' η qc t₀ a ρ v x) =
      spot n (flatPage q m ε' ρ' η qc t₀ a ρ v (screenTime ε x) (screenPage n x))
        (screenTime ε x) := by
  rw [boxMap_eq_spot, screenPage_flatScreen]
  exact congrArg _ hτ

/-- The round closure of the flattened screen of a straight point. -/
theorem boxMap_flatScreen_screen {ε : ℝ} (hε : 1 - 2 * ε ≠ 0) {τ : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hτ : τ (screen n ε p).2.2 = p.2.2) :
    boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ
        (flatScreen n ε q m ε' ρ' η qc t₀ a ρ v (screen n ε p)) =
      spot n (flatPage q m ε' ρ' η qc t₀ a ρ v p.2.2 (slant (straightPos n (straightPoint p))))
        p.2.2 := by
  rw [boxMap_flatScreen, screenTime_screen n hε, screenPage_screen]
  rw [hτ, screenTime_screen n hε]

/-- **Where the seam stands still only the columns move.** -/
theorem flatScreen_of_still (hρ' : 0 < ρ') (hε'₀ : 0 < ε') (hε' : ε' ≤ 1 / 4) {x : ℝ × ℝ × ℝ}
    (h : screenTime ε x ∈ Icc (2 * ε') (1 - 2 * ε') ∨
      ∀ i, 2 * ρ' ≤ |(screenPage n x).re - (q i).re|) :
    flatScreen n ε q m ε' ρ' η qc t₀ a ρ v x = columnScreen n ε qc t₀ a ρ v x := by
  have e := seamShift_of_still q m ε' ρ' η hρ' hε'₀ hε' h 1
  rw [flatScreen]
  congr 1
  simp only [seamScreen, e]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
    simp only [screenPage] <;> ring

theorem contDiff_screenPage : ContDiff ℝ ∞ (screenPage n) :=
  Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_const.add (contDiff_const.mul
    ((contDiff_fst.comp contDiff_snd).sub contDiff_const))).prodMk
      (contDiff_const.sub contDiff_fst))

theorem contDiff_screenTime : ContDiff ℝ ∞ (screenTime ε) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_snd.comp contDiff_snd))

theorem contDiff_flatScreen (hv₀ : 0 < v) (hv : v < 1 / 4) :
    ContDiff ℝ ∞ (flatScreen n ε q m ε' ρ' η qc t₀ a ρ v) := by
  have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
      seamShift q m ε' ρ' η 1 (screenTime ε x) (screenPage n x) :=
    (contDiff_seamShift q m ε' ρ' η).comp
      ((contDiff_screenTime ε).prodMk (contDiff_screenPage n))
  exact (contDiff_columnScreen n ε qc t₀ a ρ v hv₀ hv).comp
    ((contDiff_const.sub (Complex.imCLM.contDiff.comp hu)).prodMk
      (((contDiff_const.mul ((Complex.reCLM.contDiff.comp hu).sub contDiff_const)).add
        contDiff_const).prodMk (contDiff_snd.comp contDiff_snd)))

/-- **For small saturation the correction is a diffeomorphism** that keeps the orientation and
moves little across. -/
theorem exists_flatScreen_regular (hρ' : 0 < ρ') (hv₀ : 0 < v) (hv : v < 1 / 4) :
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
      Injective (flatScreen n ε q m ε' ρ' η qc t₀ a ρ v) ∧
      (∀ x, 0 < det3 (fderiv ℝ (flatScreen n ε q m ε' ρ' η qc t₀ a ρ v) x (1, 0, 0))
        (fderiv ℝ (flatScreen n ε q m ε' ρ' η qc t₀ a ρ v) x (0, 1, 0))
        (fderiv ℝ (flatScreen n ε q m ε' ρ' η qc t₀ a ρ v) x (0, 0, 1))) ∧
      ∀ x, |(flatScreen n ε q m ε' ρ' η qc t₀ a ρ v x).2.1 - x.2.1| < 1 / 10 := by
  set D := plateauSum q m ρ'
  have hD : ContDiff ℝ ∞ D := contDiff_plateauSum q m ρ'
  obtain ⟨R, hR⟩ : ∃ R, ∀ x, R < |x| → ∀ i, 2 * ρ' ≤ |x - (q i).re| := by
    obtain ⟨c, hc⟩ := Finite.exists_le fun i => |(q i).re|
    exact ⟨c + 2 * ρ', fun x hx i => by linarith [hc i, abs_sub_abs_le_abs_sub x (q i).re]⟩
  have hsupp : HasCompactSupport D := HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R)
    fun x hx => Finset.sum_eq_zero fun i _ => by
      rw [plateau_eq_zero hρ' (hR x (by simpa [Real.dist_eq] using hx) i), mul_zero]
  obtain ⟨Cd, hCd⟩ := hsupp.deriv.exists_bound_of_continuous (hD.continuous_deriv (by simp))
  set Q := max Cd 0 + ∑ i, |m i| + 1
  have hsum : 0 ≤ ∑ i, |m i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hQ : 0 < Q := by positivity
  refine ⟨1 / (40 * Q), by positivity, fun η hη => ?_⟩
  have hη' := hη.2
  rw [le_div_iff₀ (by positivity)] at hη'
  set depth : ℝ × ℝ → ℝ := fun s => seamBump ε' (1 - ε - (1 - 2 * ε) * s.2) *
    plateauSum q (fun i => (q i).im) ρ' (mid n + 3 / 4 * (s.1 - 1 / 2)) with hdepth
  set side : ℝ × ℝ × ℝ → ℝ := fun y => 4 / 3 * (seamBump (ε' / 2) (screenTime ε y) *
    D (mid n + 3 / 4 * (y.2.1 - 1 / 2)) * Real.smoothSaturation η (1 / 2 - y.1)) with hside
  set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => (y.1 + depth y.2, y.2)
  set B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => (y.1, y.2.1 - side y, y.2.2)
  set column : ℝ × ℝ → ℝ := fun s => columnDepth qc t₀ a ρ v (1 - ε - (1 - 2 * ε) * s.2)
    (mid n + 3 / 4 * (s.1 - 1 / 2))
  set C : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => (y.1 + column y.2, y.2)
  have hre : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => mid n + 3 / 4 * (y.2.1 - 1 / 2) :=
    contDiff_const.add (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const))
  have hre₂ : ContDiff ℝ ∞ fun s : ℝ × ℝ => mid n + 3 / 4 * (s.1 - 1 / 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))
  have ht₂ : ContDiff ℝ ∞ fun s : ℝ × ℝ => 1 - ε - (1 - 2 * ε) * s.2 :=
    contDiff_const.sub (contDiff_const.mul contDiff_snd)
  have hdepth₁ : ContDiff ℝ ∞ depth :=
    (((contDiff_seamBump ε').comp ht₂).mul ((contDiff_plateauSum q _ ρ').comp hre₂) :)
  have hside₁ : ContDiff ℝ ∞ side := ((contDiff_const (c := (4 / 3 : ℝ))).mul
    ((((contDiff_seamBump (ε' / 2)).comp (contDiff_screenTime ε)).mul (hD.comp hre)).mul
      ((Real.smoothSaturation.contDiff η).comp
        ((contDiff_const (c := (1 / 2 : ℝ))).sub contDiff_fst))) :)
  have hcolumn : ContDiff ℝ ∞ column :=
    ((contDiff_columnDepth qc t₀ a ρ hv₀ hv).comp (ht₂.prodMk hre₂) :)
  have dA : Differentiable ℝ A :=
    ((contDiff_fst.add (hdepth₁.comp contDiff_snd)).prodMk contDiff_snd).differentiable (by simp)
  have dB : Differentiable ℝ B := (contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).sub
    hside₁).prodMk (contDiff_snd.comp contDiff_snd))).differentiable (by simp)
  have dC : Differentiable ℝ C :=
    ((contDiff_fst.add (hcolumn.comp contDiff_snd)).prodMk contDiff_snd).differentiable (by simp)
  have heq : flatScreen n ε q m ε' ρ' η qc t₀ a ρ v = C ∘ (B ∘ A) := funext fun x => by
    have e : seamScreen n ε q m ε' ρ' η x = B (A x) := by
      simp only [seamScreen, seamShift, B, A, hdepth, hside, screenPage, screenTime, one_mul]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp only
        ring
      · simp only
        rw [show (1 : ℝ) / 2 - (x.1 + seamBump ε' (1 - ε - (1 - 2 * ε) * x.2.2) *
            plateauSum q (fun i => (q i).im) ρ' (mid n + 3 / 4 * (x.2.1 - 1 / 2))) =
          1 / 2 - x.1 - seamBump ε' (1 - ε - (1 - 2 * ε) * x.2.2) *
            plateauSum q (fun i => (q i).im) ρ' (mid n + 3 / 4 * (x.2.1 - 1 / 2)) by ring]
        ring
    show columnScreen n ε qc t₀ a ρ v (seamScreen n ε q m ε' ρ' η x) = C (B (A x))
    rw [e]
    rfl
  set d : ℝ × ℝ × ℝ → ℝ := fun y => seamBump (ε' / 2) (screenTime ε y) *
    deriv D (mid n + 3 / 4 * (y.2.1 - 1 / 2)) * Real.smoothSaturation η (1 / 2 - y.1) with hd_def
  have hd : ∀ y : ℝ × ℝ × ℝ, HasDerivAt (fun s => side (y.1, s, y.2.2)) (d y) y.2.1 := fun y => by
    have h₁ : HasDerivAt (fun s : ℝ => mid n + 3 / 4 * (s - 1 / 2)) (3 / 4) y.2.1 := by
      exact ((((hasDerivAt_id' y.2.1).sub_const (1 / 2 : ℝ)).const_mul (3 / 4 : ℝ)).const_add
        (mid n)).congr_deriv (mul_one _)
    refine (((((hD.differentiable (by simp) _).hasDerivAt.comp y.2.1 h₁).const_mul
      (seamBump (ε' / 2) (screenTime ε y))).mul_const
        (Real.smoothSaturation η (1 / 2 - y.1))).const_mul (4 / 3)).congr_deriv ?_
    simp only [hd_def]
    ring
  have hdle : ∀ y, d y < 1 := fun y => by
    refine lt_of_le_of_lt ((le_abs_self _).trans ?_) (show (2 * η * Q : ℝ) < 1 by linarith)
    rw [hd_def, abs_mul, abs_mul, abs_of_nonneg (seamBump_mem _ _).1]
    have h₁ : |deriv D (mid n + 3 / 4 * (y.2.1 - 1 / 2))| ≤ Q := by
      have := (Real.norm_eq_abs _).symm.trans_le (hCd (mid n + 3 / 4 * (y.2.1 - 1 / 2)))
      linarith [le_max_left Cd 0]
    calc _ ≤ 1 * Q * (2 * η) :=
          mul_le_mul (mul_le_mul (seamBump_mem _ _).2 h₁ (abs_nonneg _) zero_le_one)
            (Real.smoothSaturation.abs_le hη.1 _) (abs_nonneg _) (by positivity)
      _ = 2 * η * Q := by ring
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [heq]
    have hA : Injective A := fun x y e => by
      simp only [A, Prod.mk.injEq] at e
      exact Prod.ext (by rw [e.2] at e; linarith [e.1]) e.2
    have hC : Injective C := fun x y e => by
      simp only [C, Prod.mk.injEq] at e
      exact Prod.ext (by rw [e.2] at e; linarith [e.1]) e.2
    have hB : Injective B := fun x y e => by
      simp only [B, Prod.mk.injEq] at e
      obtain ⟨e₁, e₂, e₃⟩ := e
      have hm : StrictMono fun s => s - side (x.1, s, x.2.2) :=
        strictMono_of_deriv_pos fun s => by
          rw [((hasDerivAt_id' s).fun_sub (hd (x.1, s, x.2.2))).deriv]
          linarith [hdle (x.1, s, x.2.2)]
      refine Prod.ext e₁ (Prod.ext (hm.injective ?_) e₃)
      show x.2.1 - side x = y.2.1 - side (x.1, y.2.1, x.2.2)
      rw [e₁, e₃]
      exact e₂
    exact hC.comp (hB.comp hA)
  · rw [heq, det3_comp (dC _) ((dB.comp dA) x), det3_comp (dB _) (dA x),
      det3_depthShift (hdepth₁.differentiable (by simp)),
      det3_depthShift (hcolumn.differentiable (by simp)),
      det3_acrossShift (hside₁.differentiable (by simp)) (hd (A x))]
    linarith [hdle (A x)]
  · have h := abs_re_seamShift_sub_le q m ε' ρ' η hη.1 (screenTime ε x) (screenPage n x)
    set u := seamShift q m ε' ρ' η 1 (screenTime ε x) (screenPage n x)
    show |4 / 3 * (u.re - mid n) + 1 / 2 - x.2.1| < 1 / 10
    rw [show 4 / 3 * (u.re - mid n) + 1 / 2 - x.2.1 = 4 / 3 * (u.re - (screenPage n x).re) by
      simp only [screenPage]; ring, abs_mul, abs_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]
    nlinarith [le_max_right Cd 0, hη.1]

end Flat

/-- **The move of a spider keeps the orientation.** -/
theorem SpiderMove.det3_apply_pos {S : SpiderMove} (hS : S.IsFit) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (S.apply 1) p (1, 0, 0)) (fderiv ℝ (S.apply 1) p (0, 1, 0))
      (fderiv ℝ (S.apply 1) p (0, 0, 1)) := by
  set d : ℝ → ℝ := fun r => det3 (fderiv ℝ (S.apply r) p (1, 0, 0))
    (fderiv ℝ (S.apply r) p (0, 1, 0)) (fderiv ℝ (S.apply r) p (0, 0, 1))
  have he : ∀ r v, fderiv ℝ (S.apply r) p v = fderiv ℝ (uncurry S.apply) (r, p) (0, v) :=
    fun r v => by
      have h : HasFDerivAt (S.apply r) _ p :=
        ((S.contDiff_apply.differentiable (by simp) (r, p)).hasFDerivAt.comp p
          (hasFDerivAt_prodMk_right r p) :)
      rw [h.fderiv]
      simp
  have hc : ∀ v, Continuous fun r => fderiv ℝ (S.apply r) p v := fun v => by
    simp only [he]
    exact ((S.contDiff_apply.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hdc : Continuous d := by
    have := hc (1, 0, 0)
    have := hc (0, 1, 0)
    have := hc (0, 0, 1)
    simp only [d, det3]
    fun_prop
  have hne : ∀ r ∈ Icc (0 : ℝ) 1, d r ≠ 0 := fun r hr h0 => by
    have hb := (bijective_fderiv_apply hS hr p).2
    obtain ⟨x, hx⟩ := hb (1, 0, 0)
    obtain ⟨y, hy⟩ := hb (0, 1, 0)
    obtain ⟨z, hz⟩ := hb (0, 0, 1)
    have h := det3_map (fderiv ℝ (S.apply r) p) x y z
    rw [show det3 (fderiv ℝ (S.apply r) p (1, 0, 0)) (fderiv ℝ (S.apply r) p (0, 1, 0))
      (fderiv ℝ (S.apply r) p (0, 0, 1)) = d r from rfl, h0, hx, hy, hz, zero_mul] at h
    norm_num [det3] at h
  have h0 : d 0 = 1 := by
    simp [d, show S.apply 0 = id from funext S.apply_zero, det3]
  refine lt_of_not_ge fun hle => ?_
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' zero_le_one hdc.continuousOn
    (show (0 : ℝ) ∈ Icc (d 1) (d 0) from ⟨hle, by rw [h0]; exact zero_le_one⟩)
  exact hne r hr hr0

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary)
open Coordinates (screen screenTime flatScreen flatPage bookSpot spot slant straightPos openHexagon
  isOpen_openHexagon offSlits_of_mem_straightDomain)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule)

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l)

/-- **A map of space moves the straight picture** by the move of each spider near its window and
is the identity near the rest. -/
structure IsMoved (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (B : Fin l.length → Coordinates.SpiderMove) (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ M
  eventually_move : ∀ k, ∀ p ∈ windowPart hr S k, M =ᶠ[𝓝 p] (B k).apply 1
  eventually_rest : ∀ p ∈ straightSupport hr S, (∀ k, p ∉ windowPart hr S k) → M =ᶠ[𝓝 p] id
  injOn : InjOn M (straightSupport hr S)
  det_pos : ∀ p ∈ straightSupport hr S, 0 < det3 (fderiv ℝ M p (1, 0, 0))
    (fderiv ℝ M p (0, 1, 0)) (fderiv ℝ M p (0, 0, 1))
  mem_hexagon : ∀ p ∈ straightSupport hr S, straightPoint (M p) ∈ openHexagon n
  time_cases : ∀ p ∈ straightSupport hr S, (M p).2.2 = p.2.2 ∨ ∃ k : Fin l.length,
    |(l.length : ℝ) * (M p).2.2 - (k.1 + 1 / 2)| < 1 / 20

variable {hr}

/-- **The cut-off moves.** -/
theorem exists_isMoved {μ : Fin l.length → Fin 4 → ℝ} (hl : 0 < l.length)
    {e : Fin l.length → ℝ × ℝ} {δ : Fin l.length → ℝ}
    {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hS : ∀ k, IsStraightening (e k) (δ k) (S k))
    {X : Type*} [TopologicalSpace X] {Q : C(page n × Icc (0 : ℝ) 1, X)}
    (hQ : ∀ x : page n, Q (x, 1) = Q (pageMonodromy W x, 0))
    {B : Fin l.length → Coordinates.SpiderMove} (hB : ∀ k, IsWindowMove hr k (μ k) (B k))
    (hsub : ∀ k, windowPart hr S k ⊆ windowRoom hr k (1 / 10))
    (hmaps : ∀ k, ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ windowPart hr S k,
      (B k).apply r p ∈ windowRoom hr k (1 / 20) ∨ p ∈ (B k).still) :
    ∃ M, IsMoved hr S B M := by
  classical
  set P := straightSupport hr S with hP_def
  have hP : IsCompact P := isCompact_straightSupport hr hS
  have hfix : ∀ k, ∀ p ∈ (B k).still, (B k).apply 1 p = p := fun k p hp =>
    Coordinates.SpiderMove.apply_of_still (hB k).toIsFit hp 1
  set U : Fin l.length → Set (ℝ × ℝ × ℝ) := fun k =>
    windowRoom hr k (1 / 10) ∩ (windowRoom hr k (1 / 20) ∪ (B k).still ∪ Pᶜ)
  have hU : ∀ k, IsOpen (U k) := fun k => (isOpen_windowRoom hr k _).inter
    (((isOpen_windowRoom hr k _).union (B k).isOpen_still).union hP.isClosed.isOpen_compl)
  have hKU : ∀ k, windowPart hr S k ⊆ U k := fun k p hp => ⟨hsub k hp, Or.inl (by
    have h := hmaps k 0 ⟨le_rfl, zero_le_one⟩ p hp
    rwa [(B k).apply_zero] at h)⟩
  choose χ hχ _ hχ1 C hC hCU hχ0 using fun k =>
    exists_contDiff_eq_one_near (isCompact_windowPart hr hS k) (hU k) (hKU k)
  set M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => p + ∑ k, χ k p • ((B k).apply 1 p - p)
  have hf : ∀ k, ContDiff ℝ ∞ ((B k).apply 1) := fun k =>
    ((B k).contDiff_apply.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id) :)
  have hzero : ∀ k p, p ∉ C k → ∀ᶠ x in 𝓝 p, χ k x • ((B k).apply 1 x - x) = 0 := fun k p hp => by
    filter_upwards [(hC k).isClosed.isOpen_compl.mem_nhds hp] with x hx
    rw [hχ0 k x hx, zero_smul]
  have hmove : ∀ k, ∀ p ∈ windowPart hr S k, M =ᶠ[𝓝 p] (B k).apply 1 := fun k p hp => by
    have h : ∀ j, ∀ᶠ x in 𝓝 p, j ≠ k → χ j x • ((B j).apply 1 x - x) = 0 := fun j => by
      by_cases hj : j = k
      · exact .of_forall fun x hne => absurd hj hne
      · refine (hzero j p fun hp' => ?_).mono fun x hx _ => hx
        exact (disjoint_left.1 (pairwise_disjoint_windowRoom hr (by norm_num) hj)
          (hCU j hp').1) (hsub k hp)
    filter_upwards [eventually_all.2 h, eventually_nhdsSet_iff_forall.1 (hχ1 k) p hp]
      with x hx hx1
    show x + _ = _
    rw [Finset.sum_eq_single k (fun j _ hj => hx j hj) fun h => absurd (Finset.mem_univ k) h,
      hx1, one_smul, add_sub_cancel]
  have hrest : ∀ p ∈ P, (∀ k, p ∉ windowPart hr S k) → M =ᶠ[𝓝 p] id := fun p hp hno => by
    have h : ∀ k, ∀ᶠ x in 𝓝 p, χ k x • ((B k).apply 1 x - x) = 0 := fun k => by
      by_cases hpC : p ∈ C k
      · obtain ⟨-, (hO | hV) | hc⟩ := hCU k hpC
        · exact absurd (mem_windowPart hr le_rfl hp hO) (hno k)
        · filter_upwards [(B k).isOpen_still.mem_nhds hV] with x hx
          rw [hfix k x hx, sub_self, smul_zero]
        · exact absurd hp hc
      · exact hzero k p hpC
    filter_upwards [eventually_all.2 h] with x hx
    show x + _ = x
    rw [Finset.sum_eq_zero fun k _ => hx k, add_zero]
  have hcases : ∀ p ∈ P, M p = p ∨ ∃ k, p ∈ windowPart hr S k ∧ M p = (B k).apply 1 p ∧
      M p ∈ windowRoom hr k (1 / 20) := fun p hp => by
    by_cases h : ∃ k, p ∈ windowPart hr S k
    · obtain ⟨k, hk⟩ := h
      have e := (hmove k p hk).self_of_nhds
      rcases hmaps k 1 ⟨zero_le_one, le_rfl⟩ p hk with hO | hV
      · exact Or.inr ⟨k, hk, e, e ▸ hO⟩
      · exact Or.inl (e.trans (hfix k p hV))
    · exact Or.inl (hrest p hp fun k hk => h ⟨k, hk⟩).self_of_nhds
  refine ⟨M, contDiff_id.add (ContDiff.sum fun k _ => (hχ k).smul ((hf k).sub contDiff_id)),
    hmove, hrest, fun p hp p' hp' e => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · -- injective
    have key : ∀ k, ∀ p ∈ P, ∀ p' ∈ P, p ∈ windowPart hr S k →
        M p ∈ windowRoom hr k (1 / 20) → M p' = M p → p = p' := fun k p _ p' hp' hk hO e => by
      have hk' : p' ∈ windowPart hr S k := by
        rcases hcases p' hp' with h | ⟨j, hj, -, hjO⟩
        · exact mem_windowPart hr le_rfl hp' (h ▸ e.symm ▸ hO)
        · obtain rfl : j = k := by_contra fun hne =>
            disjoint_left.1 (pairwise_disjoint_windowRoom hr (by norm_num) hne) hjO
              (e.symm ▸ hO)
          exact hj
      rw [(hmove k p hk).self_of_nhds, (hmove k p' hk').self_of_nhds] at e
      exact (Coordinates.SpiderMove.apply_injective (hB k).toIsFit ⟨zero_le_one, le_rfl⟩ e).symm
    rcases hcases p hp with h | ⟨k, hk, -, hO⟩
    · rcases hcases p' hp' with h' | ⟨k, hk, -, hO⟩
      · rw [h, h'] at e
        exact e
      · exact (key k p' hp' p hp hk hO e).symm
    · exact key k p hp p' hp' hk hO e.symm
  · by_cases h : ∃ k, p ∈ windowPart hr S k
    · obtain ⟨k, hk⟩ := h
      rw [(hmove k p hk).fderiv_eq]
      exact Coordinates.SpiderMove.det3_apply_pos (hB k).toIsFit p
    · rw [(hrest p hp fun k hk => h ⟨k, hk⟩).fderiv_eq, fderiv_id]
      norm_num [det3]
  · rcases hcases p hp with h | ⟨k, -, -, hO⟩
    · rw [h]
      exact (offSlits_of_mem_straightDomain (straightSupport_mem hr hS hQ hl p hp).2).2
    · exact (offSlits_of_mem_straightDomain (windowRoom_mem_straightDomain hr (by norm_num) hO).2).2
  · rcases hcases p hp with h | ⟨k, -, -, hO⟩
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨k, hO.2⟩

namespace IsMoved

variable {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {B : Fin l.length → Coordinates.SpiderMove} {M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  (h : IsMoved hr S B M)

include h

/-- **Away from the windows in time it is the identity.** -/
theorem eventually_end {p : ℝ × ℝ × ℝ} (hp : p ∈ straightSupport hr S)
    (ht : (l.length : ℝ) * p.2.2 < 9 / 20 ∨ (l.length : ℝ) - 9 / 20 < l.length * p.2.2) :
    M =ᶠ[𝓝 p] id :=
  h.eventually_rest p hp fun k hk => by
    have hk' : (k.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast k.isLt
    obtain ⟨h₀, h₁⟩ := abs_le.1 hk.2.2
    rcases ht with ht | ht <;> linarith [(k.1.cast_nonneg : (0 : ℝ) ≤ k.1)]

/-- Between the margins the time stays between them. -/
theorem time_mem {ε : ℝ} (hε : ε ≤ 1 / (4 * l.length)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ straightSupport hr S) :
    (p.2.2 ∈ Icc ε (1 - ε) → (M p).2.2 ∈ Icc ε (1 - ε)) ∧
      (p.2.2 ∈ Ioo ε (1 - ε) → (M p).2.2 ∈ Ioo ε (1 - ε)) := by
  rcases h.time_cases p hp with e | ⟨k, hk⟩
  · rw [e]
    exact ⟨id, id⟩
  · have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
    have hk' : (k.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast k.isLt
    rw [le_div_iff₀ (by positivity)] at hε
    obtain ⟨h₀, h₁⟩ := abs_lt.1 hk
    have hm : (M p).2.2 ∈ Ioo ε (1 - ε) :=
      ⟨lt_of_mul_lt_mul_left (show (l.length : ℝ) * ε < l.length * (M p).2.2 by
          linarith [(k.1.cast_nonneg : (0 : ℝ) ≤ k.1)]) hF.le,
        lt_of_mul_lt_mul_left (show (l.length : ℝ) * (M p).2.2 < l.length * (1 - ε) by
          linarith) hF.le⟩
    exact ⟨fun _ => Ioo_subset_Icc_self hm, fun _ => hm⟩

/-- **After the screen it is injective on the picture.** -/
theorem injOn_screen {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hF : Injective F) {ε : ℝ}
    (hε : 1 - 2 * ε ≠ 0) : InjOn (F ∘ screen n ε ∘ M) (straightSupport hr S) :=
  ((hF.comp (Coordinates.screen_injective n hε)).injOn (s := univ)).comp h.injOn (mapsTo_univ _ _)

/-- **After the screen it turns the orientation.** -/
theorem det3_screen_neg {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hF : Differentiable ℝ F)
    (hpos : ∀ x, 0 < det3 (fderiv ℝ F x (1, 0, 0)) (fderiv ℝ F x (0, 1, 0))
      (fderiv ℝ F x (0, 0, 1))) {ε : ℝ} (hε : 0 < 1 - 2 * ε) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ straightSupport hr S) :
    det3 (fderiv ℝ (F ∘ screen n ε ∘ M) p (1, 0, 0)) (fderiv ℝ (F ∘ screen n ε ∘ M) p (0, 1, 0))
      (fderiv ℝ (F ∘ screen n ε ∘ M) p (0, 0, 1)) < 0 := by
  have hs := (Coordinates.contDiff_screen n ε).differentiable (by simp)
  have hM := h.contDiff.differentiable (by simp)
  rw [fderiv_comp p (hF _) ((hs.comp hM) p), fderiv_comp p (hs _) (hM p)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map, det3_map (fderiv ℝ (screen n ε) (M p))]
  exact mul_neg_of_pos_of_neg (hpos _)
    (mul_neg_of_neg_of_pos (Coordinates.det3_screen_neg n hε _) (h.det_pos p hp))

/-- **It shows every spider with the sign of its flip.** -/
theorem sign {e : Fin l.length → ℝ × ℝ} {δ : Fin l.length → ℝ}
    (hS : ∀ k, IsStraightening (e k) (δ k) (S k)) {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : Differentiable ℝ F) (hpos : ∀ x, 0 < det3 (fderiv ℝ F x (1, 0, 0))
      (fderiv ℝ F x (0, 1, 0)) (fderiv ℝ F x (0, 0, 1))) {ε : ℝ} (hε : 0 < 1 - 2 * ε)
    (k : Fin l.length) (j : Fin 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    let P := spider ((centres W ∘ hr.time) ((k.1 + 1 / 2) / l.length)) l[k.1] (S k) l.length k
    0 < outward l[k.1].positive *
      det3 (fderiv ℝ (F ∘ screen n ε ∘ M ∘ P) (DualModel.leg j t) (1, 0, 0))
        (fderiv ℝ (F ∘ screen n ε ∘ M ∘ P) (DualModel.leg j t) (0, 1, 0))
        (fderiv ℝ (F ∘ screen n ε ∘ M ∘ P) (DualModel.leg j t) (0, 0, 1)) := by
  intro P
  set x := DualModel.leg j t
  have hx : P x ∈ straightSupport hr S := Or.inl (mem_iUnion.2 ⟨k, mem_image_of_mem _
    (Or.inr (mem_iUnion.2 ⟨j, t, Ico_subset_Icc_self ht, rfl⟩))⟩)
  have hs : x ∈ MoveBall.solid := fun i => (DualModel.leg_mem_openTetrahedron j ht i).le
  have hneg : outward l[k.1].positive *
      det3 (fderiv ℝ P x (1, 0, 0)) (fderiv ℝ P x (0, 1, 0)) (fderiv ℝ P x (0, 0, 1)) < 0 := by
    have hstage := hr.isStage_end (j := k.1) k.isLt.le
    simp only [P, Function.comp_apply]
    rw [show centres W (hr.time ((k.1 + 1 / 2) / l.length)) = centres W (hr.depth (k.1 + 1)) from
      centres_time_middle hr k]
    exact det3_spider_neg (hr.valid k.isLt) hstage k.pos k.1
      ((hS k).contDiff.differentiable (by simp) _) ((hS k).det_pos _ (slot_mem_solid _ hs))
  have hG : Differentiable ℝ (F ∘ screen n ε ∘ M) :=
    hF.comp (((Coordinates.contDiff_screen n ε).differentiable (by simp)).comp
      (h.contDiff.differentiable (by simp)))
  have hPd : Differentiable ℝ P :=
    (contDiff_spider _ _ (hS k).contDiff _ _).differentiable (by simp)
  rw [show F ∘ screen n ε ∘ M ∘ P = (F ∘ screen n ε ∘ M) ∘ P from rfl,
    fderiv_comp x (hG _) (hPd x)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map]
  have := h.det3_screen_neg hF hpos hε hx
  nlinarith

section Flat

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ι → ℂ} {m : ι → ℝ} {ε' ρ' η : ℝ}
  {qc : κ → ℂ} {t₀ : κ → ℝ} {a : κ → ℝ × ℝ} {ρ v : ℝ}

/-- **The picture is shown inside the cube** between the margins. -/
theorem flatScreen_mem {ε : ℝ} (hε : 0 < 1 - 2 * ε) (hεl : ε ≤ 1 / (4 * l.length))
    (hρ' : 0 < ρ') (hε'₀ : 0 < ε') (hε' : ε' ≤ 1 / 4)
    (hq : Pairwise fun i j => 3 * ρ' ≤ |(q i).re - (q j).re|) (hqim : ∀ i, |(q i).im| ≤ 1 / 4)
    (hcol : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |Coordinates.columnDepth qc t₀ a ρ v t x| ≤ 1 / 4 ∧
      (t ∉ Icc (2 * ε') (1 - 2 * ε') → Coordinates.columnDepth qc t₀ a ρ v t x = 0))
    (hnear : ∀ x, |(flatScreen n ε q m ε' ρ' η qc t₀ a ρ v x).2.1 - x.2.1| < 1 / 10)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ straightSupport hr S) (hpt : p.2.2 ∈ Icc (0 : ℝ) 1) :
    let z := flatScreen n ε q m ε' ρ' η qc t₀ a ρ v (screen n ε (M p))
    z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2.1 ∈ Ioo (0 : ℝ) 1 ∧
      (p.2.2 ∈ Ioo ε (1 - ε) → z.2.2 ∈ Ioo (0 : ℝ) 1) := by
  intro z
  set x := screen n ε (M p) with hx
  have hhex := h.mem_hexagon p hp
  obtain ⟨-, hY₀, hY₁⟩ := Coordinates.screen_mem (ε := ε) hhex
  have him := Coordinates.abs_im_straightPos_lt hhex
  have hd : z.1 = x.1 +
      Coordinates.seamBump ε' (screenTime ε x) *
        Coordinates.plateauSum q (fun i => (q i).im) ρ' (Coordinates.screenPage n x).re +
      Coordinates.columnDepth qc t₀ a ρ v (screenTime ε x)
        (Coordinates.screenPage n (Coordinates.seamScreen n ε q m ε' ρ' η x)).re := by
    simp only [z, ← hx, flatScreen, Coordinates.columnScreen]
    show (Coordinates.seamScreen n ε q m ε' ρ' η x).1 + _ = _
    simp only [Coordinates.seamScreen, Coordinates.seamShift, Coordinates.screenPage,
      screenTime, one_mul]
    ring_nf
  have hsum : ∀ y : ℝ, |Coordinates.plateauSum q (fun i => (q i).im) ρ' y| ≤ 1 / 4 := fun y => by
    by_cases hy : ∀ i, 2 * ρ' ≤ |y - (q i).re|
    · rw [show Coordinates.plateauSum q (fun i => (q i).im) ρ' y = 0 from
        Finset.sum_eq_zero fun i _ => by rw [Coordinates.plateau_eq_zero hρ' (hy i), mul_zero]]
      norm_num
    · by_cases hne : ∃ i, Coordinates.plateau ρ' (y - (q i).re) ≠ 0
      · obtain ⟨i, hi⟩ := hne
        have hone : ∀ j, j ≠ i → Coordinates.plateau ρ' (y - (q j).re) = 0 := fun j hj => by
          by_contra hj'
          have hsmall : ∀ k, Coordinates.plateau ρ' (y - (q k).re) ≠ 0 →
              |y - (q k).re| < 3 / 2 * ρ' := fun k hk => by
            by_contra hk'
            refine hk (Real.smoothTransition.zero_of_nonpos ?_)
            have h2 : (3 / 2 : ℝ) ≤ |(y - (q k).re) / ρ'| := by
              rw [abs_div, abs_of_pos hρ', le_div_iff₀ hρ']
              exact not_lt.1 hk'
            nlinarith [sq_abs ((y - (q k).re) / ρ')]
          have h3 : 3 * ρ' ≤ |(q j).re - (q i).re| := hq hj
          linarith [hsmall i hi, hsmall j hj', abs_sub_le (q j).re y (q i).re,
            abs_sub_comm y (q j).re]
        rw [Coordinates.plateauSum, Finset.sum_eq_single i
          (fun j _ hj => by rw [hone j hj, mul_zero]) fun hi' => absurd (Finset.mem_univ i) hi',
          abs_mul, Coordinates.plateau, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
          (hqim i)
      · push Not at hne
        rw [show Coordinates.plateauSum q (fun i => (q i).im) ρ' y = 0 from
          Finset.sum_eq_zero fun i _ => by rw [hne i, mul_zero]]
        norm_num
  have hX : x.1 = 1 / 2 - (straightPos n (straightPoint (M p))).im := by simp [x, screen, slant]
  obtain ⟨him₀, him₁⟩ := abs_lt.1 him
  refine ⟨?_, ?_, fun ht => ?_⟩
  · rw [hd, hX]
    have htI : screenTime ε x ∈ Icc (0 : ℝ) 1 := by
      rw [hx, Coordinates.screenTime_screen n hε.ne']
      simpa using (h.time_mem (ε := 0) (by positivity) hp).1 (by simpa using hpt)
    obtain ⟨hc, hc0⟩ := hcol (screenTime ε x) htI
      (Coordinates.screenPage n (Coordinates.seamScreen n ε q m ε' ρ' η x)).re
    by_cases ht : screenTime ε x ∈ Icc (2 * ε') (1 - 2 * ε')
    · rw [Coordinates.seamBump_eq_zero hε'₀ hε' ht]
      obtain ⟨c₀, c₁⟩ := abs_le.1 hc
      constructor <;> linarith
    · rw [hc0 ht]
      obtain ⟨b₀, b₁⟩ := Coordinates.seamBump_mem ε' (screenTime ε x)
      have hb := hsum (Coordinates.screenPage n x).re
      obtain ⟨c₀, c₁⟩ := abs_le.1 hb
      constructor <;> nlinarith
  · obtain ⟨n₀, n₁⟩ := abs_lt.1 (hnear x)
    constructor <;> linarith
  · obtain ⟨t₀', t₁'⟩ := (h.time_mem hεl hp).2 ht
    show (screen n ε (M p)).2.2 ∈ Ioo (0 : ℝ) 1
    simp only [screen]
    rw [mem_Ioo, lt_div_iff₀ hε, div_lt_one hε]
    constructor <;> linarith

end Flat

end IsMoved

variable {L w : List (Fin (n - 1) × Bool)}

/-- **The isotopy of the book reads the map in the box**: the open book, the moves in the windows,
the slant, the flattening and the columns. -/
theorem IsMoved.exists_bookScreen {hr : Schedule (Stages.excursion L ++ w) T l}
    {μ : Fin l.length → Fin 4 → ℝ} (hl : 0 < l.length)
    {e : Fin l.length → ℝ × ℝ} {δ : Fin l.length → ℝ}
    {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hS : ∀ k, IsStraightening (e k) (δ k) (S k))
    {X : Type*} [TopologicalSpace X] {Q : C(page n × Icc (0 : ℝ) 1, X)}
    (hQ : ∀ x : page n, Q (x, 1) = Q (pageMonodromy (Stages.excursion L ++ w) x, 0))
    {r : ℕ} {g : Fin r → Fin n} {lk : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    (hlk : Braid.IsClosedBraidFrom w g lk)
    {B : Fin l.length → Coordinates.SpiderMove} (hB : ∀ k, IsWindowMove hr k (μ k) (B k))
    (hsub : ∀ k, windowPart hr S k ⊆ windowRoom hr k (1 / 10))
    (hmaps : ∀ k, ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ windowPart hr S k,
      (B k).apply r p ∈ windowRoom hr k (1 / 20) ∨ p ∈ (B k).still)
    {M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hM : IsMoved hr S B M)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → ℂ) (m : ι → ℝ) {ε' ρ' : ℝ} (hρ' : 0 < ρ')
    (hε'₀ : 0 < ε') (hε' : ε' ≤ 1 / 4)
    (hslot : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (2 * ε') (1 - 2 * ε') ∨ ∀ i, 2 * ρ' ≤
      |(slant (straightPos n (centres (Stages.excursion L ++ w) (hr.time t) k))).re - (q i).re|)
    (qc : κ → ℂ) (t₀ : κ → ℝ) (a : κ → ℝ × ℝ) (ρ : ℝ) {v : ℝ} (hv₀ : 0 < v) (hv : v < 1 / 4) :
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsSupportedFamily univ Φ ∧
      (∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
        Φ 1 (linkStrand lk i s + (0, 0, u)) = Φ 1 (linkStrand lk i s) + (0, 0, u)) ∧
      (∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ 1 (spot n (Braid.strand w k (w.length * t)) t) = spot n (Coordinates.columnShift qc t₀ a
          ρ v 1 t (slant (straightPos n (centres (Stages.excursion L ++ w) (hr.time t) k)))) t) ∧
      (∀ p ∈ straightSupport hr S, ∀ᶠ x in 𝓝 p, Φ 1 (bookSpot L w hr.time x) =
        spot n (flatPage q m ε' ρ' η qc t₀ a ρ v (M x).2.2
          (slant (straightPos n (straightPoint (M x))))) (M x).2.2) ∧
      ∀ {ε : ℝ}, ε ≤ 1 / (4 * l.length) → 0 < 1 - 2 * ε → ∀ {τ : ℝ → ℝ} {b : ℝ}, 0 < b →
        (∀ h ∈ Ioo (-b) (1 + b), τ h = 1 - ε - (1 - 2 * ε) * h) →
        ∀ p ∈ straightSupport hr S, p.2.2 ∈ Icc ε (1 - ε) → ∀ᶠ x in 𝓝 p,
          Φ 1 (bookSpot L w hr.time x) = boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ
            (flatScreen n ε q m ε' ρ' η qc t₀ a ρ v (screen n ε (M x))) := by
  obtain ⟨-, -, ε₀, hε₀, h₀, h₁⟩ := time_ends hr
  have hP := straightSupport_mem hr hS hQ hl
  obtain ⟨η₀, hη₀, hiso⟩ := Coordinates.exists_bookIsotopy
    (Stages.contDiff_staircase _ _) hε₀ h₀ h₁ (isCompact_straightSupport hr hS)
    (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2) hlk
    (R := fun k => windowRoom hr k (1 / 10)) (O := fun k => windowRoom hr k (1 / 20))
    (W := fun _ => univ) (V := fun k => (B k).still) (K := windowPart hr S)
    (f := fun k => (B k).apply) (pairwise_disjoint_windowRoom hr (by norm_num))
    (fun k => isOpen_windowRoom hr k _) (fun k => windowRoom_subset_upright hr le_rfl)
    (fun k => isOpen_windowRoom hr k _) (fun k => windowRoom_mono hr k (by norm_num))
    (fun k p hp => (windowRoom_mem_straightDomain hr (by norm_num) hp).2)
    (fun k => isCompact_windowPart hr hS k) hsub (fun k => inter_subset_left)
    (fun _ => isOpen_univ) (fun _ => subset_univ _) (fun k => (B k).isOpen_still)
    (fun k => (B k).contDiff_apply.contDiffOn) (fun k p _ => (B k).apply_zero p)
    (fun k s p hp => Coordinates.SpiderMove.apply_of_still (hB k).toIsFit hp.1 s)
    (fun k s hs => (Coordinates.SpiderMove.apply_injective (hB k).toIsFit hs).injOn)
    (fun k s hs p _ => Coordinates.SpiderMove.bijective_fderiv_apply (hB k).toIsFit hs p) hmaps
    q m hρ' hε'₀ hε' hslot qc t₀ a ρ hv₀ hv
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨Φ, hΦ, hvert, hstrand, hin, hout⟩ := hiso η hη
  have hgerm : ∀ p ∈ straightSupport hr S, ∀ᶠ x in 𝓝 p, Φ 1 (bookSpot L w hr.time x) =
      spot n (flatPage q m ε' ρ' η qc t₀ a ρ v (M x).2.2
        (slant (straightPos n (straightPoint (M x))))) (M x).2.2 := fun p hp => by
    by_cases hk : ∃ k, p ∈ windowPart hr S k
    · obtain ⟨k, hk⟩ := hk
      filter_upwards [hin k p hk, hM.eventually_move k p hk] with x hx hMx
      rw [hMx]
      exact hx
    · filter_upwards [hout p hp fun k hk' => hk ⟨k, mem_windowPart hr le_rfl hp hk'⟩,
        hM.eventually_rest p hp fun k hk' => hk ⟨k, hk'⟩] with x hx hMx
      rw [hMx]
      exact hx
  refine ⟨Φ, hΦ, hvert, hstrand, hgerm, fun {ε} hεl hε {τ} {b} hb hτ p hp hpt => ?_⟩
  have hH : (screen n ε (M p)).2.2 ∈ Ioo (-b) (1 + b) := by
    obtain ⟨a₀, a₁⟩ := (hM.time_mem hεl hp).1 hpt
    have h0 : 0 ≤ (1 - ε - (M p).2.2) / (1 - 2 * ε) := div_nonneg (by linarith) hε.le
    have h1 : (1 - ε - (M p).2.2) / (1 - 2 * ε) ≤ 1 := (div_le_one hε).2 (by linarith)
    simp only [screen, mem_Ioo]
    constructor <;> linarith
  have hc : Continuous fun x => (screen n ε (M x)).2.2 :=
    continuous_snd.snd.comp ((Coordinates.contDiff_screen n ε).continuous.comp
      hM.contDiff.continuous)
  filter_upwards [hgerm p hp, hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hH)] with x hx hxH
  rw [hx, Coordinates.boxMap_flatScreen_screen n q m ε' ρ' η qc t₀ a ρ v hε.ne'
    ((hτ _ hxH).trans (Coordinates.screenTime_screen n hε.ne' (M x)))]

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
