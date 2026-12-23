/-
The faces of a cut sheet with the figures in the caps.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFrames
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheetPart
import Canon.Lemmas.DefectTQFT.FRS.Net.LineFaces
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The faces with the figures in the caps

The cap of a cut continued to the edge of the band is a plane, and less the line on which its exit
runs it still is one: a plane slit along a half line.  So if the faces of a decomposition are planes
and it holds the edges of the band, then with the figures in the caps in the place of what it has in
the band its faces are planes in the cut sheet.

## Main results

* `DefectTQFT.FRS.nonempty_homeomorph_slit`: a plane slit along a half line is a plane.
* `DefectTQFT.FRS.CircleCut.exists_wideCapPlane`: the continued cap is a plane.
* `DefectTQFT.FRS.CircleCut.faces_capNet`: the faces.
-/

open CategoryTheory Set Filter Real
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-- A plane slit along a half line of the real axis is a plane. -/
theorem nonempty_homeomorph_slit (c : ℝ) :
    Nonempty ({z : ℂ | z + c ∈ Complex.slitPlane} ≃ₜ ℝ × ℝ) := by
  let strip : {z : ℂ | z.im ∈ Ioo (-π) π} ≃ₜ ℝ × ℝ :=
    { toFun := fun z => ((z : ℂ).re, tan ((z : ℂ).im / 2))
      invFun := fun q => ⟨⟨q.1, 2 * arctan q.2⟩,
        show 2 * arctan q.2 ∈ Ioo (-π) π from
          ⟨by linarith [neg_pi_div_two_lt_arctan q.2], by linarith [arctan_lt_pi_div_two q.2]⟩⟩
      left_inv := fun z => by
        obtain ⟨z, h1, h2⟩ := z
        refine Subtype.ext (Complex.ext rfl ?_)
        show 2 * arctan (tan (z.im / 2)) = z.im
        rw [arctan_tan (by linarith) (by linarith)]
        ring
      right_inv := fun q => Prod.ext rfl (by
        show tan (2 * arctan q.2 / 2) = q.2
        rw [mul_div_cancel_left₀ _ two_ne_zero, tan_arctan])
      continuous_toFun := (Complex.continuous_re.comp continuous_subtype_val).prodMk
        (continuousOn_tan_Ioo.comp_continuous
          ((Complex.continuous_im.comp continuous_subtype_val).div_const 2)
          fun z => ⟨by linarith [z.2.1], by linarith [z.2.2]⟩)
      continuous_invFun := (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_fst.prodMk (continuous_const.mul
          (continuous_arctan.comp continuous_snd)))).subtype_mk _ }
  exact ⟨((((Homeomorph.addRight (c : ℂ)).image _).trans (Homeomorph.setCongr (by
    ext z
    simp
    rfl))).trans Complex.expOpenPartialHomeomorph.toHomeomorphSourceTarget.symm).trans strip⟩

/-- The height, signed by the side, of the point of a continued cap over a point of the plane. -/
def wideHeight (r : ℝ) (z : ℂ) : ℝ :=
  (1 - r / 2 * Complex.normSq z) / (1 + Complex.normSq z)

/-- The point of the sphere over a point of the plane, the plane covering what is above the height
`-r / 2` on a side. -/
def widePoint (r : ℝ) (b : Bool) (z : ℂ) : ℝ × ℝ × ℝ :=
  (side b * (z.re * √((wideHeight r z + r / 2) * (1 + wideHeight r z))),
    z.im * √((wideHeight r z + r / 2) * (1 + wideHeight r z)), side b * wideHeight r z)

/-- The point of the plane under a point of a continued cap. -/
def wideCoord (r : ℝ) (b : Bool) (p : ℝ × ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm
    (side b * p.1 / √((side b * p.2.2 + r / 2) * (1 + side b * p.2.2)),
      p.2.1 / √((side b * p.2.2 + r / 2) * (1 + side b * p.2.2)))

variable {r : ℝ}

theorem wideHeight_mem (hr : 0 < r) (hr2 : r < 2) (z : ℂ) :
    wideHeight r z ∈ Ioc (-(r / 2)) 1 ∧
      0 < (wideHeight r z + r / 2) * (1 + wideHeight r z) := by
  have hn := Complex.normSq_nonneg z
  have h1 : 0 < wideHeight r z + r / 2 := by
    rw [wideHeight, div_add' _ _ _ (by positivity : 1 + Complex.normSq z ≠ 0)]
    exact div_pos (by linarith) (by positivity)
  have h2 : wideHeight r z ≤ 1 := by
    rw [wideHeight, div_le_one (by positivity)]
    nlinarith
  exact ⟨⟨by linarith, h2⟩, mul_pos h1 (by linarith)⟩

theorem wideHeight_le_iff {H : ℝ} (hH : 0 < H + r / 2) (z : ℂ) :
    wideHeight r z ≤ H ↔ (1 - H) / (H + r / 2) ≤ Complex.normSq z := by
  have hn := Complex.normSq_nonneg z
  rw [wideHeight, div_le_iff₀ (by positivity), div_le_iff₀ hH]
  constructor <;> intro h <;> linarith

theorem widePoint_mem (hr : 0 < r) (hr2 : r < 2) (b : Bool) (z : ℂ) :
    widePoint r b z ∈ sphereCap (r / 2) b := by
  obtain ⟨⟨h1, -⟩, h3⟩ := wideHeight_mem hr hr2 z
  have hs := side_mul_self b
  refine ⟨?_, ?_⟩
  · show (side b * _) ^ 2 + (_ * _) ^ 2 + (side b * _) ^ 2 = 1
    have hq := sq_sqrt h3.le
    have hh : wideHeight r z * (1 + Complex.normSq z) = 1 - r / 2 * Complex.normSq z :=
      div_mul_cancel₀ _ (by positivity [Complex.normSq_nonneg z])
    rw [Complex.normSq_apply] at hh
    linear_combination
      (z.re ^ 2 * √((wideHeight r z + r / 2) * (1 + wideHeight r z)) ^ 2 +
        wideHeight r z ^ 2) * hs + (z.re ^ 2 + z.im ^ 2) * hq + (1 + wideHeight r z) * hh
  · show -(r / 2) < side b * (side b * _)
    rwa [← mul_assoc, hs, one_mul]

theorem wideCoord_widePoint (hr : 0 < r) (hr2 : r < 2) (b : Bool) (z : ℂ) :
    wideCoord r b (widePoint r b z) = z := by
  have h := (sqrt_pos.2 (wideHeight_mem hr hr2 z).2).ne'
  have hs := side_mul_self b
  have e : ∀ a : ℝ, side b * (side b * a) = a := fun a => by rw [← mul_assoc, hs, one_mul]
  simp only [wideCoord, widePoint, e, mul_div_cancel_right₀ _ h]
  exact Complex.ext (by simp) (by simp)

theorem widePoint_wideCoord (hr2 : r < 2) {b : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ sphereCap (r / 2) b) : widePoint r b (wideCoord r b p) = p := by
  obtain ⟨hS, hh⟩ := hp
  have hS' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hS
  have hs := side_mul_self b
  set h := side b * p.2.2 with hdef
  have hpos : 0 < (h + r / 2) * (1 + h) := mul_pos (by linarith) (by linarith)
  have hq := sq_sqrt hpos.le
  have hn : Complex.normSq (wideCoord r b p) = (1 - h) / (h + r / 2) := by
    have e : (side b * p.1) ^ 2 + p.2.1 ^ 2 = (1 - h) * (1 + h) := by
      rw [hdef]
      linear_combination hS' + (p.1 ^ 2 + p.2.2 ^ 2) * hs
    have e' : Complex.normSq (wideCoord r b p) =
        ((side b * p.1) ^ 2 + p.2.1 ^ 2) / √((h + r / 2) * (1 + h)) ^ 2 := by
      rw [Complex.normSq_apply, wideCoord, ← hdef]
      simp
      ring
    rw [e', hq, e, mul_div_mul_right _ _ (by linarith : 1 + h ≠ 0)]
  have hw : wideHeight r (wideCoord r b p) = h := by
    rw [wideHeight, div_eq_iff (by positivity [Complex.normSq_nonneg (wideCoord r b p)]), hn]
    linear_combination -(div_mul_cancel₀ (1 - h) (by linarith : h + r / 2 ≠ 0))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [widePoint, hw]
    simp [wideCoord, ← hdef, div_mul_cancel₀ _ (sqrt_pos.2 hpos).ne', ← mul_assoc, hs]
  · simp only [widePoint, hw]
    simp [wideCoord, ← hdef, div_mul_cancel₀ _ (sqrt_pos.2 hpos).ne']
  · simp only [widePoint, hw, hdef, ← mul_assoc, hs, one_mul]

theorem continuous_widePoint (r : ℝ) (b : Bool) : Continuous (widePoint r b) := by
  have h : Continuous (wideHeight r) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_normSq)).div
      (continuous_const.add Complex.continuous_normSq) fun z => by
        positivity [Complex.normSq_nonneg z]
  have hq : Continuous fun z => √((wideHeight r z + r / 2) * (1 + wideHeight r z)) :=
    ((h.add continuous_const).mul (continuous_const.add h)).sqrt
  exact (continuous_const.mul (Complex.continuous_re.mul hq)).prodMk
    ((Complex.continuous_im.mul hq).prodMk (continuous_const.mul h))

theorem continuousOn_wideCoord (hr2 : r < 2) (b : Bool) :
    ContinuousOn (wideCoord r b) (sphereCap (r / 2) b) := by
  have hd : ∀ p ∈ sphereCap (r / 2) b,
      √((side b * p.2.2 + r / 2) * (1 + side b * p.2.2)) ≠ 0 := fun p hp =>
    (sqrt_pos.2 (mul_pos (by linarith [hp.2]) (by linarith [hp.2]))).ne'
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    ((((continuous_const.mul continuous_fst).continuousOn).div
      (by fun_prop) hd).prodMk (continuous_snd.fst.continuousOn.div (by fun_prop) hd))

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε l : ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

/-- The open band is open. -/
theorem IsCircleCollar.isOpen_openBand (hf : IsCircleCollar X f ε) (hr : 0 < r)
    (hr3 : r * 3 < 2 * ε) : IsOpen (bandMap f r '' {q | |q.2| < 1}) := by
  have hd : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (bandMap f r) {q | |q.2| < 1} :=
    fun q => hf.isLocalDiffeomorphAt_bandMap hr
      (mul_abs_lt hr hr3 (q.2.le.trans (by norm_num)))
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [← hd.isLocalHomeomorphOn.map_nhds_eq hq]
  exact image_mem_map ((isOpen_lt (continuous_abs.comp continuous_snd)
    continuous_const).mem_nhds hq)

/-- The band is its open part and its two edges. -/
theorem IsCircleCollar.mem_openBand_or_edge {x : X.carrier} (hx : x ∈ bandSet f r 1) :
    x ∈ bandMap f r '' {q | |q.2| < 1} ∨ ∃ q : ℝ × ℝ, |q.2| = 1 ∧ bandMap f r q = x := by
  obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hx
  rcases hq.lt_or_eq with h | h
  exacts [Or.inl ⟨q, h, rfl⟩, Or.inr ⟨q, h, rfl⟩]

/-- The edges are outside the open band. -/
theorem IsCircleCollar.edge_notMem_openBand (hf : IsCircleCollar X f ε) (hr : 0 < r)
    (hr3 : r * 3 < 2 * ε) {q : ℝ × ℝ} (hq : |q.2| = 1) :
    bandMap f r q ∉ bandMap f r '' {q | |q.2| < 1} := by
  rintro ⟨q', hq', e⟩
  have hq'1 : |q'.2| < 1 := hq'
  have h := ((hf.bandMap_eq_iff hr (mul_abs_lt hr hr3 (by linarith))
    (mul_abs_lt hr hr3 (by linarith))).1 e).1
  rw [h] at hq'1
  exact hq'1.ne hq

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ φ')

/-- **The continued cap is a plane.** -/
theorem exists_wideCapPlane (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (b : Bool) : IsOpen (Y.cap b '' sphereCap (r / 2) b) ∧
      ∃ e : ℂ ≃ₜ ↥(Y.cap b '' sphereCap (r / 2) b),
        ∀ z, (e z : Y.sheet.carrier) = Y.cap b (widePoint r b z) := by
  have hr2 : r < 2 := by linarith [hf.width.2]
  have hsub : sphereCap (r / 2) b ⊆ sphereCap ε b := fun p hp =>
    ⟨hp.1, by linarith [hp.2]⟩
  set O : Set S2 := spacePoint ⁻¹' sphereCap (r / 2) b with hO
  have hOo : IsOpen O := by
    have : O = spacePoint ⁻¹' {p | -(r / 2) < side b * p.2.2} :=
      Set.ext fun x => ⟨fun h => h.2, fun h => ⟨sqLength_spacePoint x, h⟩⟩
    exact this ▸ (isOpen_lt continuous_const (by fun_prop)).preimage
      contMDiff_spacePoint.continuous
  have : Nonempty S2 := ⟨ofSpace (0, 0, 1)⟩
  obtain ⟨χ, hsrc, htgt, hχ, -, -⟩ := DefectTQFT.exists_openPartialHomeomorph_of_injOn
    (f := Y.cap b ∘ spacePoint) hOo
    (fun x hx => by
      have h := Y.isLocalDiffeomorphAt_cap b (hsub hx)
      rwa [ofSpace_spacePoint] at h)
    (fun x hx y hy e => by
      rw [← ofSpace_spacePoint x, ← ofSpace_spacePoint y,
        (Y.cap_injective b b _ _ (hsub hx) (hsub hy) e).2])
  have himg : Y.cap b ∘ spacePoint '' O = Y.cap b '' sphereCap (r / 2) b := by
    rw [image_comp, image_preimage_eq_of_subset]
    exact fun p hp => ⟨ofSpace p, spacePoint_ofSpace hp.1⟩
  let h : ℂ ≃ₜ O :=
    { toFun := fun z => ⟨ofSpace (widePoint r b z), by
        rw [hO, mem_preimage, spacePoint_ofSpace (widePoint_mem hr hr2 b z).1]
        exact widePoint_mem hr hr2 b z⟩
      invFun := fun x => wideCoord r b (spacePoint x)
      left_inv := fun z => by
        simp only [spacePoint_ofSpace (widePoint_mem hr hr2 b z).1]
        exact wideCoord_widePoint hr hr2 b z
      right_inv := fun x => Subtype.ext (by
        simp only [widePoint_wideCoord hr2 x.2, ofSpace_spacePoint])
      continuous_toFun := (continuous_iff_continuousAt.2 fun z => by
        have hs : sqLength (widePoint r b z) = 1 := (widePoint_mem hr hr2 b z).1
        exact (contMDiffAt_ofSpace (hs.symm ▸ one_pos)).continuousAt.comp
          (continuous_widePoint r b).continuousAt).subtype_mk fun z => by
            rw [hO, mem_preimage, spacePoint_ofSpace (widePoint_mem hr hr2 b z).1]
            exact widePoint_mem hr hr2 b z
      continuous_invFun := (continuousOn_wideCoord hr2 b).comp_continuous
        (contMDiff_spacePoint.continuous.comp continuous_subtype_val) fun x => x.2 }
  refine ⟨himg ▸ htgt ▸ χ.open_target, (h.trans ((Homeomorph.setCongr hsrc.symm).trans
    χ.toHomeomorphSourceTarget)).trans (Homeomorph.setCongr (htgt.trans himg)), fun z => ?_⟩
  show χ (ofSpace (widePoint r b z)) = _
  rw [hχ]
  exact congrArg (Y.cap b) (spacePoint_ofSpace (widePoint_mem hr hr2 b z).1)

/-- A meridian parameter, signed by the side, runs from the edge to the exit. -/
theorem mem_meridianDomain_iff (b : Bool) {s H : ℝ} (hH : -(r / 2) ≤ H) :
    s ∈ uIcc (-side b * (r / 2)) (side b * H) ↔ side b * s ∈ Icc (-(r / 2)) H := by
  cases b
  · rw [uIcc_of_ge (by simp [side]; linarith)]
    simp [side]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [uIcc_of_le (by simp [side]; linarith)]
    simp [side]

/-- Where the exit meets the loop. -/
theorem exitHeight_mem (hl : 0 < l) (hl' : l ≤ 1 / 32) :
    √(1 - (5 * l) ^ 2) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨sqrt_pos.2 (by nlinarith), (sqrt_lt' one_pos).2 ?_⟩
  nlinarith

theorem abs_le_one_of_side_mul {b : Bool} {s a H : ℝ} (hs : side b * s ∈ Icc (-a) H)
    (ha : a ≤ 1) (hH : H ≤ 1) : |s| ≤ 1 := by
  rw [← abs_side_mul b, abs_le]
  exact ⟨by linarith [hs.1], hs.2.trans hH⟩

theorem meridianPoint_mem (hr3 : r * 3 < 2 * ε) (hε : 0 < ε) (hε1 : ε < 1) {b : Bool} {s H : ℝ}
    (hH : H ≤ 1) (hs : side b * s ∈ Icc (-(r / 2)) H) :
    annulusPoint (capAngle b) s ∈ sphereCap ε b :=
  ⟨annulusPoint_mem_roundSphere (abs_le_one_of_side_mul hs (by linarith) hH),
    show -ε < side b * s by linarith [hs.1]⟩

/-- The line of the exit in the plane of a continued cap. -/
theorem widePlane_meridian_iff (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hl : 0 < l) (hl' : l ≤ 1 / 32) (b : Bool) (z : ℂ) :
    Y.cap b (widePoint r b z) ∈
        Y.meridian b '' uIcc (-side b * (r / 2)) (side b * √(1 - (5 * l) ^ 2)) ↔
      z + ((√((1 - √(1 - (5 * l) ^ 2)) / (√(1 - (5 * l) ^ 2) + r / 2)) : ℝ) : ℂ) ∉
        Complex.slitPlane := by
  obtain ⟨hε, hε1⟩ := hf.width
  obtain ⟨hH0, hH1⟩ := exitHeight_mem hl hl'
  set H := √(1 - (5 * l) ^ 2)
  have hr2 : r < 2 := by linarith
  have hn0 : 0 ≤ (1 - H) / (H + r / 2) := div_nonneg (by linarith) (by linarith)
  obtain ⟨⟨hw1, hw2⟩, hw3⟩ := wideHeight_mem hr hr2 z
  have hρ := sqrt_pos.2 hw3
  have hs := side_mul_self b
  have hcs : cos (capAngle b) = -side b ∧ sin (capAngle b) = 0 := by
    cases b <;> simp [capAngle, side]
  have hp := widePoint_mem hr hr2 b z
  have hp' : widePoint r b z ∈ sphereCap ε b := ⟨hp.1, by linarith [hp.2]⟩
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero,
    not_or, not_lt, not_not]
  constructor
  · rintro ⟨s, hs', e⟩
    rw [mem_meridianDomain_iff b (by linarith)] at hs'
    have e' := (Y.cap_injective b b _ _ (meridianPoint_mem hr3 hε hε1 hH1.le hs') hp' e).2
    simp only [annulusPoint, widePoint, Prod.mk.injEq, hcs.1, hcs.2, mul_zero] at e'
    obtain ⟨e1, e2, e3⟩ := e'
    have him : z.im = 0 := (mul_eq_zero.1 e2.symm).resolve_right hρ.ne'
    have hh : wideHeight r z = side b * s := by rw [e3, ← mul_assoc, hs, one_mul]
    have hre : z.re * √((wideHeight r z + r / 2) * (1 + wideHeight r z)) = -√(1 - s ^ 2) := by
      linear_combination (-side b) * e1 +
        (-(z.re * √((wideHeight r z + r / 2) * (1 + wideHeight r z))) - √(1 - s ^ 2)) * hs
    have hre0 : z.re ≤ 0 := nonpos_of_mul_nonpos_left
      (hre.trans_le (neg_nonpos.2 (sqrt_nonneg _))) hρ
    have hn := (wideHeight_le_iff (r := r) (H := H) (by linarith) z).1 (hh ▸ hs'.2)
    rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
    refine ⟨?_, him⟩
    have := sqrt_le_sqrt hn
    rw [← neg_mul_neg z.re z.re, sqrt_mul_self (neg_nonneg.2 hre0)] at this
    linarith
  · rintro ⟨hre, him⟩
    have hre0 : z.re ≤ 0 := by linarith [sqrt_nonneg ((1 - H) / (H + r / 2))]
    have hle : wideHeight r z ≤ H := by
      refine (wideHeight_le_iff (r := r) (H := H) (by linarith) z).2 ?_
      rw [Complex.normSq_apply, him, mul_zero, add_zero]
      nlinarith [sq_sqrt hn0, sqrt_nonneg ((1 - H) / (H + r / 2))]
    refine ⟨side b * wideHeight r z, (mem_meridianDomain_iff b (by linarith)).2 ?_,
      congrArg (Y.cap b) ?_⟩
    · rw [← mul_assoc, hs, one_mul]
      exact ⟨hw1.le, hle⟩
    · have hsq : √(1 - (side b * wideHeight r z) ^ 2) =
          -z.re * √((wideHeight r z + r / 2) * (1 + wideHeight r z)) := by
        rw [sqrt_eq_iff_eq_sq (by rw [mul_pow, pow_two (side b), hs, one_mul]; nlinarith)
          (mul_nonneg (neg_nonneg.2 hre0) hρ.le)]
        have e : (side b * (z.re * √((wideHeight r z + r / 2) * (1 + wideHeight r z)))) ^ 2 +
            (z.im * √((wideHeight r z + r / 2) * (1 + wideHeight r z))) ^ 2 +
            (side b * wideHeight r z) ^ 2 = 1 := hp.1
        rw [him] at e
        linear_combination -e +
          (z.re ^ 2 * √((wideHeight r z + r / 2) * (1 + wideHeight r z)) ^ 2) * hs
      simp only [annulusPoint, widePoint, hcs.1, hcs.2, hsq, mul_zero, him,
        zero_mul, Prod.mk.injEq, and_true]
      ring

/-- The rest beside the band and the continued caps are apart. -/
theorem mem_openBand_of_rest_mem (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {b : Bool} {x : X.carrier} (hx : x ∉ f '' equator)
    (h : Y.rest x ∈ Y.cap b '' sphereCap (r / 2) b) :
    x ∈ bandMap f r '' {q | |q.2| < 1} := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨h1, rfl⟩ := (Y.overlap x hx b p ⟨hp.1, by linarith [hp.2]⟩).1 e.symm
  have hz : |p.2.2| < r / 2 := by
    rw [← abs_side_mul b, abs_lt]
    exact ⟨hp.2, h1.trans (half_pos hr)⟩
  obtain ⟨θ, hθ⟩ := exists_annulusPoint_eq hp.1 (hz.trans (by linarith [hf.width.2]))
  refine ⟨(θ, p.2.2 / (r / 2)), show |p.2.2 / (r / 2)| < 1 by
    rw [abs_div, abs_of_pos (half_pos hr), div_lt_one (half_pos hr)]; exact hz, congrArg f ?_⟩
  show annulusPoint θ (r / 2 * (p.2.2 / (r / 2))) = p
  rwa [mul_div_cancel₀ _ (half_pos hr).ne']

/-- The cut sheet is the continued caps and the rest outside the open band. -/
theorem mem_wideCap_or_rest (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (y : Y.sheet.carrier) : (∃ b, y ∈ Y.cap b '' sphereCap (r / 2) b) ∨
      ∃ x, x ∉ bandMap f r '' {q | |q.2| < 1} ∧ x ∉ f '' equator ∧ Y.rest x = y := by
  obtain ⟨hε, hε1⟩ := hf.width
  rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
  · by_cases hB : x ∈ bandMap f r '' {q | |q.2| < 1}
    swap
    · exact Or.inr ⟨x, hB, hx, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hB
    have hq' : |q.2| < 1 := hq
    have hh : |r / 2 * q.2| < r / 2 := by
      rw [abs_mul, abs_of_pos (half_pos hr)]
      exact (mul_lt_iff_lt_one_right (half_pos hr)).2 hq'
    have hs0 : r / 2 * q.2 ≠ 0 := fun h0 => hx ⟨annulusPoint q.1 0, annulusPoint_zero_mem _,
      by rw [bandMap, h0]⟩
    refine Or.inl ⟨decide (r / 2 * q.2 < 0), annulusPoint q.1 (r / 2 * q.2), ⟨?_, ?_⟩, ?_⟩
    · exact annulusPoint_mem_roundSphere (hh.le.trans (by linarith))
    · show -(r / 2) < side _ * (r / 2 * q.2)
      exact (abs_lt.1 ((abs_side_mul _ _).trans_lt hh)).1
    · refine ((Y.overlap _ hx _ _ ⟨annulusPoint_mem_roundSphere (hh.le.trans (by linarith)),
        show -ε < side _ * (r / 2 * q.2) by
          linarith [(abs_lt.1 ((abs_side_mul (decide (r / 2 * q.2 < 0)) _).trans_lt hh)).1]⟩).2
        ⟨?_, rfl⟩).symm
      show side _ * (r / 2 * q.2) < 0
      rcases hs0.lt_or_gt with h | h
      · rw [decide_eq_true h]; simpa [side] using h
      · rw [decide_eq_false h.not_gt]; simpa [side] using h
  · by_cases hh : -(r / 2) < side b * p.2.2
    · exact Or.inl ⟨b, p, ⟨hp.1, hh⟩, rfl⟩
    have hmem : p ∈ equatorialAnnulus ε := by
      refine ⟨hp.1, ?_⟩
      rw [← abs_side_mul b, abs_lt]
      exact ⟨hp.2, by linarith⟩
    have heq : f p ∉ f '' equator := by
      rintro ⟨q, ⟨hq, hq0⟩, e⟩
      rw [hf.injOn ⟨hq, by rw [hq0, abs_zero]; exact hε⟩ hmem e] at hq0
      rw [hq0, mul_zero] at hh
      linarith
    refine Or.inr ⟨f p, ?_, heq, (Y.overlap _ heq b p hp).2 ⟨by linarith, rfl⟩⟩
    rintro ⟨q, hq, e⟩
    have hq' : |q.2| < 1 := hq
    rw [← hf.injOn (annulusPoint_mem (IsCircleCollar.abs_height_lt hr
      (IsCircleCollar.mul_abs_lt hr hr3 (by linarith))) hε1.le) hmem e] at hh
    refine hh (abs_lt.1 ((abs_side_mul b _).trans_lt ?_)).1
    show |r / 2 * q.2| < r / 2
    rw [abs_mul, abs_of_pos (half_pos hr)]
    exact (mul_lt_iff_lt_one_right (half_pos hr)).2 hq'

/-- The lines of the exits are in the continued caps and on the carried edges. -/
theorem meridian_mem (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε) (hl : 0 < l)
    (hl' : l ≤ 1 / 32) {b : Bool} {y : Y.sheet.carrier}
    (hy : y ∈ Y.meridian b '' uIcc (-side b * (r / 2)) (side b * √(1 - (5 * l) ^ 2))) :
    y ∈ Y.cap b '' sphereCap (r / 2) b ∨
      ∃ q : ℝ × ℝ, |q.2| = 1 ∧ Y.rest (bandMap f r q) = y := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨hH0, hH1⟩ := exitHeight_mem hl hl'
  rw [mem_meridianDomain_iff b (by linarith)] at hs
  obtain ⟨hε, hε1⟩ := hf.width
  rcases hs.1.lt_or_eq with h | h
  · exact Or.inl ⟨_, ⟨(meridianPoint_mem hr3 hε hε1 hH1.le hs).1, h⟩, rfl⟩
  · have habs : |s| = r / 2 := by
      rw [← abs_side_mul b, ← h, abs_neg, abs_of_pos (half_pos hr)]
    refine Or.inr ⟨(capAngle b, s / (r / 2)), ?_, ?_⟩
    · show |s / (r / 2)| = 1
      rw [abs_div, habs, abs_of_pos (half_pos hr), div_self (half_pos hr).ne']
    · rw [meridian_eq_rest Y hf (by linarith : side b * s < 0) (by linarith)]
      exact congrArg (fun t => Y.rest (f (annulusPoint (capAngle b) t)))
        (mul_div_cancel₀ _ (half_pos hr).ne')

/-- **The faces with the exits alone are plane.** -/
theorem faces_exitNet (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε) (hl : 0 < l)
    (hl' : l ≤ 1 / 32) {G : Set X.carrier} (hedge : ∀ q : ℝ × ℝ, |q.2| = 1 → bandMap f r q ∈ G)
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) :
    let G₁ := Y.rest '' (G \ bandMap f r '' {q | |q.2| < 1}) ∪
      ⋃ b, Y.meridian b '' uIcc (-side b * (r / 2)) (side b * √(1 - (5 * l) ^ 2))
    ∀ y ∉ G₁, Nonempty (connectedComponentIn G₁ᶜ y ≃ₜ ℝ × ℝ) := by
  intro G₁ y hy
  obtain ⟨hε, hε1⟩ := hf.width
  obtain ⟨hH0, hH1⟩ := exitHeight_mem hl hl'
  set B := bandMap f r '' {q | |q.2| < 1}
  set H := √(1 - (5 * l) ^ 2)
  set M : Bool → Set Y.sheet.carrier := fun b =>
    Y.meridian b '' uIcc (-side b * (r / 2)) (side b * H)
  set Ω : Bool → Set Y.sheet.carrier := fun b => Y.cap b '' sphereCap (r / 2) b
  set W : Set X.carrier := (bandSet f r 1)ᶜ
  have hBW : ∀ {x}, x ∈ B → x ∈ bandSet f r 1 := by
    rintro _ ⟨q, hq, rfl⟩
    exact bandMap_mem_bandSet f r (le_of_lt hq)
  have heqB : f '' equator ⊆ bandSet f r 1 := IsCircleCollar.equator_subset_bandSet zero_le_one
  have heqB' : f '' equator ⊆ B := fun x hx => by
    rcases IsCircleCollar.mem_openBand_or_edge (heqB hx) with h | ⟨q, hq, rfl⟩
    · exact h
    obtain ⟨p, ⟨hp, hp0⟩, e⟩ := hx
    have := hf.injOn ⟨hp, by rw [hp0, abs_zero]; exact hε⟩
      (annulusPoint_mem (IsCircleCollar.abs_height_lt hr
        (IsCircleCollar.mul_abs_lt hr hr3 (by rw [hq]; norm_num))) hε1.le) e
    rw [this] at hp0
    change r / 2 * q.2 = 0 at hp0
    rw [(mul_eq_zero.1 hp0).resolve_left (half_pos hr).ne', abs_zero] at hq
    exact absurd hq zero_ne_one
  have hWsrc : W ⊆ (Y.restPart hf).source := by
    rw [restPart_source]
    exact compl_subset_compl.2 heqB
  have hWo : IsOpen W := (hf.isCompact_bandSet hr (by linarith)).isClosed.isOpen_compl
  set U := Y.rest '' W
  have hUo : IsOpen U := by
    have := (Y.restPart hf).isOpen_image_of_subset_source hWo hWsrc
    rwa [coe_restPart] at this
  have hΩo : ∀ b, IsOpen (Ω b) := fun b => (Y.exists_wideCapPlane hf hr hr3 b).1
  have hΩΩ : ∀ {b c z}, z ∈ Ω b → z ∈ Ω c → b = c := by
    rintro b c _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    exact (Y.cap_injective c b q p ⟨hq.1, by linarith [hq.2]⟩ ⟨hp.1, by linarith [hp.2]⟩ e).1.symm
  have hΩrest : ∀ {b x}, x ∉ B → Y.rest x ∉ Ω b := fun {b x} hx h =>
    hx (Y.mem_openBand_of_rest_mem hf hr hr3 (fun he => hx (heqB' he)) h)
  have hΩU : ∀ b, Disjoint (Ω b) U := fun b => disjoint_left.2 fun z hz ⟨x, hx, e⟩ =>
    hΩrest (fun hB => hx (hBW hB)) (e ▸ hz)
  have hMG : ∀ {b z}, z ∈ M b → z ∈ Ω b ∨ z ∈ Y.rest '' (G \ B) := by
    intro b z hz
    rcases Y.meridian_mem hf hr hr3 hl hl' hz with h | ⟨q, hq, rfl⟩
    exacts [Or.inl h, Or.inr (mem_image_of_mem _ ⟨hedge q hq, hf.edge_notMem_openBand hr hr3 hq⟩)]
  have hcases : ∀ z ∉ G₁, (∃ b, z ∈ Ω b) ∨ z ∈ U := fun z hz => by
    rcases Y.mem_wideCap_or_rest hf hr hr3 z with h | ⟨x, hxB, -, rfl⟩
    · exact Or.inl h
    refine Or.inr (mem_image_of_mem _ fun hx => hz (Or.inl (mem_image_of_mem _ ⟨?_, hxB⟩)))
    obtain ⟨q, hq, rfl⟩ := (IsCircleCollar.mem_openBand_or_edge hx).resolve_left hxB
    exact hedge q hq
  set C' := connectedComponentIn G₁ᶜ y
  have hC : IsPreconnected C' := isPreconnected_connectedComponentIn
  rcases hcases y hy with ⟨b, hb⟩ | ⟨x, hxW, hxy⟩
  · -- the continued cap less the exit
    have hCΩ : C' ⊆ Ω b := by
      refine hC.subset_left_of_subset_union (hΩo b) ((hΩo (!b)).union hUo) ?_ (fun z hz => ?_)
        ⟨y, mem_connectedComponentIn hy, hb⟩
      · exact disjoint_union_right.2
          ⟨disjoint_left.2 fun z h h' => by simpa using hΩΩ h h', hΩU b⟩
      · rcases hcases z (connectedComponentIn_subset _ _ hz) with ⟨c, hc⟩ | h
        · rcases Bool.eq_or_eq_not c b with rfl | rfl
          exacts [Or.inl hc, Or.inr (Or.inl hc)]
        · exact Or.inr (Or.inr h)
    obtain ⟨e, he⟩ := (Y.exists_wideCapPlane hf hr hr3 b).2
    set c := √((1 - H) / (H + r / 2))
    set S : Set ℂ := {z | z + (c : ℂ) ∈ Complex.slitPlane}
    have hmer : ∀ z, (e z : Y.sheet.carrier) ∈ G₁ ↔ z ∉ S := fun z => by
      show _ ↔ z + (c : ℂ) ∉ Complex.slitPlane
      rw [← Y.widePlane_meridian_iff hf hr hr3 hl hl' b z, ← he z]
      refine ⟨fun h => ?_, fun h => Or.inr (mem_iUnion.2 ⟨b, h⟩)⟩
      rcases h with ⟨x, hx, hxe⟩ | h
      · exact absurd (hxe.symm ▸ (e z).2) (hΩrest hx.2)
      obtain ⟨c', hc'⟩ := mem_iUnion.1 h
      rcases hMG hc' with h' | ⟨x, hx, hxe⟩
      · exact hΩΩ h' (e z).2 ▸ hc'
      · exact absurd (hxe.symm ▸ (e z).2) (hΩrest hx.2)
    have hK : C' = (fun z => (e z : Y.sheet.carrier)) '' S := by
      obtain ⟨g⟩ := nonempty_homeomorph_slit c
      have : PreconnectedSpace S :=
        g.symm.surjective.denseRange.preconnectedSpace g.symm.continuous
      have hSc : IsPreconnected S := isPreconnected_iff_preconnectedSpace.2 this
      obtain ⟨z₀, hz₀⟩ := e.surjective ⟨y, hb⟩
      have hz₀' : (e z₀ : Y.sheet.carrier) = y := congrArg Subtype.val hz₀
      refine Subset.antisymm (fun z hz => ?_) ((hSc.image _ (continuous_subtype_val.comp
        e.continuous).continuousOn).subset_connectedComponentIn ?_ ?_)
      · obtain ⟨u, hu⟩ := e.surjective ⟨z, hCΩ hz⟩
        refine ⟨u, ?_, congrArg Subtype.val hu⟩
        by_contra h
        have he' : (e u : Y.sheet.carrier) = z := congrArg Subtype.val hu
        have hG₁ := (hmer u).2 h
        rw [he'] at hG₁
        exact connectedComponentIn_subset _ _ hz hG₁
      · refine ⟨z₀, ?_, hz₀'⟩
        by_contra h
        exact hy (hz₀' ▸ (hmer z₀).2 h)
      · rintro _ ⟨u, hu, rfl⟩ h
        exact (hmer u).1 h hu
    rw [hK]
    exact ⟨((Topology.IsEmbedding.subtypeVal.comp e.isEmbedding).homeomorphImage S).symm.trans
      (nonempty_homeomorph_slit c).some⟩
  · -- a face beside the band
    subst hxy
    have hxG : x ∉ G := fun h =>
      hy (Or.inl (mem_image_of_mem _ ⟨h, fun hB => hxW (hBW hB)⟩))
    have hCU : C' ⊆ U := by
      refine hC.subset_right_of_subset_union ((hΩo true).union (hΩo false)) hUo
        (disjoint_union_left.2 ⟨hΩU true, hΩU false⟩) (fun z hz => ?_)
        ⟨_, mem_connectedComponentIn hy, mem_image_of_mem _ hxW⟩
      rcases hcases z (connectedComponentIn_subset _ _ hz) with ⟨c, hc⟩ | h
      · cases c
        exacts [Or.inl (Or.inr hc), Or.inl (Or.inl hc)]
      · exact Or.inr h
    set D := connectedComponentIn Gᶜ x
    have hDW : D ⊆ W := by
      refine isPreconnected_connectedComponentIn.subset_right_of_subset_union
        (hf.isOpen_openBand hr hr3) hWo ?_ (fun z hz => ?_)
        ⟨x, mem_connectedComponentIn hxG, hxW⟩
      · exact disjoint_left.2 fun z hzB hz => hz (hBW hzB)
      · by_cases hzb : z ∈ bandSet f r 1
        · refine Or.inl ((IsCircleCollar.mem_openBand_or_edge hzb).resolve_right ?_)
          rintro ⟨q, hq, rfl⟩
          exact connectedComponentIn_subset _ _ hz (hedge q hq)
        · exact Or.inr hzb
    have hDsrc : D ⊆ (Y.restPart hf).source := hDW.trans hWsrc
    have hK : C' = Y.rest '' D := by
      refine Subset.antisymm (fun z hz => ?_) ((isPreconnected_connectedComponentIn.image _
        ?_).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hxG)) ?_)
      · obtain ⟨u, hu, rfl⟩ := hCU hz
        refine ⟨u, ?_, rfl⟩
        have hsub : C' ⊆ (Y.restPart hf).target := fun v hv => by
          obtain ⟨a, ha, rfl⟩ := hCU hv
          have := (Y.restPart hf).map_source (hWsrc ha)
          rwa [coe_restPart] at this
        have hinv : ∀ a ∈ W, (Y.restPart hf).symm (Y.rest a) = a := fun a ha => by
          have := (Y.restPart hf).left_inv (hWsrc ha)
          rwa [coe_restPart] at this
        rw [← hinv u hu]
        refine (hC.image _
          ((Y.restPart hf).symm.continuousOn.mono hsub)).subset_connectedComponentIn
          ⟨_, mem_connectedComponentIn hy, hinv x hxW⟩ ?_ (mem_image_of_mem _ hz)
        rintro _ ⟨v, hv, rfl⟩ hG'
        obtain ⟨a, ha, rfl⟩ := hCU hv
        rw [hinv a ha] at hG'
        exact connectedComponentIn_subset _ _ hv
          (Or.inl (mem_image_of_mem _ ⟨hG', fun hB => ha (hBW hB)⟩))
      · rw [← Y.coe_restPart hf]
        exact (Y.restPart hf).continuousOn.mono hDsrc
      · rintro _ ⟨u, hu, rfl⟩ h
        have huW := hDW hu
        have hrest : Y.rest u ∈ Y.rest '' (G \ B) := by
          rcases h with h | h
          · exact h
          obtain ⟨c, hc⟩ := mem_iUnion.1 h
          exact (hMG hc).resolve_left ((hΩU c).notMem_of_mem_right (mem_image_of_mem _ huW))
        obtain ⟨v, hv, e⟩ := hrest
        have hveq : v ∉ f '' equator := fun he => hv.2 (heqB' he)
        rw [Y.rest_injOn hveq (fun he => huW (heqB he)) e] at hv
        exact connectedComponentIn_subset _ _ hu hv.1
    rw [hK]
    exact ⟨((Y.restPart hf).homeomorphOfImageSubsetSource (s := D) (t := Y.rest '' D) hDsrc
      (by rw [coe_restPart])).symm.trans (hfaces x hxG).some⟩

/-- A point of a window on the line of its exit is on the exit in the window. -/
theorem capFrame_mem_meridian (hf : IsCircleCollar X f ε) (hr3 : r * 3 < 2 * ε) (hl : 0 < l)
    (hl' : l ≤ 1 / 32) (hr : 0 < r) {b c : Bool} {z : Plane} (hz : z ∈ CapPiece.box)
    (h : Y.capFrame l b z ∈
      Y.meridian c '' uIcc (-side c * (r / 2)) (side c * √(1 - (5 * l) ^ 2))) :
    z 0 = 0 ∧ (5 ≤ z 1 ∨ z 1 ≤ -5) := by
  obtain ⟨hε, hε1⟩ := hf.width
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨hH0, hH1⟩ := exitHeight_mem hl hl'
  rw [mem_meridianDomain_iff c (by linarith)] at hs
  obtain ⟨rfl, e'⟩ := Y.cap_injective c b _ _ (meridianPoint_mem hr3 hε hε1 hH1.le hs)
    (capPoint_mem_sphereCap hε (capFrame_mem_ball hl hl' hz)) e
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e'
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e'
  have hsin : sin (capAngle c) = 0 := by cases c <;> simp [capAngle]
  simp [annulusPoint, capPoint, hsin, hl.ne'] at e2 e3
  have hz0 : z 0 = 0 := e2
  refine ⟨hz0, ?_⟩
  rw [e3, ← mul_assoc, side_mul_self, one_mul, hz0] at hs
  have hzs := sq_add_sq_lt_one (capFrame_mem_ball (b := c) hl hl' hz)
  simp [hz0] at hzs
  have h5 := hs.2
  rw [sqrt_le_sqrt_iff (by nlinarith)] at h5
  have hs2 : side c ^ 2 = 1 := by rw [pow_two]; exact side_mul_self c
  simp [mul_pow, hs2] at h5
  have h25 : (5 : ℝ) ^ 2 ≤ z 1 ^ 2 := by nlinarith [sq_pos_of_pos hl]
  rw [sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h25
  exact (le_abs.1 h25).imp id fun h => by linarith

/-- **The faces with the figures in the caps are plane.** -/
theorem faces_capNet (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε) (hl : 0 < l)
    (hl' : l ≤ 1 / 32) {G : Set X.carrier} (hGc : IsClosed G)
    (hband : ∀ q : ℝ × ℝ, |q.2| ≤ 1 →
      (bandMap f r q ∈ G ↔ |q.2| = 1 ∨ bandMap f r q ∈ bandArc f r))
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) :
    IsClosed (Y.capNet r l G) ∧
      ∀ y ∉ Y.capNet r l G, Nonempty (connectedComponentIn (Y.capNet r l G)ᶜ y ≃ₜ ℝ × ℝ) := by
  obtain ⟨hε, hε1⟩ := hf.width
  obtain ⟨hH0, hH1⟩ := exitHeight_mem hl hl'
  have hedge : ∀ q : ℝ × ℝ, |q.2| = 1 → bandMap f r q ∈ G := fun q hq =>
    (hband q hq.le).2 (Or.inl hq)
  set α : Bool → ℝ → Y.sheet.carrier := fun b t => Y.capFrame l b (CapPiece.loop t)
  have hloopc : Continuous CapPiece.loop :=
    continuous_iff_continuousAt.2 fun t => (CapPiece.hasDerivAt_loop t).continuousAt
  have hαc : ∀ b, Continuous (α b) := fun b => continuous_iff_continuousAt.2 fun t =>
    ((Y.isLocalDiffeomorphAt_capFrame hε hl hl' b (CapPiece.loop_mem_box t)).contMDiffAt
      ).continuousAt.comp hloopc.continuousAt
  have hπ := pi_pos
  have hrange : ∀ b, Y.capFrame l b '' range CapPiece.loop = α b '' Icc (π / 2) (π / 2 + 2 * π) :=
    fun b => by
      refine Subset.antisymm ?_ (image_subset_iff.2 fun t _ =>
        mem_image_of_mem (Y.capFrame l b) (mem_range_self t))
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨toIcoMod two_pi_pos (π / 2) t, Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _), ?_⟩
      refine congrArg (Y.capFrame l b) ?_
      have e := toIcoMod_add_toIcoDiv_zsmul two_pi_pos (π / 2) t
      rw [zsmul_eq_mul] at e
      generalize toIcoMod two_pi_pos (π / 2) t = a, toIcoDiv two_pi_pos (π / 2) t = n at e ⊢
      subst e
      simp [CapPiece.loop, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  refine ⟨?_, ?_⟩
  · have hc1 : IsCompact (Y.rest '' (G \ bandMap f r '' {q | |q.2| < 1})) := by
      rw [← Y.coe_restPart hf]
      refine (hGc.isCompact.diff (hf.isOpen_openBand hr hr3)).image_of_continuousOn
        ((Y.restPart hf).continuousOn.mono fun x hx => ?_)
      rw [restPart_source]
      rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
      obtain ⟨θ, hθ⟩ := exists_annulusPoint_eq hp (by rw [hp0, abs_zero]; exact one_pos)
      refine hx.2 ⟨(θ, 0), by simp, congrArg f ?_⟩
      simpa [hp0] using hθ
    have hc2 : ∀ b, IsCompact (Y.meridian b ''
        uIcc (-side b * (r / 2)) (side b * √(1 - (5 * l) ^ 2)) ∪
          Y.capFrame l b '' range CapPiece.loop) := fun b => by
      rw [hrange b]
      refine (isCompact_uIcc.image_of_continuousOn ?_).union
        (isCompact_Icc.image (hαc b))
      obtain ⟨O, -, hsub, hs⟩ := Y.cap_smooth b
      refine (hs.continuousOn.mono hsub).comp ?_ fun s hs' =>
        meridianPoint_mem hr3 hε hε1 hH1.le ((mem_meridianDomain_iff b (by linarith)).1 hs')
      exact (((continuous_const.sub (continuous_pow 2)).sqrt.mul continuous_const).prodMk
        (((continuous_const.sub (continuous_pow 2)).sqrt.mul continuous_const).prodMk
          continuous_id)).continuousOn
    exact hc1.isClosed.union (isCompact_iUnion hc2).isClosed
  set G₁ := Y.rest '' (G \ bandMap f r '' {q | |q.2| < 1}) ∪
    ⋃ b, Y.meridian b '' uIcc (-side b * (r / 2)) (side b * √(1 - (5 * l) ^ 2)) with hG₁
  have hnet : Y.capNet r l G =
      G₁ ∪ α false '' Icc (π / 2) (π / 2 + 2 * π) ∪ α true '' Icc (π / 2) (π / 2 + 2 * π) := by
    rw [← hrange, ← hrange, capNet, hG₁]
    ext y
    simp only [mem_union, mem_iUnion, Bool.exists_bool]
    tauto
  have htop : ∀ b, α b (π / 2) ∈ G₁ ∧ α b (π / 2 + 2 * π) = α b (π / 2) := fun b => by
    refine ⟨Or.inr (mem_iUnion.2 ⟨b, side b * √(1 - (5 * l) ^ 2), right_mem_uIcc, ?_⟩), ?_⟩
    · have := Y.capFrame_exit hl.le (b := b) (y := 5) (by norm_num) (by linarith)
      rw [mul_comm l 5] at this
      refine this.symm.trans (congrArg (Y.capFrame l b) ?_)
      simp [CapPiece.loop]
      norm_num
    · simp [α, CapPiece.loop]
  have hinj : ∀ b, InjOn (α b) (Ioo (π / 2) (π / 2 + 2 * π)) := fun b s hs t ht e => by
    have e' := ((Y.capFrame_eq_iff hε hl hl' (CapPiece.loop_mem_box s)
      (CapPiece.loop_mem_box t)).1 e).2
    have h0 := congrArg (fun v : Plane => v 0) e'
    have h1 := congrArg (fun v : Plane => v 1) e'
    simp [CapPiece.loop] at h0 h1
    have h2 : sin s = sin t := by rw [h0] at h1; linarith
    have hcos : cos (s - t) = 1 := by
      rw [cos_sub, h0, h2]
      linarith [cos_sq_add_sin_sq t]
    linarith [(cos_eq_one_iff_of_lt_of_lt (x := s - t) (by linarith [hs.1, ht.2])
      (by linarith [hs.2, ht.1])).1 hcos]
  have hoff : ∀ b, ∀ t ∈ Ioo (π / 2) (π / 2 + 2 * π), α b t ∉ G₁ := fun b t ht h => by
    have hz := CapPiece.loop_mem_box t
    rcases h with ⟨x, hx, e⟩ | h
    · refine hx.2 (Y.mem_openBand_of_rest_mem hf hr hr3 (b := b) ?_ ⟨_, ⟨?_, ?_⟩, e.symm⟩)
      · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
        obtain ⟨θ, hθ⟩ := exists_annulusPoint_eq hp (by rw [hp0, abs_zero]; exact one_pos)
        refine hx.2 ⟨(θ, 0), by simp, congrArg f ?_⟩
        simpa [hp0] using hθ
      · exact (capPoint_mem (capFrame_mem_ball hl hl' hz)).1.1
      · have : 0 ≤ side b * (capPoint b (l • !₂[-side b * CapPiece.loop t 1,
            CapPiece.loop t 0])).2.2 := (capPoint_mem (capFrame_mem_ball hl hl' hz)).1.2
        linarith
    obtain ⟨c, hc⟩ := mem_iUnion.1 h
    obtain ⟨h0, h5⟩ := Y.capFrame_mem_meridian hf hr3 hl hl' hr hz hc
    simp [CapPiece.loop] at h0 h5
    rw [h0] at h5
    have hsin : sin t = 1 := by
      rcases h5 with h5 | h5 <;> nlinarith [sin_le_one t, neg_one_le_sin t]
    have hcos : cos (t - π / 2) = 1 := by rw [cos_sub_pi_div_two, hsin]
    linarith [(cos_eq_one_iff_of_lt_of_lt (x := t - π / 2) (by linarith [ht.1])
      (by linarith [ht.2])).1 hcos, ht.1]
  have hlt : π / 2 < π / 2 + 2 * π := by linarith
  have h₁ := Y.faces_exitNet hf hr hr3 hl hl' hedge hfaces
  have h₂ := Net.planeFaces_union_arc (α := α false) h₁ hlt (hαc false).continuousOn (hinj false)
    (htop false).1 ((htop false).2.symm ▸ (htop false).1)
    (Set.finite_empty.subset fun t ht => hoff false t ht.1 ht.2)
  have h₃ := Net.planeFaces_union_arc (α := α true) h₂ hlt (hαc true).continuousOn (hinj true)
    (Or.inl (htop true).1) ((htop true).2.symm ▸ Or.inl (htop true).1)
    (Set.finite_empty.subset fun t ht => by
      rcases ht.2 with h | ⟨s, -, e⟩
      · exact hoff true t ht.1 h
      · exact Bool.false_ne_true ((Y.capFrame_eq_iff hε hl hl' (CapPiece.loop_mem_box s)
          (CapPiece.loop_mem_box t)).1 e).1)
  rw [hnet]
  exact h₃

end CircleCut

end DefectTQFT.FRS

end
