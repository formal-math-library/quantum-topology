/-
The side flow without zeros on the cut exterior of a regular surface.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Meridian
import Canon.Bridge.Proofs.Waldhausen.OpenSides
import Canon.KnotFloer.Proofs.Fibred.TurningField

/-!
# The flow of a regular surface exterior cut open

When the angle map of a surface exterior has no critical point on the exterior, the field that
turns it is a side flow without zeros on every thin cut of the exterior with two meridians as
sutures, and its one state, the empty one, is isolated.

## Main results

* `FarFloer.FibredDetection.eventually_exists_regularFlow`
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Sutured
open Real (smoothTransition)
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- On the circle away from one the speed of `-im / gauge ^ 2` is positive. -/
private theorem turn_pos {r i : ℝ} (hn : r * r + i * i = 1) (hr : r < 1) :
    0 < 4 * (i * i) - (2 - 2 * r) * r := by
  have : -1 ≤ r := by nlinarith [mul_self_nonneg i]
  have h : 4 * (i * i) - (2 - 2 * r) * r = (1 - r) * (4 + 2 * r) := by linear_combination 4 * hn
  rw [h]
  exact mul_pos (by linarith) (by linarith)

/-- On the edge of a thin cut, at height at least a quarter, the imaginary part outweighs any fixed
multiple of the gauge. -/
private theorem gauge_mul_lt {ε a h r i M : ℝ} (hε : 0 < ε) (hh : 1 / 4 ≤ h) (hedge : a * h = ε)
    (ha : a = 2 - 2 * r) (hn : r * r + i * i = 1)
    (hεM : ε * (128 * M ^ 2 + 128) ≤ 1) : a * M < h * |i| := by
  have hapos : 0 < a := pos_of_mul_pos_left (hedge ▸ hε) (by linarith)
  have ha4 : a ≤ 4 * ε := by nlinarith
  have hi : i * i = a * (1 - a / 4) := by rw [ha]; linear_combination hn
  have hM2 : a * M ^ 2 ≤ 1 / 32 := by nlinarith [sq_nonneg M]
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg M]
  have key : (a * M) ^ 2 < (h * |i|) ^ 2 := by
    rw [mul_pow h, sq_abs]
    have h1 : (a * M) ^ 2 ≤ a / 32 := by nlinarith
    have h2 : a * (3 / 4) ≤ i ^ 2 := by nlinarith
    have h3 : 1 / 16 ≤ h ^ 2 := by nlinarith
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) key

/-- A difference has the sign of minus the term subtracted when this outweighs the other. -/
private theorem sign_sub {X Y : ℝ} (h : |X| < |Y|) :
    (0 < X - Y ↔ Y < 0) ∧ X - Y ≠ 0 := by
  rcases abs_cases X with hX | hX <;> rcases abs_cases Y with hY | hY <;>
    refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, fun e => ?_⟩ <;> linarith

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E E₁ : Piece SphereThree}
  {φ : SphereThree → ℂ} {V : SphereThree → EuclideanSpace ℝ (Fin 3)}

private theorem norm_sq_eq (hX : IsSurfaceExterior F τ E φ) {x : SphereThree}
    (hx : 0 ≤ E.height x) :
    (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 ∧ Piece.cutGauge φ x = 2 - 2 * (φ x).re := by
  have h : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hX.isSheet.norm_eq_one x hx, one_pow]
  refine ⟨h, ?_⟩
  rw [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  linear_combination h

/-- The rates at which a turning field moves the gauge and the imaginary part. -/
private theorem rate_gauge_im (hX : IsSurfaceExterior F τ E φ) {x : SphereThree}
    (hx : 0 ≤ E.height x) (hV : turnRate V φ x = 1) :
    rateAlong V (Piece.cutGauge φ) x = 2 * (φ x).im ∧
      rateAlong V (fun y => (φ y).im) x = (φ x).re := by
  obtain ⟨hr, hi⟩ :=
    rateAlong_re_im_of_norm_eq_one hX.isSheet.contMDiff (eventually_norm_eq_one hX hx) V
  rw [hV] at hr hi
  refine ⟨?_, by rw [hi, one_mul]⟩
  have he : Piece.cutGauge φ =ᶠ[𝓝 x] fun y => (fun t : ℝ => 2 - 2 * t) ((φ y).re) := by
    filter_upwards [eventually_norm_eq_one hX hx] with y hy
    have h : (φ y).re * (φ y).re + (φ y).im * (φ y).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hy, one_pow]
    rw [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    linear_combination h
  rw [rateAlong, he.mfderiv_eq]
  show rateAlong V (fun y => (fun t : ℝ => 2 - 2 * t) ((φ y).re)) x = _
  rw [rateAlong_real_comp V (u := fun y => (φ y).re) (f := fun t : ℝ => 2 - 2 * t) (by fun_prop)
    ((Complex.reCLM.contDiff.contMDiff.comp
      hX.isSheet.contMDiff).mdifferentiableAt (n := ∞) (by simp)), hr,
    deriv_const_sub, deriv_const_mul_field, deriv_id'']
  ring

/-- The rates at which a turning field moves the height and the sign of a cut. -/
private theorem rate_cut (hX : IsSurfaceExterior F τ E φ) (hh : E₁.height = E.height) (ε : ℝ)
    {x : SphereThree} (hx : 0 ≤ E.height x) (hV : turnRate V φ x = 1) :
    rateAlong V (E₁.cutHeight φ ε) x =
        2 * (φ x).im * E.height x + Piece.cutGauge φ x * rateAlong V E.height x ∧
      rateAlong V (E₁.cutSign φ) x =
        2 * (φ x).im * E₁.sign x + Piece.cutGauge φ x * rateAlong V E₁.sign x -
          (rateAlong V E.height x * (φ x).im + E.height x * (φ x).re) := by
  obtain ⟨ha, hi⟩ := rate_gauge_im hX hx hV
  have hga := (Piece.contMDiff_cutGauge hX.isSheet.contMDiff).mdifferentiableAt (by simp) (x := x)
  have hh' := E.isCompactSide.contMDiff.mdifferentiableAt (by simp) (x := x)
  have hg' := E₁.contMDiff_sign.mdifferentiableAt (by simp) (x := x)
  have hid : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
    (Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff).mdifferentiableAt (n := ∞)
      (by simp)
  constructor
  · rw [show E₁.cutHeight φ ε = fun y => Piece.cutGauge φ y * E.height y + -ε from
      funext fun y => by
        rw [Piece.cutHeight, hh, sub_eq_add_neg],
      rateAlong_add V (u := fun y => Piece.cutGauge φ y * E.height y) (hga.mul hh')
        mdifferentiableAt_const, rateAlong_mul V hga hh',
      rateAlong_const, ha]
    ring
  · rw [show E₁.cutSign φ = fun y => Piece.cutGauge φ y * E₁.sign y +
        (-1 : ℝ) * (E.height y * (φ y).im) from funext fun y => by rw [Piece.cutSign, hh]; ring,
      rateAlong_add V (u := fun y => Piece.cutGauge φ y * E₁.sign y)
        (v := fun y => (-1 : ℝ) * (E.height y * (φ y).im)) (hga.mul hg')
        (mdifferentiableAt_const.mul (hh'.mul hid)),
      rateAlong_mul V hga hg',
      rateAlong_mul V (v := fun y => E.height y * (φ y).im) mdifferentiableAt_const (hh'.mul hid),
      rateAlong_mul V hh' hid, rateAlong_const, ha, hi]
    ring

/-- At a height of at least a quarter on the edge of a thin cut the sign of the cut is that of
minus the imaginary part, and this part outweighs the rate of the height. -/
private theorem edge_high (hX : IsSurfaceExterior F τ E φ) (hh : E₁.height = E.height)
    (hbd : ∀ x, |E₁.sign x| ≤ 2) {ε M : ℝ} (hε : 0 < ε) (hM : 2 ≤ M)
    (hεM : ε * (128 * M ^ 2 + 128) ≤ 1) {x : SphereThree} (hx : E₁.cutHeight φ ε x = 0)
    (hq : 1 / 4 ≤ E.height x) :
    Piece.cutGauge φ x * M < E.height x * |(φ x).im| ∧
      (0 < E₁.cutSign φ x ↔ (φ x).im < 0) ∧ E₁.cutSign φ x ≠ 0 := by
  obtain ⟨hn, ha⟩ := norm_sq_eq hX (show 0 ≤ E.height x by linarith)
  have he : Piece.cutGauge φ x * E.height x = ε := by
    rw [Piece.cutHeight, hh] at hx
    linarith
  have hlt := gauge_mul_lt hε hq he ha hn hεM
  have ha0 : 0 ≤ Piece.cutGauge φ x := Complex.normSq_nonneg _
  have hY : |Piece.cutGauge φ x * E₁.sign x| < |E.height x * (φ x).im| := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (show 0 ≤ E.height x by linarith)]
    calc Piece.cutGauge φ x * |E₁.sign x| ≤ Piece.cutGauge φ x * M :=
          mul_le_mul_of_nonneg_left ((hbd x).trans hM) ha0
      _ < _ := hlt
  obtain ⟨h1, h2⟩ := sign_sub hY
  rw [show E₁.cutSign φ x = Piece.cutGauge φ x * E₁.sign x - E.height x * (φ x).im by
    rw [Piece.cutSign, hh]]
  exact ⟨hlt, h1.trans ⟨fun h => by nlinarith, fun h => by nlinarith⟩, h2⟩

/-- A turning field increases a height that has the sign of the cut on its edge. -/
private theorem exists_height (hX : IsSurfaceExterior F τ E φ) (hh : E₁.height = E.height)
    (hbd : ∀ x, |E₁.sign x| ≤ 2)
    (hV : ∀ x, 0 ≤ E.height x → turnRate V φ x = 1 ∧ (E.height x ≤ 3 / 4 →
      rateAlong V E.height x = -2 * E₁.sign x ∧ rateAlong V E₁.sign x = 0))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε * (128 * (2 : ℝ) ^ 2 + 128) ≤ 1) :
    ∃ H : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ x, 0 ≤ E₁.cutHeight φ ε x → 0 < rateAlong V H x) ∧
      ∀ x, E₁.cutHeight φ ε x = 0 →
        (0 < H x ↔ 0 < E₁.cutSign φ x) ∧ (H x = 0 ↔ E₁.cutSign φ x = 0) := by
  set a := Piece.cutGauge φ
  obtain ⟨B, hB⟩ := (isCompact_univ.image E.isCompactSide.contMDiff.continuous).bddAbove
  set b := ε / (4 * (|B| + 1)) with hb
  have hb0 : 0 < b := by positivity
  let q : ℝ → ℝ := fun t => smoothTransition (t / b - 1) / t ^ 2
  let l : ℝ → ℝ := fun t => smoothTransition (2 - 4 * t)
  have hq : ContDiff ℝ ∞ q := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    rcases lt_or_ge 0 t with ht | ht
    · exact (smoothTransition.contDiff.contDiffAt.comp t
        ((contDiffAt_id.div_const b).sub contDiffAt_const)).div (contDiffAt_id.pow 2)
        (pow_ne_zero 2 ht.ne')
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio (a := b)).mem_nhds (show t ∈ Iio b from ht.trans_lt hb0)]
        with u (hu : u < b)
      simp [q, smoothTransition.zero_of_nonpos
        (show u / b - 1 ≤ 0 by rw [sub_nonpos, div_le_one hb0]; exact hu.le)]
  have hqeq : ∀ t, 2 * b < t → q t = 1 / t ^ 2 ∧ deriv q t = -2 / t ^ 3 := fun t ht => by
    have h1 : ∀ u, 2 * b < u → q u = 1 / u ^ 2 := fun u hu => by
      simp only [q]
      rw [smoothTransition.one_of_one_le]
      rw [le_sub_iff_add_le, le_div_iff₀ hb0]
      linarith
    refine ⟨h1 t ht, ?_⟩
    have ht0 : t ≠ 0 := by linarith
    have hd : HasDerivAt (fun u : ℝ => 1 / u ^ 2) (-2 / t ^ 3) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).pow 2)
        (pow_ne_zero 2 ht0)).congr_deriv ?_
      simp
      field_simp
    exact (hd.congr_of_eventuallyEq (by
      filter_upwards [(isOpen_Ioi (a := 2 * b)).mem_nhds ht] with u hu using h1 u hu)).deriv
  have hl : ContDiff ℝ ∞ l := smoothTransition.contDiff.comp (by fun_prop)
  have hlanti : Antitone l := fun u v huv => smoothTransition.monotone (by linarith)
  have hac := Piece.contMDiff_cutGauge hX.isSheet.contMDiff
  have hhc := E.isCompactSide.contMDiff
  have hic : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff
  let A : SphereThree → ℝ := fun x => l (E.height x) * E₁.sign x
  let G : SphereThree → ℝ := fun x => -ε * ((φ x).im * q (a x))
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A := (hl.contMDiff.comp hhc).mul E₁.contMDiff_sign
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G :=
    contMDiff_const.mul (hic.mul (hq.contMDiff.comp hac))
  -- on the side the gauge is away from zero
  have hside : ∀ x, 0 ≤ E₁.cutHeight φ ε x → 0 < E.height x ∧ 2 * b < a x := fun x hx => by
    rw [Piece.cutHeight, hh] at hx
    have hge : ε ≤ a x * E.height x := by simp only [a]; linarith
    have ha0 : 0 ≤ a x := Complex.normSq_nonneg _
    have hpos : 0 < E.height x := by
      by_contra hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha0 (not_lt.1 hc)]
    refine ⟨hpos, ?_⟩
    have hle : E.height x ≤ |B| + 1 := by
      linarith [hB (mem_image_of_mem _ (mem_univ x)), le_abs_self B]
    rw [hb, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hle ha0]
  refine ⟨fun x => A x + G x, hA.add hG, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hpos, hab⟩ := hside x hx
    obtain ⟨hV1, hV2⟩ := hV x hpos.le
    obtain ⟨hra, hri⟩ := rate_gauge_im hX hpos.le hV1
    obtain ⟨hn, hgauge⟩ := norm_sq_eq hX hpos.le
    have ha : 0 < a x := by linarith
    have hG' : 0 < rateAlong V G x := by
      have hqa : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => q (a y)) x :=
        (hq.contMDiff.comp hac).mdifferentiableAt (by simp)
      simp only [G]
      rw [rateAlong_mul V (v := fun y => (φ y).im * q (a y)) mdifferentiableAt_const
          ((hic.mdifferentiableAt (by simp)).mul hqa),
        rateAlong_mul V (hic.mdifferentiableAt (by simp)) hqa, rateAlong_const,
        rateAlong_real_comp V (hq.differentiable (by simp) _) (hac.mdifferentiableAt (by simp)),
        (hqeq _ hab).1, (hqeq _ hab).2, hra, hri]
      rw [show -ε * ((φ x).im * (-2 / a x ^ 3 * (2 * (φ x).im)) + 1 / a x ^ 2 * (φ x).re) +
          (φ x).im * (1 / a x ^ 2) * 0 =
          ε / a x ^ 3 * (4 * ((φ x).im * (φ x).im) - a x * (φ x).re) by field_simp; ring]
      refine mul_pos (by positivity) ?_
      have := turn_pos hn (by linarith [show a x = 2 - 2 * (φ x).re from hgauge])
      rwa [show a x = 2 - 2 * (φ x).re from hgauge]
    have hA' : 0 ≤ rateAlong V A x := by
      rcases le_or_gt (E.height x) (3 / 4) with h34 | h34
      · obtain ⟨hrh, hrg⟩ := hV2 h34
        simp only [A]
        rw [rateAlong_mul V (u := fun y => l (E.height y))
            ((hl.contMDiff.comp hhc).mdifferentiableAt (by simp) :
              MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => l (E.height y)) x)
            (E₁.contMDiff_sign.mdifferentiableAt (by simp)),
          rateAlong_real_comp V (hl.differentiable (by simp) _)
            (hhc.mdifferentiableAt (by simp)), hrh, hrg]
        nlinarith [hlanti.deriv_nonpos (x := E.height x), mul_self_nonneg (E₁.sign x)]
      · have hev : A =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const hhc.continuous).mem_nhds h34] with y hy
          simp [A, l, smoothTransition.zero_of_nonpos
            (show 2 - 4 * E.height y ≤ 0 by linarith [show 3 / 4 < E.height y from hy])]
        rw [rateAlong, hev.mfderiv_eq, mfderiv_const]
        rfl
    rw [rateAlong_add V (hA.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))]
    linarith
  · obtain ⟨hpos, hab⟩ := hside x hx.ge
    have ha : 0 < a x := by linarith
    have he : a x * E.height x = ε := by
      rw [Piece.cutHeight, hh] at hx
      simp only [a]
      linarith
    have hG' : G x = -(E.height x * (φ x).im / a x) := by
      simp only [G]
      rw [(hqeq _ hab).1, ← he]
      field_simp
    rcases le_or_gt (E.height x) (1 / 4) with h14 | h14
    · have hH : A x + G x = E₁.cutSign φ x / a x := by
        rw [hG']
        simp only [A, l]
        rw [smoothTransition.one_of_one_le (by linarith), Piece.cutSign, hh]
        field_simp
        ring
      simp only [hH]
      exact ⟨div_pos_iff_of_pos_right ha, div_eq_zero_iff.trans (or_iff_left ha.ne')⟩
    · obtain ⟨hlt, hs, hs0⟩ := edge_high hX hh hbd hε le_rfl hε' hx h14.le
      have hY : |A x| < |E.height x * (φ x).im / a x| := by
        rw [abs_div, abs_of_pos ha, lt_div_iff₀ ha, abs_mul (E.height x), abs_of_pos hpos]
        refine lt_of_le_of_lt ?_ hlt
        simp only [A, abs_mul]
        rw [abs_of_nonneg (smoothTransition.nonneg _)]
        nlinarith [mul_le_mul (smoothTransition.le_one (2 - 4 * E.height x)) (hbd x)
          (abs_nonneg _) zero_le_one]
      obtain ⟨h1, h2⟩ := sign_sub hY
      show (0 < A x + G x ↔ _) ∧ (A x + G x = 0 ↔ _)
      rw [hG', ← sub_eq_add_neg]
      refine ⟨h1.trans (Iff.trans ?_ hs.symm), iff_of_false h2 hs0⟩
      rw [div_lt_iff₀ ha, zero_mul]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

/-- On a thin cut of the exterior a turning field is a side flow without zeros. -/
private theorem exists_sideFlow (hX : IsSurfaceExterior F τ E φ) (hh : E₁.height = E.height)
    (hbd : ∀ x, |E₁.sign x| ≤ 2) (o : Manifold.Orientation (𝓡 3) SphereThree)
    (hVs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) SphereThree))
    (hV : ∀ x, 0 ≤ E.height x → turnRate V φ x = 1 ∧ (E.height x ≤ 3 / 4 →
      rateAlong V E.height x = -2 * E₁.sign x ∧ rateAlong V E₁.sign x = 0))
    {ε M : ℝ} (hε : 0 < ε) (hM : 2 ≤ M) (hεM : ε * (128 * M ^ 2 + 128) ≤ 1)
    (hMh : ∀ x, |rateAlong V E.height x| ≤ M) :
    ∃ G : SideFlow o (E₁.cutHeight φ ε) (E₁.cutSign φ), G.size = 0 := by
  set a := Piece.cutGauge φ
  obtain ⟨H, hH, hinc, hedge⟩ := exists_height hX hh hbd hV hε
    ((mul_le_mul_of_nonneg_left (by nlinarith) hε.le).trans hεM)
  have hac := Piece.contMDiff_cutGauge hX.isSheet.contMDiff
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (E₁.cutSign φ) :=
    Piece.contMDiff_cutSign hX.isSheet.contMDiff
  have hch : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (E₁.cutHeight φ ε) :=
    Piece.contMDiff_cutHeight hX.isSheet.contMDiff ε
  have hpos : ∀ x, 0 ≤ E₁.cutHeight φ ε x → 0 < E.height x ∧ 0 < a x := fun x hx => by
    rw [Piece.cutHeight, hh] at hx
    have ha0 : 0 ≤ a x := Complex.normSq_nonneg _
    have h : 0 < a x * E.height x := by simp only [a]; linarith
    exact ⟨pos_of_mul_pos_right h ha0, ha0.lt_of_ne fun e => by simp [← e] at h⟩
  -- where the sign of the cut is zero the tube is near
  have hlow : ∀ x, E₁.cutHeight φ ε x = 0 → E₁.cutSign φ x = 0 → E.height x < 1 / 4 :=
    fun x hx hs => not_le.1 fun h14 => (edge_high hX hh hbd hε hM hεM hx h14).2.2 hs
  let κ : SphereThree → ℝ := fun x => max 0 (3 / 4 - E.height x) + |E₁.cutHeight φ ε x|
  have hκ0 : ∀ x, 0 ≤ κ x := fun x => add_nonneg (le_max_left _ _) (abs_nonneg _)
  have hden : ∀ x, E₁.cutSign φ x ^ 2 + κ x ≠ 0 := fun x hx => by
    have h1 : E₁.cutSign φ x = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [hκ0 x]) (sq_nonneg _))
    have h2 : κ x = 0 := by simpa [h1] using hx
    have h3 := abs_nonneg (E₁.cutHeight φ ε x)
    have h4 := le_max_left 0 (3 / 4 - E.height x)
    have h5 := le_max_right 0 (3 / 4 - E.height x)
    have h6 : E₁.cutHeight φ ε x = 0 := abs_eq_zero.1 (by simp only [κ] at h2; linarith)
    linarith [hlow x h6 h1, show max 0 (3 / 4 - E.height x) = 0 by simp only [κ] at h2; linarith]
  let c : SphereThree → ℝ := fun x =>
    (-(rateAlong V (E₁.cutHeight φ ε) x * E₁.cutSign φ x) + 2 * κ x) /
      (E₁.cutSign φ x ^ 2 + κ x)
  have hκc : Continuous κ :=
    (continuous_const.max (continuous_const.sub E.isCompactSide.contMDiff.continuous)).add
      hch.continuous.abs
  have hc : Continuous c :=
    (((contMDiff_rateAlong hch hVs).continuous.mul hcs.continuous).neg.add
      (continuous_const.mul hκc)).div ((hcs.continuous.pow 2).add hκc) hden
  refine ⟨{
    field := V
    height := H
    size := 0
    low := Fin.elim0
    high := Fin.elim0
    contMDiff_field := hVs
    contMDiff_height := hH
    injective := fun i => i.elim Fin.elim0 Fin.elim0
    low_zero := fun i => i.elim0
    high_zero := fun i => i.elim0
    zeros := fun x hx h0 => absurd (hinc x hx) (by
      rw [rateAlong, h0]
      exact (lt_irrefl (0 : ℝ)).imp fun h => h.trans_eq (map_zero _))
    increases := fun x hx _ => hinc x hx
    rate_edge := ⟨c, hc, fun x hx => ?_⟩
    rate_sign := fun x hx hs => ?_
    height_edge := hedge
    no_low_low := fun i => i.elim0
    no_high_high := fun i => i.elim0
    transverse := fun i => i.elim0 }, rfl⟩
  · obtain ⟨hh0, ha⟩ := hpos x hx.ge
    obtain ⟨hV1, hV2⟩ := hV x hh0.le
    have hrate := (rate_cut hX hh ε hh0.le hV1).1
    simp only [c]
    rcases lt_or_ge (E.height x) (3 / 4) with h34 | h34
    · rw [show rateAlong V (E₁.cutHeight φ ε) x = -(2 * E₁.cutSign φ x) by
        rw [hrate, (hV2 h34.le).1, Piece.cutSign, hh]; ring]
      rw [show -(-(2 * E₁.cutSign φ x) * E₁.cutSign φ x) + 2 * κ x =
        2 * (E₁.cutSign φ x ^ 2 + κ x) by ring, mul_div_assoc, div_self (hden x), mul_one]
      exact ⟨two_pos, rfl⟩
    · have hκ : κ x = 0 := by simp [κ, hx, h34]
      obtain ⟨hlt, hs, hs0⟩ := edge_high hX hh hbd hε hM hεM hx (by linarith)
      rw [hκ, mul_zero, add_zero, add_zero]
      refine ⟨div_pos ?_ (by positivity), by field_simp⟩
      have hY : |a x * rateAlong V E.height x| < |-(2 * (φ x).im * E.height x)| := by
        rw [abs_mul, abs_of_pos ha, abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos hh0]
        nlinarith [mul_le_mul_of_nonneg_left (hMh x) ha.le, abs_nonneg (φ x).im]
      have h1 := sign_sub hY
      rw [hrate]
      rcases lt_or_gt_of_ne hs0 with hneg | hgt
      · have hi : 0 ≤ (φ x).im := not_lt.1 fun hi => (hs.2 hi).not_gt hneg
        have : 0 < 2 * (φ x).im * E.height x + a x * rateAlong V E.height x := by
          have := h1.1.2 (by
            refine lt_of_le_of_ne (by nlinarith) fun e => ?_
            rw [e, abs_zero] at hY
            exact (abs_nonneg _).not_gt hY)
          linarith
        nlinarith
      · have hi : (φ x).im < 0 := hs.1 hgt
        have : 2 * (φ x).im * E.height x + a x * rateAlong V E.height x < 0 := by
          rcases lt_or_gt_of_ne h1.2 with h | h
          · linarith
          · nlinarith [h1.1.1 h]
        nlinarith
  · obtain ⟨hh0, ha⟩ := hpos x hx.ge
    obtain ⟨hV1, hV2⟩ := hV x hh0.le
    obtain ⟨hn, hgauge⟩ := norm_sq_eq hX hh0.le
    obtain ⟨hrh, hrg⟩ := hV2 (by linarith [hlow x hx hs])
    rw [(rate_cut hX hh ε hh0.le hV1).2, hrh, hrg]
    have hs' : a x * E₁.sign x - E.height x * (φ x).im = 0 := by
      rw [← hs, Piece.cutSign, hh]
    refine pos_of_mul_pos_right (a := a x) ?_ ha.le
    rw [show a x * (2 * (φ x).im * E₁.sign x + a x * 0 -
        (-2 * E₁.sign x * (φ x).im + E.height x * (φ x).re)) =
        E.height x * (4 * ((φ x).im * (φ x).im) - a x * (φ x).re) by
      linear_combination 4 * (φ x).im * hs']
    refine mul_pos hh0 ?_
    rw [show a x = 2 - 2 * (φ x).re from hgauge]
    exact turn_pos hn (by linarith [show a x = 2 - 2 * (φ x).re from hgauge])

/-- **The flow of a regular surface exterior cut open.**  When the angle map has no critical point
on the exterior, every thin cut of the exterior with two meridians as sutures has a side flow
without zeros whose empty state is isolated. -/
theorem eventually_exists_regularFlow (hX : IsSurfaceExterior F τ E φ)
    (hreg : ∀ x, 0 ≤ E.height x → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ x ≠ 0) (hh : E₁.height = E.height)
    (hsign : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re)
    (hbd : ∀ x, |E₁.sign x| ≤ 2) (o : Manifold.Orientation (𝓡 3) SphereThree) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), E₁.IsAdmissibleWidth φ ε ∧
      ∃ G : SideFlow o (E₁.cutHeight φ ε) (E₁.cutSign φ), G.size = 0 ∧ G.IsIsolated ∅ := by
  obtain ⟨V, hVs, hV⟩ := exists_turningField hX hreg E₁.contMDiff_sign hsign
  obtain ⟨M, hM⟩ := (isCompact_univ.image
    (contMDiff_rateAlong E.isCompactSide.contMDiff hVs).continuous.abs).bddAbove
  set M' := max M 2
  filter_upwards [hX.eventually_exists_signFamily hh hsign hbd,
    Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (1 / (128 * M' ^ 2 + 128)) by positivity)]
    with ε ⟨hadm, hconn, _⟩ ⟨hε0, hεlt⟩
  have hεM : ε * (128 * M' ^ 2 + 128) ≤ 1 :=
    ((le_div_iff₀ (by positivity)).1 (hεlt.le.trans (min_le_right _ _)))
  have hε1 : ε < 1 := hεlt.trans_le (min_le_left _ _)
  obtain ⟨G, hG⟩ := exists_sideFlow hX hh hbd o hVs hV hε0 (le_max_right M 2) hεM
    fun x => (hM (mem_image_of_mem _ (mem_univ x))).trans (le_max_left _ _)
  refine ⟨hadm, G, hG, ⟨Equiv.refl _, fun i => (Fin.cast hG i).elim0,
    fun i => (Fin.cast hG i).elim0, ?_⟩, fun y D _ hD _ q hq => ?_⟩
  · have : IsEmpty (Fin G.size) := by rw [hG]; infer_instance
    exact (iUnion_of_empty _).symm
  -- the open side is connected and has a suture in its closure
  have hreg' : G.regular = {x | 0 < E₁.cutHeight φ ε x} := by
    have : IsEmpty (Fin G.size) := by rw [hG]; infer_instance
    simp [SideFlow.regular]
  have hside := (hadm.2 ε ⟨hε0, le_rfl⟩).1
  have hpc : IsPreconnected G.regular :=
    hreg' ▸ WaldhausenSphere.isPreconnected_pos hside.contMDiff hside.regular hconn.isPreconnected
  obtain ⟨hloc, hedge0⟩ : (∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, D r = D q) ∧
      ∀ q, E₁.cutHeight φ ε q = 0 → E₁.cutSign φ q = 0 →
        ∀ᶠ r in 𝓝[G.regular] q, D r = 0 :=
    hD.elim (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩
  set z₀ : Circle := Circle.exp (Real.pi / 2)
  have hz₀ : (z₀ : ℂ).re = 0 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  let p : ℝ → SphereThree := fun u => toSphereThree (τ (z₀, ((-u : ℝ) : ℂ)))
  have hp : ∀ u ∈ Ico (1 : ℝ) 2, E₁.cutHeight φ ε (p u) = 4 * (u ^ 2 - 1) - ε ∧
      E₁.cutSign φ (p u) = 0 := fun u hu => by
    have hn : ‖((-u : ℝ) : ℂ)‖ = u := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hu.1])]
    have hφ : φ (p u) = -1 := by
      rw [show φ (p u) = _ from hX.angle_tube z₀ _ (by linarith [hu.1]) (by linarith [hu.2]), hn,
        Complex.ofReal_neg, neg_div, div_self]
      exact_mod_cast (show u ≠ 0 by linarith [hu.1])
    constructor
    · rw [Piece.cutHeight, Piece.cutGauge, hφ, hh,
        show E.height (p u) = _ from hX.height_tube z₀ _ (by linarith [hu.2]), hn]
      norm_num
    · rw [Piece.cutSign, hφ, show E₁.sign (p u) = _ from hsign z₀ _ (by linarith [hu.2]), hz₀]
      simp
  set u₀ := Real.sqrt (1 + ε / 4)
  have hu₀sq : u₀ ^ 2 = 1 + ε / 4 := Real.sq_sqrt (by linarith)
  have hu₀ : u₀ ∈ Ico (1 : ℝ) 2 := by
    constructor <;> nlinarith [Real.sqrt_nonneg (1 + ε / 4)]
  have hq₀ : E₁.cutHeight φ ε (p u₀) = 0 ∧ E₁.cutSign φ (p u₀) = 0 := by
    refine ⟨?_, (hp u₀ hu₀).2⟩
    rw [(hp u₀ hu₀).1, hu₀sq]
    ring
  have hpcont : Continuous p := continuous_toSphereThree.comp
    (hX.isOpenEmbedding.continuous.comp (by fun_prop))
  have hcl : p u₀ ∈ closure G.regular := by
    refine hpcont.continuousWithinAt.mem_closure (s := Ioo u₀ 2) ?_ fun u hu => ?_
    · rw [closure_Ioo hu₀.2.ne]
      exact left_mem_Icc.2 hu₀.2.le
    rw [hreg']
    show 0 < E₁.cutHeight φ ε (p u)
    rw [(hp u ⟨hu₀.1.trans hu.1.le, hu.2⟩).1]
    nlinarith [hu.1, hu₀.1, mul_self_nonneg (u - u₀)]
  have hcont : ContinuousOn D G.regular := fun r hr =>
    tendsto_nhds_of_eventually_eq (hloc r hr)
  have : (𝓝[G.regular] p u₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨r, hr, hrm⟩ := ((hedge0 _ hq₀.1 hq₀.2).and self_mem_nhdsWithin).exists
  exact (hpc.constant hcont hq hrm).trans hr

end FarFloer.FibredDetection

end
