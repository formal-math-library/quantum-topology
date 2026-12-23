/-
One full twist of the chart of a leaf, and the Y-clasper with twisted leaves in the 3-sphere.
-/
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.TorusY.Charts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# One full twist of the chart of a leaf

In the half of the chart of a leaf away from the band, every half plane bounded by the vertical
axis meets the core of the standard solid torus once.  A *fibrewise multiplication* multiplies,
in each of these half planes, the displacement from that point by a complex number depending
only on the half plane.  For the multiplier `Clasper.twistMultiplier`, which is `1` on the half
planes near the band and makes one full turn about the point on the half planes opposite to it,
this is the twist `Clasper.leafTwist`: a diffeomorphism of the chart domain onto a part of it
which fixes the core and the band and changes the framing of the core by one.

## Main definitions and results

* `Clasper.fibrewiseMul`, `Clasper.leafTwist`: the multiplication and the twist.
* `Clasper.leafTwist_mem`, `Clasper.injOn_leafTwist`, `Clasper.contMDiffOn_leafTwist`,
  `Clasper.preservesAt_leafTwist`: the twist is an orientation preserving smooth embedding of
  the chart domain of a leaf into itself.
* `Clasper.leafTwist_stdTube_zero`: it fixes the core.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The half planes about the axis of a leaf -/

/-- The direction of a point of the plane, seen from the origin. -/
def planeDirection (ζ : ℂ) : ℂ := ζ / (‖ζ‖ : ℂ)

/-- The direction of a point other than the origin has norm `1`. -/
theorem norm_planeDirection {ζ : ℂ} (h : ζ ≠ 0) : ‖planeDirection ζ‖ = 1 := by
  rw [planeDirection, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.2 h)]

/-- A point is its norm times its direction. -/
theorem norm_mul_planeDirection {ζ : ℂ} (h : ζ ≠ 0) : (‖ζ‖ : ℂ) * planeDirection ζ = ζ :=
  mul_div_cancel₀ ζ (by exact_mod_cast norm_ne_zero_iff.2 h)

/-- A positive multiple of a unit vector has that vector as its direction. -/
theorem planeDirection_mul {e : ℂ} (he : ‖e‖ = 1) {c : ℝ} (hc : 0 < c) :
    planeDirection ((c : ℂ) * e) = e := by
  rw [planeDirection, norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
  exact mul_div_cancel_left₀ e (by exact_mod_cast hc.ne')

/-- The real part of the direction of a point. -/
theorem planeDirection_re (ζ : ℂ) : (planeDirection ζ).re = ζ.re / ‖ζ‖ :=
  Complex.div_ofReal_re ζ ‖ζ‖

/-- The imaginary part of the direction of a point. -/
theorem planeDirection_im (ζ : ℂ) : (planeDirection ζ).im = ζ.im / ‖ζ‖ :=
  Complex.div_ofReal_im ζ ‖ζ‖

/-- The distance from the origin at which the ray in the direction `e` meets the circle of
radius `2` about the point `1`. -/
def rayRadius (e : ℂ) : ℝ := e.re + Real.sqrt (4 - e.im ^ 2)

/-- The height of the core over the point at which the ray in the direction `e` meets the circle
of radius `2` about the point `1`. -/
def rayHeight (e : ℂ) : ℝ := -(((rayRadius e : ℂ) * e - 1) ^ 3).im / 32

/-- The coordinates of a unit vector. -/
theorem re_sq_add_im_sq {e : ℂ} (he : ‖e‖ = 1) : e.re ^ 2 + e.im ^ 2 = 1 := by
  have h := Complex.sq_norm e
  rw [he, Complex.normSq_apply] at h
  linarith

/-- The meeting point of a ray lies on the circle. -/
theorem norm_rayRadius_mul_sub_one {e : ℂ} (he : ‖e‖ = 1) :
    ‖(rayRadius e : ℂ) * e - 1‖ = 2 := by
  have h1 := re_sq_add_im_sq he
  have hs := Real.sq_sqrt (show 0 ≤ 4 - e.im ^ 2 by nlinarith)
  have h2 := Complex.sq_norm ((rayRadius e : ℂ) * e - 1)
  rw [Complex.normSq_apply] at h2
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.one_re, Complex.one_im, sub_zero] at h2
  have h3 : (rayRadius e - e.re) ^ 2 = 4 - e.im ^ 2 := by
    rw [rayRadius, add_sub_cancel_left]
    exact hs
  have h4 : ‖(rayRadius e : ℂ) * e - 1‖ ^ 2 = 2 ^ 2 := by
    rw [h2]
    linear_combination h3 + (rayRadius e ^ 2 - 1) * h1
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h4

/-- The height of the core is at most `1/4` in absolute value. -/
theorem abs_rayHeight_le {e : ℂ} (he : ‖e‖ = 1) : |rayHeight e| ≤ 1 / 4 := by
  have h := Complex.abs_im_le_norm (((rayRadius e : ℂ) * e - 1) ^ 3)
  rw [norm_pow, norm_rayRadius_mul_sub_one he] at h
  rw [rayHeight, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  linarith

/-- On the rays which point away from the band and are within half a right angle's cosine of the
axis, the circle is met between the distances `93/100` and `23/20`. -/
theorem rayRadius_bounds {e : ℂ} (he : ‖e‖ = 1) (hre : e.re < 0) (him : |e.im| ≤ 1 / 2) :
    93 / 100 ≤ rayRadius e ∧ rayRadius e ≤ 23 / 20 := by
  have h1 := re_sq_add_im_sq he
  obtain ⟨h2, h3⟩ := abs_le.1 him
  have hs := Real.sq_sqrt (show 0 ≤ 4 - e.im ^ 2 by nlinarith)
  have hs0 := Real.sqrt_nonneg (4 - e.im ^ 2)
  have h4 : e.im ^ 2 ≤ 1 / 4 := by nlinarith
  have h5 : 193 / 100 ≤ Real.sqrt (4 - e.im ^ 2) := by nlinarith
  have h6 : Real.sqrt (4 - e.im ^ 2) ≤ 2 := by nlinarith
  have h7 : -1 ≤ e.re := by nlinarith
  have h8 : e.re ≤ -(43 / 50) := by nlinarith
  unfold rayRadius
  constructor <;> linarith

/-! ### Fibrewise multiplications -/

/-- The displacement of a point from the core, in its half plane about the vertical axis: the
distance from the axis and the height, less those of the point of the core. -/
def rayDisplacement (p : ℝ × ℂ) : ℂ :=
  ⟨‖p.2‖ - rayRadius (planeDirection p.2), p.1 - rayHeight (planeDirection p.2)⟩

/-- The map which multiplies, in each half plane about the vertical axis, the displacement from
the core by the value of `m` at the sine of the angle of the half plane. -/
def fibrewiseMul (m : ℝ → ℂ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (rayHeight (planeDirection p.2) + (m (planeDirection p.2).im * rayDisplacement p).im,
    ((rayRadius (planeDirection p.2) + (m (planeDirection p.2).im * rayDisplacement p).re : ℝ) :
      ℂ) * planeDirection p.2)

/-- The multiplier `1` gives the identity off the axis. -/
theorem fibrewiseMul_of_eq_one {m : ℝ → ℂ} {p : ℝ × ℂ} (hp : p.2 ≠ 0)
    (hm : m (planeDirection p.2).im = 1) : fibrewiseMul m p = p := by
  rw [fibrewiseMul, hm, one_mul]
  refine Prod.ext ?_ ?_
  · exact add_sub_cancel _ _
  · show ((rayRadius (planeDirection p.2) + (‖p.2‖ - rayRadius (planeDirection p.2)) : ℝ) : ℂ) *
      planeDirection p.2 = p.2
    rw [add_sub_cancel, norm_mul_planeDirection hp]

/-- Two multiplications compose by multiplying the multipliers, as long as the first keeps the
half plane. -/
theorem fibrewiseMul_fibrewiseMul (m n : ℝ → ℂ) {p : ℝ × ℂ} (hp : p.2 ≠ 0)
    (hpos : 0 < rayRadius (planeDirection p.2) +
      (m (planeDirection p.2).im * rayDisplacement p).re) :
    fibrewiseMul n (fibrewiseMul m p) = fibrewiseMul (fun s => n s * m s) p := by
  set e := planeDirection p.2 with he
  set z := m e.im * rayDisplacement p with hz
  have hdir : planeDirection (fibrewiseMul m p).2 = e :=
    planeDirection_mul (norm_planeDirection hp) hpos
  have hnorm : ‖(fibrewiseMul m p).2‖ = rayRadius e + z.re := by
    show ‖((rayRadius e + z.re : ℝ) : ℂ) * e‖ = _
    rw [norm_mul, he, norm_planeDirection hp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  have hd : rayDisplacement (fibrewiseMul m p) = z := by
    rw [rayDisplacement, hnorm, hdir]
    apply Complex.ext
    · exact add_sub_cancel_left _ _
    · exact add_sub_cancel_left _ _
  show (rayHeight (planeDirection (fibrewiseMul m p).2) + _, _) = _
  rw [hdir, hd, hz, ← mul_assoc]
  rfl

/-- A fibrewise multiplication with a smooth multiplier is smooth off the axis. -/
theorem contDiffAt_fibrewiseMul {m : ℝ → ℂ} (hm : ContDiff ℝ ∞ m) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fibrewiseMul m) p := by
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) p := contDiffAt_snd.norm ℝ hp
  have he : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => planeDirection q.2) p := by
    have h : (fun q : ℝ × ℂ => planeDirection q.2) = fun q => (‖q.2‖⁻¹ : ℝ) • q.2 := by
      funext q
      rw [planeDirection, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    rw [h]
    exact (hn.inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_snd
  have hi : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (planeDirection q.2).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p he
  have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (planeDirection q.2).re) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p he
  have hpos : 0 < 4 - (planeDirection p.2).im ^ 2 := by
    have := re_sq_add_im_sq (norm_planeDirection hp)
    nlinarith
  have hR : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => rayRadius (planeDirection q.2)) p :=
    hr.add ((contDiffAt_const.sub (hi.pow 2)).sqrt hpos.ne')
  have hK : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => rayHeight (planeDirection q.2)) p :=
    ((Complex.imCLM.contDiff.contDiffAt.comp p
      ((((Complex.ofRealCLM.contDiff.contDiffAt.comp p hR).mul he).sub contDiffAt_const).pow
        3)).neg).div_const 32
  have hD : ContDiffAt ℝ ∞ rayDisplacement p := by
    have h : rayDisplacement = fun q => ((‖q.2‖ - rayRadius (planeDirection q.2) : ℝ) : ℂ) +
        ((q.1 - rayHeight (planeDirection q.2) : ℝ) : ℂ) * Complex.I := by
      funext q
      exact Complex.mk_eq_add_mul_I _ _
    rw [h]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hn.sub hR)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_fst.sub hK)).mul contDiffAt_const)
  have hz : ContDiffAt ℝ ∞
      (fun q : ℝ × ℂ => m (planeDirection q.2).im * rayDisplacement q) p :=
    (hm.contDiffAt.comp p hi).mul hD
  exact (hK.add (Complex.imCLM.contDiff.contDiffAt.comp p hz)).prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (hR.add (Complex.reCLM.contDiff.contDiffAt.comp p hz))).mul he)

/-! ### The multiplier -/

/-- The factor by which the twist shrinks the half planes: `1` from the sine `1/2` on, `1/8` up
to the sine `1/4`. -/
def twistFactor (s : ℝ) : ℝ :=
  1 / 8 + 7 / 8 * Real.smoothTransition ((s ^ 2 - 1 / 16) * (16 / 3))

/-- The angle by which the twist turns the half planes: `0` from the sine `1/4` on and a full
turn backwards up to the sine `-1/4`. -/
def twistAngle (s : ℝ) : ℝ := -(2 * Real.pi) * Real.smoothTransition ((1 / 4 - s) * 2)

/-- The multiplier of the twist. -/
def twistMultiplier (s : ℝ) : ℂ :=
  (twistFactor s : ℂ) * Complex.exp ((twistAngle s : ℂ) * Complex.I)

/-- The factor of the twist lies between `1/8` and `1`. -/
theorem twistFactor_mem (s : ℝ) : 1 / 8 ≤ twistFactor s ∧ twistFactor s ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((s ^ 2 - 1 / 16) * (16 / 3))
  have h1 := Real.smoothTransition.le_one ((s ^ 2 - 1 / 16) * (16 / 3))
  unfold twistFactor
  constructor <;> linarith

/-- Up to the sine `1/4` the twist shrinks by the factor `1/8`. -/
theorem twistFactor_of_abs_le {s : ℝ} (h : |s| ≤ 1 / 4) : twistFactor s = 1 / 8 := by
  rw [abs_le] at h
  rw [twistFactor, Real.smoothTransition.zero_of_nonpos (by nlinarith)]
  norm_num

/-- From the sine `1/2` on the twist does not shrink. -/
theorem twistFactor_of_le_abs {s : ℝ} (h : 1 / 2 ≤ |s|) : twistFactor s = 1 := by
  have h2 : 1 / 4 ≤ s ^ 2 := by nlinarith [sq_abs s]
  rw [twistFactor, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- From the sine `1/4` on the multiplier is the factor. -/
theorem twistMultiplier_of_le_abs {s : ℝ} (h : 1 / 4 ≤ |s|) :
    twistMultiplier s = twistFactor s := by
  rcases le_abs.1 h with h | h
  · rw [twistMultiplier, twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · rw [twistMultiplier, twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one,
      Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    push_cast
    rw [Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- From the sine `1/2` on the multiplier is `1`. -/
theorem twistMultiplier_eq_one {s : ℝ} (h : 1 / 2 ≤ |s|) : twistMultiplier s = 1 := by
  rw [twistMultiplier_of_le_abs (by linarith), twistFactor_of_le_abs h, Complex.ofReal_one]

/-- The multiplier does not vanish. -/
theorem twistMultiplier_ne_zero (s : ℝ) : twistMultiplier s ≠ 0 :=
  mul_ne_zero (by exact_mod_cast ((by norm_num : (0 : ℝ) < 1 / 8).trans_le
    (twistFactor_mem s).1).ne') (Complex.exp_ne_zero _)

/-- The absolute value of the multiplier is the factor. -/
theorem norm_twistMultiplier (s : ℝ) : ‖twistMultiplier s‖ = twistFactor s := by
  rw [twistMultiplier, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [(twistFactor_mem s).1])]

/-- The multiplier is smooth. -/
theorem contDiff_twistMultiplier : ContDiff ℝ ∞ twistMultiplier := by
  have hf : ContDiff ℝ ∞ twistFactor :=
    contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).mul
        contDiff_const)))
  have ha : ContDiff ℝ ∞ twistAngle :=
    contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const))
  exact (Complex.ofRealCLM.contDiff.comp hf).mul
    (((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const).cexp)

/-! ### The twist -/

/-- One full twist of the chart of a leaf about its core: the fibrewise multiplication by
`twistMultiplier` on the half away from the band, the identity on the other half. -/
def leafTwist (p : ℝ × ℂ) : ℝ × ℂ :=
  if p.2.re < 0 then fibrewiseMul twistMultiplier p else p

/-- The twist is the identity on the closed half next to the band. -/
theorem leafTwist_of_re_nonneg {p : ℝ × ℂ} (h : 0 ≤ p.2.re) : leafTwist p = p :=
  if_neg (not_lt.2 h)

/-- The twist fixes every point off the axis in the directions of sine at least `1/2`. -/
theorem leafTwist_of_norm_le {p : ℝ × ℂ} (hp : p.2 ≠ 0) (h : ‖p.2‖ ≤ 2 * |p.2.im|) :
    leafTwist p = p := by
  rcases lt_or_ge p.2.re 0 with hre | hre
  · rw [leafTwist, if_pos hre]
    refine fibrewiseMul_of_eq_one hp (twistMultiplier_eq_one ?_)
    rw [planeDirection_im, abs_div, abs_norm, le_div_iff₀ (norm_pos_iff.2 hp)]
    linarith
  · exact leafTwist_of_re_nonneg hre

/-- The twist fixes the box around the band. -/
theorem leafTwist_of_mem_stdStrip {p : ℝ × ℂ} (h : p ∈ stdStrip) : leafTwist p = p :=
  leafTwist_of_re_nonneg h.2.1.le

/-- A point of the chart domain of a leaf is off the axis. -/
theorem snd_ne_zero_of_mem_leafDomain {p : ℝ × ℂ} (hp : p ∈ leafDomain) : p.2 ≠ 0 := by
  intro h
  have h2 := hp.2
  rw [h, norm_zero] at h2
  norm_num at h2

/-- On the half away from the band the twist keeps the half planes and stays in the chart
domain: the key estimate. -/
theorem twist_bounds {p : ℝ × ℂ} (hp : p ∈ leafDomain) (hre : p.2.re < 0) :
    |rayHeight (planeDirection p.2) +
        (twistMultiplier (planeDirection p.2).im * rayDisplacement p).im| < 1 ∧
      2 / 5 < rayRadius (planeDirection p.2) +
        (twistMultiplier (planeDirection p.2).im * rayDisplacement p).re ∧
      rayRadius (planeDirection p.2) +
        (twistMultiplier (planeDirection p.2).im * rayDisplacement p).re < 3 := by
  have hp0 := snd_ne_zero_of_mem_leafDomain hp
  obtain ⟨hh, hr⟩ : |p.1| < 1 ∧ ‖p.2‖ < 3 := by
    rcases hp.1 with h | h
    · exact h
    · exact absurd h.2.1 (not_lt.2 hre.le)
  have hlo : 2 / 5 < ‖p.2‖ := hp.2
  set e := planeDirection p.2 with he
  have he1 : ‖e‖ = 1 := norm_planeDirection hp0
  have here : e.re < 0 := by
    rw [he, planeDirection_re]
    exact div_neg_of_neg_of_pos hre (norm_pos_iff.2 hp0)
  have hK := abs_le.1 (abs_rayHeight_le he1)
  rw [abs_lt] at hh ⊢
  rcases le_or_gt (1 / 2) |e.im| with hs | hs
  · rw [twistMultiplier_eq_one hs, one_mul]
    show (-1 < rayHeight e + (p.1 - rayHeight e) ∧ rayHeight e + (p.1 - rayHeight e) < 1) ∧
      2 / 5 < rayRadius e + (‖p.2‖ - rayRadius e) ∧ rayRadius e + (‖p.2‖ - rayRadius e) < 3
    rw [add_sub_cancel, add_sub_cancel]
    exact ⟨hh, hlo, hr⟩
  obtain ⟨hR1, hR2⟩ := rayRadius_bounds he1 here hs.le
  have hre' : (rayDisplacement p).re = ‖p.2‖ - rayRadius e := rfl
  have him' : (rayDisplacement p).im = p.1 - rayHeight e := rfl
  obtain ⟨hl1, hl2⟩ := twistFactor_mem e.im
  rcases le_or_gt (1 / 4) |e.im| with hs' | hs'
  · rw [twistMultiplier_of_le_abs hs', Complex.im_ofReal_mul, Complex.re_ofReal_mul, hre', him']
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  · set z := twistMultiplier e.im * rayDisplacement p with hz
    have hzn : ‖z‖ ≤ 43 / 100 := by
      rw [hz, norm_mul, norm_twistMultiplier, twistFactor_of_abs_le hs'.le]
      have h1 := Complex.norm_le_abs_re_add_abs_im (rayDisplacement p)
      have h2 : |(rayDisplacement p).re| ≤ 21 / 10 := by
        rw [hre', abs_le]
        constructor <;> linarith
      have h3 : |(rayDisplacement p).im| ≤ 5 / 4 := by
        rw [him', abs_le]
        constructor <;> linarith
      linarith
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hzn)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hzn)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The twist maps the chart domain of a leaf into itself, and keeps the two halves. -/
theorem leafTwist_mem {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    leafTwist p ∈ leafDomain ∧ ((leafTwist p).2.re < 0 ↔ p.2.re < 0) := by
  rcases lt_or_ge p.2.re 0 with hre | hre
  · rw [leafTwist, if_pos hre]
    obtain ⟨h1, h2, h3⟩ := twist_bounds hp hre
    have hp0 := snd_ne_zero_of_mem_leafDomain hp
    have hn : ‖(fibrewiseMul twistMultiplier p).2‖ = rayRadius (planeDirection p.2) +
        (twistMultiplier (planeDirection p.2).im * rayDisplacement p).re := by
      show ‖((_ : ℝ) : ℂ) * planeDirection p.2‖ = _
      rw [norm_mul, norm_planeDirection hp0, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    refine ⟨⟨Or.inl ⟨h1, hn.trans_lt h3⟩, h2.trans_eq hn.symm⟩, iff_of_true ?_ hre⟩
    show (((_ : ℝ) : ℂ) * planeDirection p.2).re < 0
    rw [Complex.re_ofReal_mul, planeDirection_re]
    exact mul_neg_of_pos_of_neg (by linarith)
      (div_neg_of_neg_of_pos hre (norm_pos_iff.2 hp0))
  · rw [leafTwist_of_re_nonneg hre]
    exact ⟨hp, Iff.rfl⟩

/-- The inverse of the multiplier undoes the twist on the half away from the band. -/
theorem fibrewiseMul_inv_leafTwist {p : ℝ × ℂ} (hp : p ∈ leafDomain) (hre : p.2.re < 0) :
    fibrewiseMul (fun s => (twistMultiplier s)⁻¹) (leafTwist p) = p := by
  have hp0 := snd_ne_zero_of_mem_leafDomain hp
  rw [leafTwist, if_pos hre, fibrewiseMul_fibrewiseMul _ _ hp0
    ((by norm_num : (0 : ℝ) < 2 / 5).trans (twist_bounds hp hre).2.1)]
  exact fibrewiseMul_of_eq_one hp0 (inv_mul_cancel₀ (twistMultiplier_ne_zero _))

/-- The twist is injective on the chart domain of a leaf. -/
theorem injOn_leafTwist : InjOn leafTwist leafDomain := by
  intro p hp q hq h
  have hiff : p.2.re < 0 ↔ q.2.re < 0 := by
    rw [← (leafTwist_mem hp).2, ← (leafTwist_mem hq).2, h]
  rcases lt_or_ge p.2.re 0 with hre | hre
  · rw [← fibrewiseMul_inv_leafTwist hp hre, ← fibrewiseMul_inv_leafTwist hq (hiff.1 hre), h]
  · rwa [leafTwist_of_re_nonneg hre,
      leafTwist_of_re_nonneg (not_lt.1 fun h' => not_lt.2 hre (hiff.2 h'))] at h

/-- Near a point of the chart domain outside the half away from the band the twist is the
identity. -/
theorem eventually_leafTwist_eq_self {p : ℝ × ℂ} (hp : p ∈ leafDomain) (hre : 0 ≤ p.2.re) :
    leafTwist =ᶠ[𝓝 p] id := by
  have hp0 := snd_ne_zero_of_mem_leafDomain hp
  rcases hre.lt_or_eq with h | h
  · filter_upwards [(isOpen_lt continuous_const (Complex.continuous_re.comp
        continuous_snd)).mem_nhds
      (show (0 : ℝ) < (Complex.re ∘ Prod.snd) p from h)] with q hq
    exact leafTwist_of_re_nonneg (le_of_lt hq)
  · have h2 : ‖p.2‖ < 2 * |p.2.im| := by
      have h3 := Complex.norm_le_abs_re_add_abs_im p.2
      rw [← h, abs_zero, zero_add] at h3
      have h4 := norm_pos_iff.2 hp0
      linarith
    have ho : IsOpen {q : ℝ × ℂ | ‖q.2‖ < 2 * |q.2.im| ∧ q.2 ≠ 0} :=
      IsOpen.and (isOpen_lt (f := fun q : ℝ × ℂ => ‖q.2‖) (g := fun q : ℝ × ℂ => 2 * |q.2.im|)
        (by fun_prop) (by fun_prop))
        (isOpen_ne_fun (f := fun q : ℝ × ℂ => q.2) (g := fun _ => (0 : ℂ)) (by fun_prop)
          continuous_const)
    filter_upwards [ho.mem_nhds ⟨h2, hp0⟩] with q hq
    exact leafTwist_of_norm_le hq.2 hq.1.le

/-- In the half away from the band the twist is the fibrewise multiplication nearby. -/
theorem eventually_leafTwist_eq_fibrewiseMul {p : ℝ × ℂ} (hre : p.2.re < 0) :
    leafTwist =ᶠ[𝓝 p] fibrewiseMul twistMultiplier := by
  filter_upwards [(isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const).mem_nhds
    (show (Complex.re ∘ Prod.snd) p < (0 : ℝ) from hre)] with q hq
  exact if_pos hq

/-- The twist is smooth on the chart domain of a leaf. -/
theorem contDiffAt_leafTwist {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    ContDiffAt ℝ ∞ leafTwist p := by
  rcases lt_or_ge p.2.re 0 with hre | hre
  · exact (contDiffAt_fibrewiseMul contDiff_twistMultiplier
      (snd_ne_zero_of_mem_leafDomain hp)).congr_of_eventuallyEq
        (eventually_leafTwist_eq_fibrewiseMul hre)
  · exact contDiffAt_id.congr_of_eventuallyEq (eventually_leafTwist_eq_self hp hre)

/-- The twist is smooth on the chart domain of a leaf. -/
theorem contMDiffOn_leafTwist :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ leafTwist leafDomain :=
  fun _ hp => (contDiffAt_leafTwist hp).contMDiffAt.contMDiffWithinAt

/-- The twist preserves the orientation at every point of the chart domain of a leaf. -/
theorem preservesAt_leafTwist {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) leafTwist
      p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  -- the Jacobian determinant is continuous and vanishes nowhere on the connected domain
  have hne : ∀ q ∈ leafDomain, (fderiv ℝ leafTwist q).det ≠ 0 := by
    intro q hq
    rcases lt_or_ge q.2.re 0 with hre | hre
    · have hq0 := snd_ne_zero_of_mem_leafDomain hq
      have hmem := leafTwist_mem hq
      have hinv : ContDiff ℝ ∞ fun s => (twistMultiplier s)⁻¹ :=
        contDiff_twistMultiplier.inv twistMultiplier_ne_zero
      have hg : HasFDerivAt (fibrewiseMul fun s => (twistMultiplier s)⁻¹)
          (fderiv ℝ (fibrewiseMul fun s => (twistMultiplier s)⁻¹) (leafTwist q)) (leafTwist q) :=
        ((contDiffAt_fibrewiseMul hinv (snd_ne_zero_of_mem_leafDomain hmem.1)).differentiableAt
          (by simp)).hasFDerivAt
      have hf : HasFDerivAt leafTwist (fderiv ℝ leafTwist q) q :=
        ((contDiffAt_leafTwist hq).differentiableAt (by simp)).hasFDerivAt
      have heq : (fibrewiseMul (fun s => (twistMultiplier s)⁻¹) ∘ leafTwist) =ᶠ[𝓝 q] id := by
        filter_upwards [isOpen_leafDomain.mem_nhds hq,
          (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const).mem_nhds
            (show (Complex.re ∘ Prod.snd) q < (0 : ℝ) from hre)] with x hx hxre
        exact fibrewiseMul_inv_leafTwist hx hxre
      have hcomp := (hg.comp q hf).congr_of_eventuallyEq heq.symm
      have h1 := hcomp.unique (hasFDerivAt_id q)
      intro h0
      have h2 := congrArg (fun L : (ℝ × ℂ) →L[ℝ] ℝ × ℂ => L.det) h1
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] at h2
      rw [ContinuousLinearMap.det] at h0
      rw [h0, mul_zero] at h2
      exact zero_ne_one h2
    · rw [(eventually_leafTwist_eq_self hq hre).fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]
  have hcont : ContinuousOn (fun q => (fderiv ℝ leafTwist q).det) leafDomain :=
    (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := ℝ × ℂ)).comp_continuousOn
      ((contMDiffOn_iff_contDiffOn.1 contMDiffOn_leafTwist).continuousOn_fderiv_of_isOpen
        isOpen_leafDomain (by simp))
  have hone : ((0 : ℝ), (1 : ℂ)) ∈ leafDomain := by
    refine ⟨Or.inl ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  have hval : (fderiv ℝ leafTwist ((0 : ℝ), (1 : ℂ))).det = 1 := by
    rw [(eventually_leafTwist_eq_self hone (by norm_num)).fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hneg
  obtain ⟨q, hq, hq0⟩ := TorusY.isPreconnected_leafDomain.intermediate_value hp hone hcont
    ⟨not_lt.1 hneg, hval.symm ▸ zero_le_one⟩
  exact hne q hq hq0

/-- The twist fixes the core of the standard solid torus. -/
theorem leafTwist_stdTube_zero (t : ℝ) : leafTwist (stdTube (t, 0)) = stdTube (t, 0) := by
  rcases lt_or_ge (stdTube (t, (0 : ℂ))).2.re 0 with hre | hre
  · set p := stdTube (t, (0 : ℂ)) with hp
    have hp0 : p.2 ≠ 0 := fun h => by simp [h] at hre
    set e := planeDirection p.2 with he
    have he1 : ‖e‖ = 1 := norm_planeDirection hp0
    have hexp : p.2 - 1 = 2 * Complex.exp ((t : ℂ) * Complex.I) := by
      rw [hp, stdTube_snd_sub_one]
      simp
    have hn : ‖p.2‖ = rayRadius e := by
      have h2 : ‖p.2 - 1‖ = 2 := by
        rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        simp
      have h3 := Complex.sq_norm (p.2 - 1)
      rw [h2, Complex.normSq_apply] at h3
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h3
      have h4 := congrArg Complex.re (norm_mul_planeDirection hp0)
      have h5 := congrArg Complex.im (norm_mul_planeDirection hp0)
      rw [Complex.re_ofReal_mul, ← he] at h4
      rw [Complex.im_ofReal_mul, ← he] at h5
      have h6 := re_sq_add_im_sq he1
      have h7 : (‖p.2‖ - e.re) ^ 2 = Real.sqrt (4 - e.im ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith)]
        rw [← h4, ← h5] at h3
        linear_combination -h3 - (‖p.2‖ ^ 2 - 1) * h6
      have h8 : e.re < 0 := by
        rw [he, planeDirection_re]
        exact div_neg_of_neg_of_pos hre (norm_pos_iff.2 hp0)
      have h9 := (pow_left_inj₀ (by linarith [norm_nonneg p.2]) (Real.sqrt_nonneg _) two_ne_zero).1
        h7
      rw [rayRadius]
      linarith
    have hh : p.1 = rayHeight e := by
      rw [rayHeight, ← hn, he, norm_mul_planeDirection hp0, hexp, im_two_mul_exp_pow_three, hp]
      show -(Real.sin (3 * t) / 4) - (0 : ℂ).im / 20 = _
      rw [Complex.zero_im]
      ring
    have hd : rayDisplacement p = 0 := by
      rw [rayDisplacement, ← he, hn, hh, sub_self, sub_self]
      rfl
    rw [leafTwist, if_pos hre, fibrewiseMul, ← he, hd, mul_zero]
    refine Prod.ext ?_ ?_
    · rw [Complex.zero_im, add_zero, ← hh]
    · show ((rayRadius e + (0 : ℂ).re : ℝ) : ℂ) * e = p.2
      rw [Complex.zero_re, add_zero, ← hn, he, norm_mul_planeDirection hp0]
  · exact leafTwist_of_re_nonneg hre

end Clasper
