/-
A torus compressed along one of its circles by two parallels of a disc.
-/
import Canon.Lemmas.DiscEmbedding.Good.CompressedTorus.Band
import Canon.Lemmas.DiscEmbedding.Good.CompressedTorus.Hole
import Canon.Lemmas.DiscEmbedding.Good.CompressedTorus.Regular
import Canon.Lemmas.DiscEmbedding.Grope.TorusLoops
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Compressed tori

A framed torus, less a small disc about a point, compressed along the circle `y = 1 / 2` by two
parallels of an immersed disc bounded by a parallel of that circle, is an immersed disc bounded by
the small circle, with the germ of the torus at it.  The framing of the disc on the circle may be
any: the band by which the circle climbs to the disc is turned.

The disc is parametrised by the sphere with poles `± i π c` and puncture `∞`: near the puncture
the torus coordinate is `c / p`, near the poles the two parallels are entered.

## Main results

* `DiscEmbedding.exists_compressedTorus`: the compressed torus, thickened, with its rim and the
  places where its core runs.
-/

open Set Filter Metric Function Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding

/-- The cylinder coordinate of the sphere with poles `± i π c`, as a point of the punctured
plane. -/
def sphereRatio (c : ℝ) (p : ℂ) : ℂ :=
  (p + I * (Real.pi * c : ℝ)) / (p - I * (Real.pi * c : ℝ))

/-- The factor carrying the cylinder coordinate into the disc at the top of the band. -/
def wallScale (e η₀ : ℝ) : ℝ := Real.exp (2 * Real.pi * (1 / 2 - e / 2 + η₀))

/-- The turn by which the fibre next to the puncture makes up for that of the band. -/
def holeTwist (j : ℤ) (c : ℝ) (u : ℂ) : ℂ :=
  exp ((turnAngle j (holeCoord c u).re * (1 - holeBlend u) : ℝ) * I)

/-- The coordinates of the torus near the puncture. -/
def holeParam (j : ℤ) (c : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (holeCoord c q.1⁻¹, holeTwist j c q.1⁻¹ * q.2)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The compressed torus near the middle of the sphere. -/
def innerDisc (R E : ℂ × ℂ → M) (j : ℤ) (N e η₀ c : ℝ) (q : ℂ × ℂ) : M :=
  if wallScale e η₀ * ‖q.1 + I * (Real.pi * c : ℝ)‖ < ‖q.1 - I * (Real.pi * c : ℝ)‖ then
    E (wallScale e η₀ * sphereRatio c q.1, -(e / 4 : ℝ) + I * q.2)
  else if wallScale e η₀ * ‖q.1 - I * (Real.pi * c : ℝ)‖ < ‖q.1 + I * (Real.pi * c : ℝ)‖ then
    E (wallScale e η₀ * conj (sphereRatio (-c) q.1), (e / 4 : ℝ) + I * conj q.2)
  else R (bandMap j (η₀ / 2) N e (log (sphereRatio c q.1) / (2 * Real.pi * I), q.2))

/-- The compressed torus. -/
def compressedDisc (R E : ℂ × ℂ → M) (j : ℤ) (N e η₀ c : ℝ) (q : ℂ × ℂ) : M :=
  if ‖q.1‖ < 1 / 4 then innerDisc R E j N e η₀ c q
  else R (bandMap j (η₀ / 2) N e (holeParam j c q))

/-- The norm of a cylinder coordinate is read from the height. -/
theorem norm_exp_two_pi_I_mul (ζ : ℂ) :
    ‖exp (2 * Real.pi * I * ζ)‖ = Real.exp (-(2 * Real.pi * ζ.im)) := by
  rw [norm_exp]
  congr 1
  simp [mul_assoc]

/-- The other orientation of the cylinder coordinate is the inverse. -/
theorem sphereRatio_neg (c : ℝ) (p : ℂ) : sphereRatio (-c) p = (sphereRatio c p)⁻¹ := by
  rw [sphereRatio, sphereRatio, inv_div]
  congr 1 <;> push_cast <;> ring

/-- The cylinder coordinate as a function is smooth off its pole, with nonzero derivative. -/
theorem hasDerivAt_sphereRatio {c : ℝ} {p : ℂ} (hp : p - I * (Real.pi * c : ℝ) ≠ 0) :
    HasDerivAt (sphereRatio c)
      (-(2 * (I * (Real.pi * c : ℝ))) / (p - I * (Real.pi * c : ℝ)) ^ 2) p := by
  refine (((hasDerivAt_id' p).add_const _).fun_div ((hasDerivAt_id' p).sub_const _)
    hp).congr_deriv ?_
  ring

/-- The cylinder coordinate is smooth off its pole. -/
theorem eventually_contDiffAt_sphereRatio {c : ℝ} {p : ℂ}
    (hp : p - I * (Real.pi * c : ℝ) ≠ 0) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ (sphereRatio c) x := by
  filter_upwards [((hasDerivAt_id' p).sub_const (I * (Real.pi * c : ℝ))).continuousAt.eventually_ne
    hp] with x hx
  have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => y + I * (Real.pi * c : ℝ)) x :=
    contDiffAt_id.add contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun y : ℂ => y - I * (Real.pi * c : ℝ)) x :=
    contDiffAt_id.sub contDiffAt_const
  show ContDiffAt ℝ ∞ (fun y : ℂ =>
    (y + I * (Real.pi * c : ℝ)) / (y - I * (Real.pi * c : ℝ))) x
  simp only [div_eq_mul_inv]
  exact h1.mul (h2.inv hx)

/-- The height of a cylinder coordinate compares the distances from the poles. -/
theorem exp_mul_norm_lt_iff {c a : ℝ} {p ζ : ℂ}
    (h : exp (2 * Real.pi * I * ζ) = sphereRatio c p) :
    (Real.exp (2 * Real.pi * a) * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖ ↔
      a < ζ.im) ∧
    (Real.exp (2 * Real.pi * a) * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖ ↔
      ζ.im < -a) := by
  have h0 := h ▸ exp_ne_zero (2 * Real.pi * I * ζ)
  rw [sphereRatio, div_ne_zero_iff] at h0
  have hm := norm_pos_iff.2 h0.2
  have hn : ‖p + I * (Real.pi * c : ℝ)‖ =
      Real.exp (-(2 * Real.pi * ζ.im)) * ‖p - I * (Real.pi * c : ℝ)‖ := by
    rw [← norm_exp_two_pi_I_mul, h, sphereRatio, norm_div, div_mul_cancel₀ _ hm.ne']
  rw [hn, ← mul_assoc, ← Real.exp_add, mul_lt_iff_lt_one_left hm, Real.exp_lt_one_iff,
    mul_lt_mul_iff_left₀ hm, Real.exp_lt_exp]
  constructor <;> constructor <;> intro h <;> nlinarith [Real.pi_pos]

/-- A nonzero complex derivative gives an injective real differential. -/
theorem injective_fderiv_of_hasDerivAt {f : ℂ → ℂ} {d p : ℂ} (h : HasDerivAt f d p)
    (hd : d ≠ 0) : Injective (fderiv ℝ f p) := by
  rw [h.complexToReal_fderiv.fderiv]
  intro a b hab
  simpa [hd] using hab

section Construction

variable {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R) (N : ℝ) {E : ℂ × ℂ → M} {rE η₀ ε : ℝ}
  {j : ℤ} {e c : ℝ}

include hR in
/-- Two parameters with one cylinder coordinate give one point of the band. -/
theorem band_congr {h : ℝ} {ζ ζ' : ℂ}
    (hexp : exp (2 * Real.pi * I * ζ) = exp (2 * Real.pi * I * ζ')) (v : ℂ) :
    R (bandMap j h N e (ζ, v)) = R (bandMap j h N e (ζ', v)) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hexp
  have hz : ζ = ζ' + n := by
    apply mul_left_cancel₀ two_pi_I_ne_zero
    rw [hn]
    ring
  rw [hz, bandMap_add_int j h N e (ζ', v) n]
  exact hR.apply_add (mem_gaussLattice.2 ⟨⟨n, by simp⟩, 0, by simp⟩) _ _

variable (hη₀ : 0 < η₀) (hε : 0 < ε)
  (hcollar : ∀ ζ v : ℂ, |ζ.im| < ε → ‖v‖ < ε → E (exp (2 * Real.pi * I * ζ), v) =
    R (⟨ζ.re, 1 / 2 + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).re⟩,
      ⟨N + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).im, η₀ + ζ.im⟩))
  (he : 0 < e) (he1 : e < 1 / 2) (heh : e < η₀ / 4)

include hR hcollar he he1 heh in
/-- At its top the band is the collar of one parallel of the disc. -/
theorem band_eq_disc {ζ v : ℂ} (hζ : |ζ.im - (1 / 2 - e / 2 + η₀)| < min ε (η₀ / 2))
    (hv : ‖-((e / 4 : ℝ) : ℂ) + I * v‖ < ε) :
    R (bandMap j (η₀ / 2) N e (ζ, v)) =
      E (wallScale e η₀ * exp (2 * Real.pi * I * ζ), -(e / 4 : ℝ) + I * v) := by
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hζ
  have h3 := abs_lt.1 h2
  rw [bandMap_of_wall (by linarith) he (by linarith) (by linarith) (by linarith)]
  have := hcollar ⟨ζ.re, ζ.im - (1 / 2 - e / 2 + η₀)⟩ _ h1 hv
  have hexp : exp (2 * Real.pi * I * ⟨ζ.re, ζ.im - (1 / 2 - e / 2 + η₀)⟩) =
      wallScale e η₀ * exp (2 * Real.pi * I * ζ) := by
    rw [wallScale, ofReal_exp, ← exp_add]
    congr 1
    apply Complex.ext <;> simp
    all_goals ring
  rw [hexp] at this
  rw [this]
  refine Eq.trans ?_ (hR.apply_add (l := I) (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩) _ _)
  congr 1
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring

omit [TopologicalSpace M] in
include hcollar he he1 heh in
/-- At its other top the band is the collar of the other parallel of the disc. -/
theorem band_eq_disc' {ζ v : ℂ} (hζ : |ζ.im + (1 / 2 - e / 2 + η₀)| < min ε (η₀ / 2))
    (hv : ‖((e / 4 : ℝ) : ℂ) + I * conj v‖ < ε) :
    R (bandMap j (η₀ / 2) N e (ζ, v)) =
      E (wallScale e η₀ * conj (exp (-(2 * Real.pi * I * ζ))),
        (e / 4 : ℝ) + I * conj v) := by
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hζ
  have h3 := abs_lt.1 h2
  rw [bandMap_of_wall' (by linarith) he (by linarith) (by linarith) (by linarith)]
  have := hcollar ⟨ζ.re, -ζ.im - (1 / 2 - e / 2 + η₀)⟩ _
    (by rw [show -ζ.im - (1 / 2 - e / 2 + η₀) = -(ζ.im + (1 / 2 - e / 2 + η₀)) by ring,
      abs_neg]; exact h1) hv
  have hexp : exp (2 * Real.pi * I * ⟨ζ.re, -ζ.im - (1 / 2 - e / 2 + η₀)⟩) =
      wallScale e η₀ * conj (exp (-(2 * Real.pi * I * ζ))) := by
    rw [wallScale, ofReal_exp, ← exp_conj, ← exp_add]
    congr 1
    apply Complex.ext <;> simp
    all_goals ring
  rw [hexp] at this
  rw [this]
  congr 1
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  all_goals ring

variable (hc : 0 < c) (hcπ : Real.pi * c < 1 / 100) (hce : c < e / 2)
  (hce' : 10 * c < 1 / 2 - e / 2)
  (hH : ∀ u ∈ ball (0 : ℂ) 9, ContDiffAt ℝ ∞ (holeCoord c) u ∧
    Injective (fderiv ℝ (holeCoord c) u) ∧ ‖holeCoord c u‖ ≤ 10 * c ∧
      (1 < ‖u‖ → c < ‖holeCoord c u‖))

include hη₀ he he1 in
/-- The scale is above two. -/
theorem two_le_wallScale : 2 ≤ wallScale e η₀ := by
  have hb : 1 / 4 ≤ 1 / 2 - e / 2 + η₀ := by linarith
  have := Real.add_one_le_exp (2 * Real.pi * (1 / 2 - e / 2 + η₀))
  rw [wallScale]
  nlinarith [Real.two_le_pi]

include hη₀ he he1 hc hcπ in
/-- Away from the poles the two parallels are not entered. -/
theorem not_cap {p : ℂ} (hp : 1 / 8 < ‖p‖) :
    ¬wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖ ∧
      ¬wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖ := by
  have hA : ‖I * ((Real.pi * c : ℝ) : ℂ)‖ = Real.pi * c := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_of_nonneg (by positivity)]
  have h1 := norm_sub_le_norm_add p (I * ((Real.pi * c : ℝ) : ℂ))
  have h2 := norm_sub_norm_le p (I * ((Real.pi * c : ℝ) : ℂ))
  have h3 := norm_add_le p (I * ((Real.pi * c : ℝ) : ℂ))
  have h4 := norm_sub_le p (I * ((Real.pi * c : ℝ) : ℂ))
  rw [hA] at h1 h2 h3 h4
  have hk := two_le_wallScale hη₀ he he1
  constructor <;> intro h <;> nlinarith

include hR hη₀ he he1 hc hcπ in
/-- The two descriptions agree round the middle. -/
theorem innerDisc_eq_outer {q : ℂ × ℂ} (h1 : 1 / 8 < ‖q.1‖) (h2 : ‖q.1‖ < 1 / 2) :
    innerDisc R E j N e η₀ c q = R (bandMap j (η₀ / 2) N e (holeParam j c q)) := by
  obtain ⟨hn, hn'⟩ := not_cap hη₀ he he1 hc hcπ h1
  have hu : 2 < ‖q.1⁻¹‖ := by
    rw [norm_inv, lt_inv_comm₀ (by norm_num) (by linarith)]
    linarith
  have hu9 : ‖q.1⁻¹‖ < 9 := by
    rw [norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsq : 4 ≤ normSq q.1⁻¹ := by rw [← Complex.sq_norm]; nlinarith
  have hsmall : ‖((Real.pi * c : ℝ) : ℂ) * I * q.1⁻¹‖ < 1 := by
    rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hc.le) (norm_nonneg q.1⁻¹)]
  have hp : q.1 ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [innerDisc, if_neg hn, if_neg hn', holeParam, holeTwist, holeBlend_eq_one hsq,
    holeCoord_of_ge hsq, sub_self, mul_zero, ofReal_zero, zero_mul, exp_zero, one_mul]
  refine band_congr hR N ?_ _
  rw [exp_holeLog hsmall, mul_div_cancel₀ _ two_pi_I_ne_zero]
  have hden : q.1 - I * (Real.pi * c : ℝ) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    have := congrArg norm h
    rw [norm_mul, norm_I, one_mul, Complex.norm_of_nonneg (by positivity)] at this
    linarith
  have hnum : q.1 + I * (Real.pi * c : ℝ) ≠ 0 := by
    intro h
    have := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_mul, norm_I, one_mul, Complex.norm_of_nonneg (by positivity)] at this
    linarith
  rw [exp_log (show sphereRatio c q.1 ≠ 0 from div_ne_zero hnum hden), sphereRatio]
  field_simp

include hR he he1 heh hc hcπ in
/-- Next to the rim it is the torus. -/
theorem compressedDisc_rim {q : ℂ × ℂ} (hp : 3 / 4 < ‖q.1‖) (hv : ‖q.2‖ < η₀ / 32) :
    compressedDisc R E j N e η₀ c q = R ((c : ℂ) / q.1, (N : ℂ) + q.2) := by
  have hu : ‖q.1⁻¹‖ < 4 / 3 := by
    rw [norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsq : normSq q.1⁻¹ ≤ 2 := by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg q.1⁻¹]
  rw [compressedDisc, if_neg (by linarith), holeParam, holeTwist, holeBlend_eq_zero hsq,
    holeCoord_of_le hsq, sub_zero, mul_one]
  have him : |((c : ℂ) * q.1⁻¹).im| < 1 / 2 - e / 2 := by
    refine (abs_im_le_norm _).trans_lt ?_
    rw [norm_mul, Complex.norm_of_nonneg hc.le]
    nlinarith [Real.two_le_pi, norm_nonneg q.1⁻¹]
  set w := exp (((turnAngle j ((c : ℂ) * q.1⁻¹).re : ℝ) : ℂ) * I) * q.2 with hw
  have hwn : ‖w‖ = ‖q.2‖ := by rw [hw, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  rw [bandMap_eq_of_flat (by linarith) he (by linarith) him]
  · rw [hw, ← mul_assoc, ← exp_add, show -((turnAngle j ((c : ℂ) * q.1⁻¹).re : ℝ) : ℂ) * I +
      ((turnAngle j ((c : ℂ) * q.1⁻¹).re : ℝ) : ℂ) * I = 0 by ring, exp_zero, one_mul,
      div_eq_mul_inv]
    exact hR.apply_add (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩) _ _
  · have h2 : w.re * w.re + w.im * w.im = ‖q.2‖ ^ 2 := by
      rw [← hwn, Complex.sq_norm, normSq_apply]
    nlinarith [norm_nonneg q.2]

variable (hrE : 0 < rE) (hE : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ E (ball 0 2 ×ˢ ball 0 rE))
  (hEb : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) rE, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J E q))
  (hEi : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) rE, E q ∈ J.interior M)
  (herE : e / 4 < rE) (heε : e / 4 < ε)

include hR he he1 heh in
/-- The band in regular parameters is regular. -/
theorem eventually_isRegularAt_band {φ : ℂ × ℂ → ℂ × ℂ} {p : ℂ}
    (hφ : ∀ᶠ q in 𝓝 (p, (0 : ℂ)), ContDiffAt ℝ ∞ φ q) (h2 : (φ (p, 0)).2 = 0)
    (hinj : Injective (fderiv ℝ φ (p, 0))) :
    ∀ᶠ q in 𝓝 (p, (0 : ℂ)),
      IsRegularAt J (R ∘ fun q => bandMap j (η₀ / 2) N e (φ q)) q := by
  have hb := contDiff_bandMap j (η₀ / 2) N e
  refine eventually_isRegularAt_comp isOpen_univ hR.contMDiff.contMDiffOn
    (fun q _ => hR.bijective_mfderiv q) (fun q _ => hR.mem_interior q)
    (hφ.mono fun q hq => hb.contDiffAt.comp q hq) (mem_univ _) ?_
  have hbi : Injective (fderiv ℝ (bandMap j (η₀ / 2) N e) (φ (p, 0))) := by
    rw [show φ (p, 0) = ((φ (p, 0)).1, (0 : ℂ)) from Prod.ext rfl h2]
    exact injective_fderiv_bandMap (by linarith) he (by linarith) (by linarith) _
  rw [show (fun q => bandMap j (η₀ / 2) N e (φ q)) = bandMap j (η₀ / 2) N e ∘ φ from rfl,
    fderiv_comp _ (hb.differentiable (by simp) _) (hφ.self_of_nhds.differentiableAt (by simp))]
  exact fun a b hab => hinj (hbi hab)

include hR he he1 heh hH in
/-- Outside the middle the compressed torus is regular near the core. -/
theorem eventually_isRegularAt_outer {p : ℂ} (hp2 : 1 / 2 ≤ ‖p‖) :
    ∀ᶠ q in 𝓝 (p, (0 : ℂ)), IsRegularAt J (compressedDisc R E j N e η₀ c) q := by
  have hp0 : p ≠ 0 := norm_pos_iff.1 (by linarith)
  have hu : p⁻¹ ∈ ball (0 : ℂ) 9 := by
    rw [mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hev : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ (fun x : ℂ => holeCoord c x⁻¹) x ∧
      ContDiffAt ℝ ∞ (fun x : ℂ => holeTwist j c x⁻¹) x := by
    filter_upwards [continuousAt_id.eventually_ne hp0,
      (continuousAt_inv₀ hp0).preimage_mem_nhds (isOpen_ball.mem_nhds hu)] with x hx hxu
    have h1 : ContDiffAt ℝ ∞ (fun x : ℂ => holeCoord c x⁻¹) x :=
      (hH _ hxu).1.comp x (contDiffAt_inv ℝ hx)
    refine ⟨h1, ?_⟩
    have h2 : ContDiffAt ℝ ∞ (fun x : ℂ => holeBlend x⁻¹) x :=
      contDiff_holeBlend.contDiffAt.comp x (contDiffAt_inv ℝ hx)
    exact ((ofRealCLM.contDiff.contDiffAt.comp x ((contDiffAt_const.mul
      ((reCLM.contDiff.contDiffAt.comp x h1).sub contDiffAt_const)).mul
        (contDiffAt_const.sub h2))).mul contDiffAt_const).cexp
  have hKid : (fun q : ℂ × ℂ => ((fun x : ℂ => holeCoord c x⁻¹) q.1,
      (0 : ℂ) + (fun x : ℂ => holeTwist j c x⁻¹) q.1 * ContinuousLinearMap.id ℝ ℂ q.2)) =
      holeParam j c := funext fun q => by simp [holeParam]
  have hd := eventually_contDiffAt_fibred (0 : ℂ) (ContinuousLinearMap.id ℝ ℂ)
    (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2)
  have hψi : Injective (fderiv ℝ (fun x : ℂ => holeCoord c x⁻¹) p) := by
    rw [show (fun x : ℂ => holeCoord c x⁻¹) = holeCoord c ∘ (·⁻¹) from rfl, fderiv_comp p
      ((hH _ hu).1.differentiableAt (by simp))
      (hasDerivAt_inv hp0).complexToReal_fderiv.differentiableAt]
    exact (hH _ hu).2.1.comp (injective_fderiv_of_hasDerivAt (hasDerivAt_inv hp0)
      (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hp0))))
  have hi := injective_fderiv_fibred (0 : ℂ) (ContinuousLinearMap.id ℝ ℂ)
    (hev.self_of_nhds.1.differentiableAt (by simp)) hψi
    (hev.self_of_nhds.2.differentiableAt (by simp)) (exp_ne_zero _) injective_id
  rw [hKid] at hd hi
  refine eventually_isRegularAt_congr
    (eventually_isRegularAt_band (j := j) hR N he he1 heh hd (by simp [holeParam]) hi) ?_
  filter_upwards [(continuous_fst.tendsto (p, (0 : ℂ))).eventually
    ((continuous_norm.tendsto p).eventually
      (eventually_gt_nhds (show (1 / 4 : ℝ) < ‖p‖ by linarith)))] with q hq
  exact if_neg (not_lt.2 hq.le)

include hc in
/-- The pole of the cylinder coordinate is not `0`. -/
theorem sphereAxis_ne_zero : I * ((Real.pi * c : ℝ) : ℂ) ≠ 0 :=
  mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (mul_ne_zero Real.pi_ne_zero hc.ne'))

include hη₀ he he1 hc hE hEb hEi herE in
/-- In the first parallel the compressed torus is regular near the core. -/
theorem eventually_isRegularAt_negCap {p : ℂ}
    (hneg : wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖) :
    ∀ᶠ q in 𝓝 (p, (0 : ℂ)), IsRegularAt J (innerDisc R E j N e η₀ c) q := by
  have hκ := two_le_wallScale hη₀ he he1
  have hden : p - I * (Real.pi * c : ℝ) ≠ 0 := fun h => by
    rw [h, norm_zero] at hneg
    nlinarith [norm_nonneg (p + I * (Real.pi * c : ℝ))]
  have hψ : ∀ᶠ x in 𝓝 p,
      ContDiffAt ℝ ∞ (fun x => (wallScale e η₀ : ℂ) * sphereRatio c x) x :=
    (eventually_contDiffAt_sphereRatio hden).mono fun x hx => contDiffAt_const.mul hx
  have hψi : Injective (fderiv ℝ (fun x => (wallScale e η₀ : ℂ) * sphereRatio c x) p) :=
    injective_fderiv_of_hasDerivAt ((hasDerivAt_sphereRatio hden).const_mul _)
      (mul_ne_zero (ofReal_ne_zero.2 (by linarith)) (div_ne_zero
        (neg_ne_zero.2 (mul_ne_zero two_ne_zero (sphereAxis_ne_zero hc))) (pow_ne_zero _ hden)))
  refine eventually_isRegularAt_congr (eventually_isRegularAt_comp
    (isOpen_ball.prod isOpen_ball) hE hEb hEi
    (eventually_contDiffAt_fibred (m := fun _ => I) (-((e / 4 : ℝ) : ℂ))
      (ContinuousLinearMap.id ℝ ℂ) hψ (Eventually.of_forall fun _ => contDiffAt_const)) ?_
    (injective_fderiv_fibred (m := fun _ => I) _ _ (hψ.self_of_nhds.differentiableAt (by simp))
      hψi (differentiableAt_const I) I_ne_zero injective_id)) ?_
  · refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_⟩
    · rw [norm_mul, sphereRatio, norm_div, Complex.norm_of_nonneg (by linarith), ← mul_div_assoc,
        div_lt_iff₀ (norm_pos_iff.2 hden)]
      linarith [norm_nonneg (p - I * (Real.pi * c : ℝ))]
    · simp only [map_zero, mul_zero, add_zero, norm_neg]
      rwa [Complex.norm_of_nonneg (by linarith)]
  · filter_upwards [(continuous_fst.tendsto (p, (0 : ℂ))).eventually ((isOpen_lt
      (f := fun x : ℂ => wallScale e η₀ * ‖x + I * (Real.pi * c : ℝ)‖)
      (g := fun x : ℂ => ‖x - I * (Real.pi * c : ℝ)‖) (by fun_prop)
      (by fun_prop)).mem_nhds hneg)] with q hq
    exact if_pos hq

include hη₀ he he1 hc hE hEb hEi herE in
/-- In the second parallel the compressed torus is regular near the core. -/
theorem eventually_isRegularAt_posCap {p : ℂ}
    (hpos : wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖) :
    ∀ᶠ q in 𝓝 (p, (0 : ℂ)), IsRegularAt J (innerDisc R E j N e η₀ c) q := by
  have hκ := two_le_wallScale hη₀ he he1
  have hden : p - I * ((Real.pi * -c : ℝ) : ℂ) ≠ 0 := fun h => by
    have h' : p + I * (Real.pi * c : ℝ) = 0 := by rw [← h]; push_cast; ring
    rw [h', norm_zero] at hpos
    nlinarith [norm_nonneg (p - I * (Real.pi * c : ℝ))]
  have hψ : ∀ᶠ x in 𝓝 p,
      ContDiffAt ℝ ∞ (fun x => (wallScale e η₀ : ℂ) * conj (sphereRatio (-c) x)) x :=
    (eventually_contDiffAt_sphereRatio hden).mono fun x hx => contDiffAt_const.mul
      (conjCLE.contDiff.contDiffAt.comp x hx)
  have hψi : Injective
      (fderiv ℝ (fun x => (wallScale e η₀ : ℂ) * conj (sphereRatio (-c) x)) p) := by
    have h1 := (hasDerivAt_sphereRatio hden).complexToReal_fderiv
    have h2 := ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p h1).const_mul (wallScale e η₀ : ℂ)
    rw [show (fun x => (wallScale e η₀ : ℂ) * conj (sphereRatio (-c) x)) =
      fun x => (wallScale e η₀ : ℂ) * ((conjCLE : ℂ →L[ℝ] ℂ) ∘ sphereRatio (-c)) x from rfl,
      h2.fderiv]
    have hd0 : -(2 * (I * ((Real.pi * -c : ℝ) : ℂ))) /
        (p - I * ((Real.pi * -c : ℝ) : ℂ)) ^ 2 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero (mul_ne_zero I_ne_zero
        (ofReal_ne_zero.2 (mul_ne_zero Real.pi_ne_zero (neg_ne_zero.2 hc.ne'))))))
        (pow_ne_zero _ hden)
    intro a b hab
    have := mul_left_cancel₀ (ofReal_ne_zero.2 (show wallScale e η₀ ≠ 0 by linarith)) hab
    exact mul_left_cancel₀ hd0 (conjCLE.injective this)
  refine eventually_isRegularAt_congr (eventually_isRegularAt_comp
    (isOpen_ball.prod isOpen_ball) hE hEb hEi
    (eventually_contDiffAt_fibred (m := fun _ => I) (((e / 4 : ℝ) : ℂ))
      (conjCLE : ℂ →L[ℝ] ℂ) hψ (Eventually.of_forall fun _ => contDiffAt_const)) ?_
    (injective_fderiv_fibred (m := fun _ => I) _ _ (hψ.self_of_nhds.differentiableAt (by simp))
      hψi (differentiableAt_const I) I_ne_zero conjCLE.injective)) ?_
  · refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_⟩
    · rw [norm_mul, Complex.norm_conj, sphereRatio_neg, sphereRatio, inv_div, norm_div,
        Complex.norm_of_nonneg (by linarith), ← mul_div_assoc,
        div_lt_iff₀ (lt_of_le_of_lt (mul_nonneg (by linarith) (norm_nonneg _)) hpos)]
      linarith [norm_nonneg (p + I * (Real.pi * c : ℝ))]
    · simp only [map_zero, mul_zero, add_zero]
      rwa [Complex.norm_of_nonneg (by linarith)]
  · filter_upwards [(continuous_fst.tendsto (p, (0 : ℂ))).eventually ((isOpen_lt
      (f := fun x : ℂ => wallScale e η₀ * ‖x - I * (Real.pi * c : ℝ)‖)
      (g := fun x : ℂ => ‖x + I * (Real.pi * c : ℝ)‖) (by fun_prop)
      (by fun_prop)).mem_nhds hpos)] with q hq
    have hq' : ¬wallScale e η₀ * ‖q.1 + I * (Real.pi * c : ℝ)‖ <
        ‖q.1 - I * (Real.pi * c : ℝ)‖ := fun h => by
      nlinarith [norm_nonneg (q.1 + I * (Real.pi * c : ℝ)),
        norm_nonneg (q.1 - I * (Real.pi * c : ℝ))]
    exact (if_neg hq').trans (if_pos hq)

include hR hcollar he he1 heh in
/-- A little past the walls the band still gives the compressed torus. -/
theorem innerDisc_eq_band {q : ℂ × ℂ} {ζ : ℂ}
    (hexp : exp (2 * Real.pi * I * ζ) = sphereRatio c q.1)
    (hζ : |ζ.im| < 1 / 2 - e / 2 + η₀ + min ε (η₀ / 2))
    (hv1 : ‖-((e / 4 : ℝ) : ℂ) + I * q.2‖ < ε) (hv2 : ‖((e / 4 : ℝ) : ℂ) + I * conj q.2‖ < ε) :
    innerDisc R E j N e η₀ c q = R (bandMap j (η₀ / 2) N e (ζ, q.2)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hζ
  rw [innerDisc]
  split_ifs with ha hb
  · rw [wallScale, (exp_mul_norm_lt_iff hexp).1] at ha
    rw [band_eq_disc hR N hcollar he he1 heh ?_ hv1, hexp]
    rw [abs_of_pos (by linarith)]
    linarith
  · rw [wallScale, (exp_mul_norm_lt_iff hexp).2] at hb
    rw [band_eq_disc' N hcollar he he1 heh ?_ hv2, exp_neg, hexp, sphereRatio_neg]
    rw [abs_of_neg (by linarith)]
    linarith
  · exact band_congr hR N (by rw [hexp, mul_div_cancel₀ _ two_pi_I_ne_zero,
      exp_log (hexp ▸ exp_ne_zero _)]) _

include hη₀ he he1 hc in
/-- Outside the parallels the cylinder coordinate stays between the walls. -/
theorem exists_sphereRatio_eq_exp {p : ℂ}
    (hneg : ¬wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖)
    (hpos : ¬wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖) :
    sphereRatio c p ≠ 0 ∧
      |(log (sphereRatio c p) / (2 * Real.pi * I)).im| ≤ 1 / 2 - e / 2 + η₀ := by
  have hκ := two_le_wallScale hη₀ he he1
  have hA : 0 < ‖I * ((Real.pi * c : ℝ) : ℂ)‖ := norm_pos_iff.2 (sphereAxis_ne_zero hc)
  have hm : p - I * (Real.pi * c : ℝ) ≠ 0 := fun h => hpos (by
    rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero, mul_zero, ← two_mul, norm_mul, RCLike.norm_ofNat]
    linarith)
  have hp : p + I * (Real.pi * c : ℝ) ≠ 0 := fun h => hneg (by
    rw [eq_neg_of_add_eq_zero_left h, neg_add_cancel, norm_zero, mul_zero,
      ← neg_add', ← two_mul, norm_neg, norm_mul, RCLike.norm_ofNat]
    linarith)
  have h0 : sphereRatio c p ≠ 0 := div_ne_zero hp hm
  have hexp : exp (2 * Real.pi * I * (log (sphereRatio c p) / (2 * Real.pi * I))) =
      sphereRatio c p := by rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log h0]
  rw [wallScale, (exp_mul_norm_lt_iff hexp).1] at hneg
  rw [wallScale, (exp_mul_norm_lt_iff hexp).2] at hpos
  exact ⟨h0, abs_le.2 ⟨le_of_not_gt hpos, le_of_not_gt hneg⟩⟩

include hR hη₀ hε hcollar he he1 heh hc heε in
/-- Between the parallels the compressed torus is regular near the core. -/
theorem eventually_isRegularAt_middle {p : ℂ}
    (hneg : ¬wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖)
    (hpos : ¬wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖) :
    ∀ᶠ q in 𝓝 (p, (0 : ℂ)), IsRegularAt J (innerDisc R E j N e η₀ c) q := by
  obtain ⟨hξ0, hζ₀⟩ := exists_sphereRatio_eq_exp hη₀ he he1 hc hneg hpos
  have hm : p - I * (Real.pi * c : ℝ) ≠ 0 := fun h => hξ0 (by rw [sphereRatio, h, div_zero])
  set ξ₀ := sphereRatio c p with hξ₀
  set ψ : ℂ → ℂ := fun x =>
    log (sphereRatio c x / ξ₀) / (2 * Real.pi * I) + log ξ₀ / (2 * Real.pi * I) with hψdef
  have hslit : sphereRatio c p / ξ₀ ∈ slitPlane := by simp [← hξ₀, hξ0]
  have hψd : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ ψ x ∧ sphereRatio c x ≠ 0 := by
    filter_upwards [eventually_contDiffAt_sphereRatio hm,
      ((hasDerivAt_sphereRatio hm).continuousAt.div_const ξ₀).preimage_mem_nhds
        (isOpen_slitPlane.mem_nhds hslit)] with x hx hx1
    refine ⟨((((contDiffAt_log hx1).restrict_scalars ℝ).comp x
      (hx.div_const _)).div_const _).add contDiffAt_const, fun h => ?_⟩
    simp [h] at hx1
  have hψderiv : HasDerivAt ψ (-(2 * (I * (Real.pi * c : ℝ))) / (p - I * (Real.pi * c : ℝ)) ^ 2 /
      ξ₀ / (ξ₀ / ξ₀) / (2 * Real.pi * I)) p :=
    ((((hasDerivAt_sphereRatio hm).div_const ξ₀).clog hslit).div_const _).add_const _
  have hψi : Injective (fderiv ℝ ψ p) := injective_fderiv_of_hasDerivAt hψderiv (div_ne_zero
    (div_ne_zero (div_ne_zero (div_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero
      (sphereAxis_ne_zero hc))) (pow_ne_zero _ hm)) hξ0) (div_ne_zero hξ0 hξ0)) two_pi_I_ne_zero)
  refine eventually_isRegularAt_congr (eventually_isRegularAt_band (j := j) hR N he he1 heh
    (eventually_contDiffAt_fibred (m := fun _ => (1 : ℂ)) (0 : ℂ) (ContinuousLinearMap.id ℝ ℂ)
      (hψd.mono fun _ h => h.1) (Eventually.of_forall fun _ => contDiffAt_const)) (by simp)
    (injective_fderiv_fibred (m := fun _ => (1 : ℂ)) _ _
      (hψd.self_of_nhds.1.differentiableAt (by simp)) hψi (differentiableAt_const (1 : ℂ))
      one_ne_zero injective_id)) ?_
  have hfst := continuous_fst.tendsto (p, (0 : ℂ))
  have hnear : ∀ᶠ x in 𝓝 p, |(ψ x).im| < 1 / 2 - e / 2 + η₀ + min ε (η₀ / 2) :=
    ((continuous_abs.comp continuous_im).continuousAt.comp
      hψd.self_of_nhds.1.continuousAt).eventually (eventually_lt_nhds (by
        have := lt_min hε (show 0 < η₀ / 2 by linarith)
        simp only [Function.comp_apply, hψdef, ← hξ₀, div_self hξ0, log_one, zero_div, zero_add]
        linarith))
  have hv : ∀ᶠ q : ℂ × ℂ in 𝓝 (p, 0), ‖-((e / 4 : ℝ) : ℂ) + I * q.2‖ < ε ∧
      ‖((e / 4 : ℝ) : ℂ) + I * conj q.2‖ < ε := by
    have h1 : Continuous fun q : ℂ × ℂ => ‖-((e / 4 : ℝ) : ℂ) + I * q.2‖ :=
      (continuous_const.add (continuous_const.mul continuous_snd)).norm
    have h2 : Continuous fun q : ℂ × ℂ => ‖((e / 4 : ℝ) : ℂ) + I * conj q.2‖ :=
      (continuous_const.add (continuous_const.mul (continuous_conj.comp continuous_snd))).norm
    refine ((h1.tendsto (p, 0)).eventually (eventually_lt_nhds ?_)).and
      ((h2.tendsto (p, 0)).eventually (eventually_lt_nhds ?_)) <;>
      simp [abs_of_pos he, heε]
  filter_upwards [hfst.eventually (hψd.and hnear), hv] with q ⟨⟨_, hq⟩, hζ⟩ ⟨hv1, hv2⟩
  show innerDisc R E j N e η₀ c q = R (bandMap j (η₀ / 2) N e (ψ q.1, 0 + 1 * q.2))
  rw [zero_add, one_mul]
  refine innerDisc_eq_band hR N hcollar he he1 heh ?_ hζ hv1 hv2
  simp only [hψdef, mul_add, mul_div_cancel₀ _ two_pi_I_ne_zero]
  rw [exp_add, exp_log (div_ne_zero hq hξ0), exp_log hξ0, div_mul_cancel₀ _ hξ0]

include hR hη₀ hε hcollar he he1 heh hc hcπ hH hE hEb hEi herE heε in
/-- Near the core the compressed torus is regular. -/
theorem eventually_isRegularAt_compressedDisc (p : ℂ) :
    ∀ᶠ q in 𝓝 (p, (0 : ℂ)), IsRegularAt J (compressedDisc R E j N e η₀ c) q := by
  rcases lt_or_ge ‖p‖ (1 / 2) with hp2 | hp2
  swap
  · exact eventually_isRegularAt_outer hR N he he1 heh hH hp2
  refine eventually_isRegularAt_congr (G := innerDisc R E j N e η₀ c) ?_ ?_
  · by_cases hneg : wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖
    · exact eventually_isRegularAt_negCap N hη₀ he he1 hc hE hEb hEi herE hneg
    by_cases hpos : wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖
    · exact eventually_isRegularAt_posCap N hη₀ he he1 hc hE hEb hEi herE hpos
    exact eventually_isRegularAt_middle hR N hη₀ hε hcollar he he1 heh hc heε hneg hpos
  · filter_upwards [(continuous_fst.tendsto (p, (0 : ℂ))).eventually
      ((continuous_norm.tendsto p).eventually (eventually_lt_nhds hp2))] with q hq
    rw [compressedDisc]
    split_ifs with h
    · rfl
    · exact (innerDisc_eq_outer hR N hη₀ he he1 hc hcπ (by linarith [not_lt.1 h]) hq).symm

include hR he he1 heh hc hcπ in
/-- Next to the rim the compressed torus is regular. -/
theorem isRegularAt_rim {q : ℂ × ℂ} (hp : 3 / 4 < ‖q.1‖) (hv : ‖q.2‖ < η₀ / 32) :
    IsRegularAt J (compressedDisc R E j N e η₀ c) q := by
  obtain ⟨p, v⟩ := q
  have hp0 : p ≠ 0 := norm_pos_iff.1 (by linarith)
  have hd : ∀ᶠ q : ℂ × ℂ in 𝓝 (p, v),
      ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ((c : ℂ) / q.1, (N : ℂ) + q.2)) q := by
    filter_upwards [continuousAt_fst.eventually_ne (x := (p, v)) hp0] with q hq
    have h1 : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => x.1) q := contDiffAt_fst
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.mul (h1.inv hq)).prodMk (contDiffAt_const.add contDiffAt_snd)
  have hinj : Injective (fderiv ℝ (fun q : ℂ × ℂ => ((c : ℂ) / q.1, (N : ℂ) + q.2)) (p, v)) := by
    have h1 : HasDerivAt (fun x : ℂ => (c : ℂ) / x) ((c : ℂ) * -(p ^ 2)⁻¹) p := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hp0).const_mul (c : ℂ)
    have h2 := (h1.complexToReal_fderiv.comp (p, v) (f := Prod.fst) hasFDerivAt_fst).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (p, v))).const_add (N : ℂ))
    simp only [Function.comp_def] at h2
    rw [h2.fderiv, injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    simp [hc.ne', hp0] at hab
    exact Prod.ext hab.1 hab.2
  refine IsRegularAt.congr ((eventually_isRegularAt_comp isOpen_univ hR.contMDiff.contMDiffOn
    (fun q _ => hR.bijective_mfderiv q) (fun q _ => hR.mem_interior q) hd (mem_univ _)
    hinj).self_of_nhds) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
    (show (3 / 4 : ℝ) < ‖(p, v).1‖ from hp),
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (show ‖(p, v).2‖ < η₀ / 32 from hv)] with q h1 h2
  exact compressedDisc_rim hR N he he1 heh hc hcπ h1 h2

include hR hη₀ he he1 heh hc hcπ in
/-- Between the parallels the core runs in the torus or along the turned band. -/
theorem innerDisc_core {p : ℂ} (hp : ‖p‖ < 1 / 4)
    (ha : ¬wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖)
    (hb : ¬wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖) :
    (∃ z : ℂ, (∀ l ∈ gaussLattice, c < ‖z - l‖) ∧
      innerDisc R E j N e η₀ c (p, 0) = R (z, (N : ℂ))) ∨
    ∃ s t d : ℝ, t ∈ Icc 0 η₀ ∧ d ∈ Icc (-(e / 2)) (e / 2) ∧
      innerDisc R E j N e η₀ c (p, 0) = R (bandPlace (1 / 2) N
        (axisTurn j (radialTilt (η₀ / 2)) (⟨s, t⟩, (d : ℂ)))) := by
  obtain ⟨hξ0, hτ⟩ := exists_sphereRatio_eq_exp hη₀ he he1 hc ha hb
  rw [innerDisc, if_neg ha, if_neg hb]
  set A : ℂ := I * (Real.pi * c : ℝ) with hA
  have hAn : ‖A‖ = Real.pi * c := by
    rw [hA, norm_mul, norm_I, one_mul, Complex.norm_of_nonneg (by positivity)]
  set ζ := log (sphereRatio c p) / (2 * Real.pi * I)
  rcases le_or_gt |ζ.im| (1 / 2 - e / 2) with hflat | hcorner
  · left
    refine ⟨ζ + I, fun l hl => ?_, by
      rw [bandMap_core_flat (by linarith) he (by linarith) (by linarith) hflat]⟩
    have hden : p - A ≠ 0 := fun h => hξ0 (by rw [sphereRatio, ← hA, h, div_zero])
    have hpm := norm_pos_iff.2 hden
    have hexp : exp (2 * Real.pi * I * ζ) = sphereRatio c p := by
      rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hξ0]
    obtain ⟨⟨m, hm⟩, n, hn'⟩ := mem_gaussLattice.1 hl
    by_contra hle
    rw [not_lt] at hle
    have hc1 : c < 1 / 200 := by nlinarith [Real.two_le_pi]
    have him := (abs_im_le_norm (ζ + I - l)).trans hle
    simp only [sub_im, add_im, I_im, hn'] at him
    obtain ⟨ha1, ha2⟩ := abs_le.1 him
    obtain ⟨hb1, hb2⟩ := abs_le.1 hflat
    have hn1 : n = 1 := by
      have h1 : (0 : ℝ) < n := by linarith
      have h2 : (n : ℝ) < 2 := by linarith
      have h1' : (0 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (2 : ℤ) := by exact_mod_cast h2
      omega
    have hl' : l = m + I := Complex.ext (by simp [hm]) (by simp [hn', hn1])
    have hx : ‖2 * (Real.pi : ℂ) * I * (ζ + I - l)‖ ≤ 2 * Real.pi * c := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, RCLike.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le]
      gcongr
    have h1 := norm_exp_sub_one_le (hx.trans (by linarith))
    have h2 : exp (2 * (Real.pi : ℂ) * I * (ζ + I - l)) = sphereRatio c p := by
      rw [← hexp, exp_eq_exp_iff_exists_int]
      exact ⟨-m, by rw [hl']; push_cast; ring⟩
    rw [h2, show sphereRatio c p - 1 = 2 * A / (p - A) by
      rw [sphereRatio, ← hA, div_sub_one hden]; ring_nf, norm_div, norm_mul,
      RCLike.norm_ofNat, hAn, div_le_iff₀ hpm] at h1
    have h3 : ‖p - A‖ < 1 / 2 := by
      have := norm_sub_le p A
      rw [hAn] at this
      linarith
    nlinarith [mul_le_mul hx h3.le (norm_nonneg _) (by positivity), mul_pos Real.pi_pos hc]
  · right
    obtain ⟨n, t, d, ht, hd, heq⟩ := bandMap_core_corner (j := j) (N := N) (h := η₀ / 2)
      (by linarith) he (by linarith) (by linarith) hcorner.le
    exact ⟨ζ.re, t, d, ⟨ht.1, by linarith [ht.2]⟩, hd, by
      rw [heq]
      exact hR.apply_add (mem_gaussLattice.2 ⟨⟨0, by simp⟩, n, by simp⟩) _ _⟩

include hR he heh hc hce' hH in
/-- Outside the middle the core runs in the torus. -/
theorem compressedDisc_core_outer {p : ℂ} (hp : ‖p‖ < 1) (hp4 : 1 / 4 ≤ ‖p‖) :
    ∃ z : ℂ, (∀ l ∈ gaussLattice, c < ‖z - l‖) ∧
      compressedDisc R E j N e η₀ c (p, 0) = R (z, (N : ℂ)) := by
  have hu1 : 1 < ‖p⁻¹‖ := by
    rw [norm_inv, lt_inv_comm₀ one_pos (by linarith), inv_one]; exact hp
  have hu : p⁻¹ ∈ ball (0 : ℂ) 9 := by
    rw [mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨-, -, h10, hgt⟩ := hH _ hu
  refine ⟨holeCoord c p⁻¹, fun l hl => ?_, ?_⟩
  · rcases eq_or_ne l 0 with rfl | hl0
    · simpa using hgt hu1
    · have := one_le_norm_of_mem_gaussLattice hl hl0
      have := norm_sub_norm_le l (holeCoord c p⁻¹)
      rw [norm_sub_rev]
      linarith
  · rw [compressedDisc, if_neg (not_lt.2 hp4), holeParam]
    simp only [mul_zero]
    rw [bandMap_core_flat (by linarith) he (by linarith) (by linarith)
      (((abs_im_le_norm _).trans h10).trans (by linarith))]
    exact hR.apply_add (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩) _ _

include hR he he1 heh hc hcπ in
/-- The core contains the slice `x = 1 / 2` outside the band. -/
theorem exists_compressedDisc_slice {y : ℝ} (hy : y ∈ Icc (1 / 2 + e / 2) (3 / 2 - e / 2)) :
    ∃ p : ℂ, ‖p‖ < 1 ∧ compressedDisc R E j N e η₀ c (p, 0) = R (⟨1 / 2, y⟩, (N : ℂ)) := by
  set A : ℂ := I * (Real.pi * c : ℝ) with hA
  have hA0 : A ≠ 0 := sphereAxis_ne_zero hc
  have hAn : ‖A‖ = Real.pi * c := by
    rw [hA, norm_mul, norm_I, one_mul, Complex.norm_of_nonneg (by positivity)]
  set ρ := Real.exp (-(2 * Real.pi * (y - 1))) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  set p : ℂ := A * (((ρ - 1) / (ρ + 1) : ℝ) : ℂ) with hp
  have hden : ((ρ + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hplus : p + A = A * ((2 * ρ / (ρ + 1) : ℝ) : ℂ) := by
    rw [hp]; push_cast at hden ⊢; field_simp; ring
  have hminus : p - A = A * ((-(2 / (ρ + 1)) : ℝ) : ℂ) := by
    rw [hp]; push_cast at hden ⊢; field_simp; ring
  have hpn : ‖p‖ ≤ Real.pi * c := by
    rw [hp, norm_mul, hAn, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> linarith
  have hξ : exp (2 * Real.pi * I * ⟨1 / 2, y - 1⟩) = sphereRatio c p := by
    have hsplit : 2 * (Real.pi : ℂ) * I * ⟨1 / 2, y - 1⟩ =
        Real.pi * I + ((-(2 * Real.pi * (y - 1)) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
      all_goals ring
    rw [hsplit, exp_add, exp_pi_mul_I, ← ofReal_exp, ← hρ, sphereRatio, ← hA, hplus, hminus]
    push_cast at hden ⊢
    field_simp
  refine ⟨p, by linarith, ?_⟩
  rw [compressedDisc, if_pos (show ‖p‖ < 1 / 4 by linarith), innerDisc,
    if_neg (by rw [wallScale, (exp_mul_norm_lt_iff hξ).1]; linarith [hy.2]),
    if_neg (by rw [wallScale, (exp_mul_norm_lt_iff hξ).2]; linarith [hy.1])]
  rw [band_congr hR N (ζ' := ⟨1 / 2, y - 1⟩) (by
    rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (hξ ▸ exp_ne_zero _), hξ])]
  rw [bandMap_core_flat (by linarith) he (by linarith) (by linarith)
    (show |y - 1| ≤ 1 / 2 - e / 2 from abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
  congr 2
  apply Complex.ext <;> simp

end Construction

/-- **The compressed torus.** The disc bounded by `c · circle` in the torus at the level `N`,
obtained by compressing the torus along the circle `y = 1 / 2` by two parallels, at the offsets
`± e / 4`, of the disc `E`. Its core runs in the torus, along the band, which over the slice
`x = 1 / 2` is not turned, and along the two parallels. -/
theorem exists_compressedTorus {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R) (N : ℝ)
    {E : ℂ × ℂ → M} {rE η₀ ε : ℝ} (hrE : 0 < rE) (hη₀ : 0 < η₀) (hε : 0 < ε) {j : ℤ}
    (hE : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ E (ball 0 2 ×ˢ ball 0 rE))
    (hEb : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) rE, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J E q))
    (hEi : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) rE, E q ∈ J.interior M)
    (hcollar : ∀ ζ v : ℂ, |ζ.im| < ε → ‖v‖ < ε → E (exp (2 * Real.pi * I * ζ), v) =
      R (⟨ζ.re, 1 / 2 + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).re⟩,
        ⟨N + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).im, η₀ + ζ.im⟩))
    {O : Set M} (hO : IsOpen O) (hEO : ∀ p : ℂ, ‖p‖ ≤ 1 → E (p, 0) ∈ O) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᶠ c : ℝ in 𝓝[>] 0, ∃ (D : ℂ × ℂ → M) (r : ℝ),
      D = compressedDisc R E j N e η₀ c ∧ 0 < r ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ D (ball 0 2 ×ˢ ball 0 r) ∧
      (∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J D q)) ∧
      (∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r, D q ∈ J.interior M) ∧
      (∀ p v : ℂ, 3 / 4 < ‖p‖ → ‖v‖ < r → D (p, v) = R ((c : ℂ) / p, (N : ℂ) + v)) ∧
      (∀ p : ℂ, ‖p‖ < 1 →
        (∃ z : ℂ, (∀ l ∈ gaussLattice, c < ‖z - l‖) ∧ D (p, 0) = R (z, (N : ℂ))) ∨
        (∃ s t d : ℝ, t ∈ Icc 0 η₀ ∧ d ∈ Icc (-(e / 2)) (e / 2) ∧
          D (p, 0) = R (bandPlace (1 / 2) N
            (axisTurn j (radialTilt (η₀ / 2)) (⟨s, t⟩, (d : ℂ))))) ∨
        ∃ q : ℂ, ‖q‖ ≤ 1 ∧ D (p, 0) ∈ O ∧
          (D (p, 0) = E (q, (e / 4 : ℝ)) ∨ D (p, 0) = E (q, -(e / 4 : ℝ)))) ∧
      ∀ y ∈ Icc (1 / 2 + e / 2) (3 / 2 - e / 2), ∃ p : ℂ, ‖p‖ < 1 ∧
        D (p, 0) = R (⟨1 / 2, y⟩, (N : ℂ)) := by
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, ∀ p v : ℂ, ‖p‖ ≤ 1 → ‖v‖ < δ → E (p, v) ∈ O := by
    obtain ⟨δ, hδ, hsub⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open
      (hE.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) hO)
      (fun q ⟨hq1, hq2⟩ => by
        obtain ⟨x, v⟩ := q
        obtain rfl : v = 0 := hq2
        have hx := mem_closedBall_zero_iff.1 hq1
        exact ⟨⟨mem_ball_zero_iff.2 (show ‖x‖ < 2 by linarith), mem_ball_self hrE⟩, hEO x hx⟩)
    exact ⟨δ, hδ, fun p v hp hv => (hsub (mem_thickening_iff.2 ⟨(p, 0),
      ⟨mem_closedBall_zero_iff.2 hp, rfl⟩, by simp [Prod.dist_eq, hv]⟩)).2⟩
  obtain ⟨e₀, he₀, he₀'⟩ : ∃ e₀ : ℝ, 0 < e₀ ∧
      e₀ ≤ min (min (1 / 2) (η₀ / 4)) (min rE (min ε δ)) :=
    ⟨min (min (1 / 2) (η₀ / 4)) (min rE (min ε δ)),
      lt_min (lt_min (by norm_num) (by linarith)) (lt_min hrE (lt_min hε hδ)), le_rfl⟩
  simp only [le_min_iff] at he₀'
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := he₀'
  filter_upwards [Ioo_mem_nhdsGT he₀] with e ⟨he, hee⟩
  have he1 : e < 1 / 2 := by linarith
  have heh : e < η₀ / 4 := by linarith
  obtain ⟨c₀, hc₀, hc₁, hc₂⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 400 ∧ c₀ ≤ e / 2 :=
    ⟨min (1 / 400) (e / 2), lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩
  filter_upwards [eventually_holeCoord, Ioo_mem_nhdsGT hc₀] with c hH ⟨hc, hcc⟩
  have hcπ : Real.pi * c < 1 / 100 := by nlinarith [Real.pi_lt_four]
  have hκ := two_le_wallScale hη₀ he he1
  obtain ⟨r₁, hr₁, hr₁'⟩ := ((isCompact_closedBall (0 : ℂ) (3 / 4)).prod
    (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open
    (isOpen_interior (s := {q | IsRegularAt J (compressedDisc R E j N e η₀ c) q}))
    (fun q ⟨hq1, hq2⟩ => by
      obtain ⟨x, v⟩ := q
      obtain rfl : v = 0 := hq2
      have hx : ‖x‖ ≤ 3 / 4 := mem_closedBall_zero_iff.1 hq1
      exact mem_interior_iff_mem_nhds.2 (eventually_isRegularAt_compressedDisc hR N hη₀ hε hcollar
        he he1 heh hc hcπ hH hE hEb hEi (by linarith) (by linarith) x))
  have hall : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (min r₁ (η₀ / 32)),
      IsRegularAt J (compressedDisc R E j N e η₀ c) q := by
    rintro ⟨p, v⟩ ⟨-, hv⟩
    rw [mem_ball_zero_iff, lt_min_iff] at hv
    rcases le_or_gt ‖p‖ (3 / 4) with hp | hp
    · exact (interior_subset (hr₁' (mem_thickening_iff.2 ⟨(p, 0),
        ⟨mem_closedBall_zero_iff.2 hp, rfl⟩, 
          show dist (p, v) (p, (0 : ℂ)) < r₁ by simpa [Prod.dist_eq, hr₁] using hv.1⟩)) :)
    · exact isRegularAt_rim hR N he he1 heh hc hcπ hp hv.2
  refine ⟨compressedDisc R E j N e η₀ c, min r₁ (η₀ / 32), rfl, lt_min hr₁ (by linarith),
    fun q hq => (hall q hq).1.contMDiffWithinAt, fun q hq => (hall q hq).2,
    fun q hq => (hall q hq).3,
    fun p v hp hv => compressedDisc_rim hR N he he1 heh hc hcπ hp
      (hv.trans_le (min_le_right _ _)),
    fun p hp => ?_, fun y hy => exists_compressedDisc_slice hR N he he1 heh hc hcπ hy⟩
  rcases lt_or_ge ‖p‖ (1 / 4) with hp4 | hp4
  swap
  · exact Or.inl (compressedDisc_core_outer hR N he heh hc (by linarith) hH hp hp4)
  rw [compressedDisc, if_pos hp4]
  by_cases ha : wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖
  · have hq : ‖(wallScale e η₀ : ℂ) * sphereRatio c p‖ ≤ 1 := by
      rw [norm_mul, sphereRatio, norm_div, Complex.norm_of_nonneg (by linarith), ← mul_div_assoc]
      exact div_le_one_of_le₀ ha.le (norm_nonneg _)
    rw [innerDisc, if_pos ha, mul_zero, add_zero]
    refine Or.inr (Or.inr ⟨_, hq, hδO _ _ hq ?_, Or.inr rfl⟩)
    rw [norm_neg, Complex.norm_of_nonneg (by linarith)]
    linarith
  by_cases hb : wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖
  · have hq : ‖(wallScale e η₀ : ℂ) * conj (sphereRatio (-c) p)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj, sphereRatio_neg, sphereRatio, inv_div, norm_div,
        Complex.norm_of_nonneg (by linarith), ← mul_div_assoc]
      exact div_le_one_of_le₀ hb.le (norm_nonneg _)
    rw [innerDisc, if_neg ha, if_pos hb, map_zero, mul_zero, add_zero]
    refine Or.inr (Or.inr ⟨_, hq, hδO _ _ hq ?_, Or.inl rfl⟩)
    rw [Complex.norm_of_nonneg (by linarith)]
    linarith
  rcases innerDisc_core (E := E) (j := j) hR N hη₀ he he1 heh hc hcπ hp4 ha hb with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end DiscEmbedding
