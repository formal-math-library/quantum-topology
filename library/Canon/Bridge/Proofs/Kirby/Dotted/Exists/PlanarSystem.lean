/-
A low system on four-space whose low part contains a hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.PlanarPull
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Region
import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Basin
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ProperHeight

/-!
# A planar low system

On `ℝ⁴ = ℂ × ℂ` the field is `(z, v w)`, where `v` is radial less one pull in each of finitely
many directions.  The origin is a linear source, beyond each hole on its ray there is a linear
saddle of index one, and every point outside the holes comes from one of these zeros.

## Main definitions

* `Kirby.PlanarHole.Holes`, `Kirby.PlanarHole.Holes.field`, `Kirby.PlanarHole.Holes.saddle`.

## Main results

* `Kirby.exists_planarSystem`.
-/

noncomputable section

open Set Filter Function Metric Topology Canon
open scoped Manifold ContDiff ComplexConjugate

namespace Kirby.PlanarHole

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The second coordinate as a linear map. -/
def secondCoordL : E4 →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).prod (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))

/-- The linear map is the second coordinate. -/
theorem secondCoordL_apply (p : E4) : secondCoordL p = secondCoord p := by
  apply Complex.ext <;> simp [secondCoordL, secondCoord]

/-- The point with first coordinate zero over a second coordinate. -/
def liftSecond : ℂ →L[ℝ] E4 :=
  (Complex.reCLM.smulRight (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) +
    Complex.imCLM.smulRight (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))

/-- The coordinates of a lifted point. -/
theorem liftSecond_apply (a : ℂ) (l : Fin 4) : liftSecond a l = ![0, 0, a.re, a.im] l := by
  fin_cases l <;> simp [liftSecond]

/-- A lifted point lies over its second coordinate. -/
theorem secondCoord_liftSecond (a : ℂ) : secondCoord (liftSecond a) = a := by
  apply Complex.ext <;> simp [secondCoord, liftSecond_apply]

/-- Finitely many directions and a radius small enough to keep their cones apart. -/
structure Holes (k : ℕ) where
  /-- The directions. -/
  dir : Fin k → ℂ
  /-- The radius of the holes. -/
  radius : ℝ
  norm_dir : ∀ i, ‖dir i‖ = 1
  pos : 0 < radius
  le : radius ≤ 1 / 20
  separated : ∀ i j, i ≠ j → 32 * radius ≤ 3 * ‖dir i - dir j‖

/-- Holes exist in every number. -/
theorem nonempty_holes (k : ℕ) : Nonempty (Holes k) := by
  set d : Fin k → ℂ := fun j => Complex.exp (((j : ℝ) / k : ℝ) * Complex.I)
  have hd : Injective d := fun i j hij => by
    have hk : (0 : ℝ) < k := Nat.cast_pos.2 i.pos
    have hlt : ∀ l : Fin k, ((l : ℝ) / k : ℝ) < 1 := fun l =>
      (div_lt_one hk).2 (Nat.cast_lt.2 l.2)
    have harg : ∀ l : Fin k, Complex.arg (d l) = (l : ℝ) / k := fun l => by
      simp only [d, Complex.arg_exp_mul_I]
      refine (toIocMod_eq_self _).2 ⟨?_, ?_⟩
      · have : (0 : ℝ) ≤ (l : ℝ) / k := by positivity
        linarith [Real.pi_pos]
      · linarith [hlt l, Real.two_le_pi]
    have h := congrArg Complex.arg hij
    rw [harg, harg, div_left_inj' hk.ne', Nat.cast_inj] at h
    exact Fin.ext h
  have hgap : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 32 * e ≤ 3 * ‖d i - d j‖ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => absurd hij h
    refine (eventually_le_nhds (b := 3 * ‖d i - d j‖ / 32)
      (div_pos (mul_pos three_pos (norm_pos_iff.2 (sub_ne_zero.2 (hd.ne hij))))
        (by norm_num))).filter_mono nhdsWithin_le_nhds |>.mono fun e he _ => ?_
    linarith
  obtain ⟨e, he, he0⟩ := (hgap.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num))).exists
  exact ⟨⟨d, e, fun i => Complex.norm_exp_ofReal_mul_I _, he0.1, he0.2, he⟩⟩

namespace Holes

variable {k : ℕ} (D : Holes k)

/-- The plane turned so that one direction is the positive axis. -/
def coord (j : Fin k) (w : ℂ) : ℂ := conj (D.dir j) * w

/-- Turning a direction coordinate back gives the point. -/
theorem dir_mul_coord (j : Fin k) (w : ℂ) : D.dir j * D.coord j w = w := by
  rw [coord, ← mul_assoc, Complex.mul_conj', D.norm_dir]
  simp

/-- The direction coordinate of a turned point. -/
theorem coord_dir_mul (j : Fin k) (u : ℂ) : D.coord j (D.dir j * u) = u := by
  rw [coord, ← mul_assoc, Complex.conj_mul', D.norm_dir]
  simp

/-- Direction coordinates commute with real scalars. -/
theorem coord_smul (j : Fin k) (r : ℝ) (w : ℂ) : D.coord j (r • w) = r • D.coord j w := by
  simp only [coord, Complex.real_smul]
  ring

/-- Direction coordinates keep norms. -/
theorem norm_coord (j : Fin k) (w : ℂ) : ‖D.coord j w‖ = ‖w‖ := by
  rw [coord, norm_mul, Complex.norm_conj, D.norm_dir, one_mul]

/-- Different holes have different directions. -/
theorem dir_injective : Injective D.dir := fun i j h => by
  by_contra hij
  have := D.separated i j hij
  rw [h, sub_self, norm_zero] at this
  linarith [D.pos]

/-- The cones of different directions are disjoint. -/
theorem eq_of_mem_cone {i j : Fin k} {w : ℂ} (hi : D.coord i w ∈ cone D.radius)
    (hj : D.coord j w ∈ cone D.radius) : i = j := by
  by_contra hij
  set a := D.coord i w
  set b := D.coord j w
  have hnear : ∀ (l : Fin k), ‖w - D.dir l * (D.coord l w).re‖ = |(D.coord l w).im| := fun l => by
    nth_rewrite 1 [← D.dir_mul_coord l w]
    rw [← mul_sub, norm_mul, D.norm_dir, one_mul,
      show D.coord l w - ((D.coord l w).re : ℂ) = ((D.coord l w).im : ℂ) * Complex.I by
        apply Complex.ext <;> simp]
    simp
  have h1 : ‖D.dir i * (a.re : ℂ) - D.dir j * (b.re : ℂ)‖ ≤ |a.im| + |b.im| := by
    rw [← hnear i, ← hnear j]
    exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans (by rw [norm_sub_rev])
  set d := ‖D.dir i - D.dir j‖
  have hd : d ≤ 2 := (norm_sub_le _ _).trans (by rw [D.norm_dir, D.norm_dir]; norm_num)
  have h2 : d / 2 * (a.re + b.re) ≤ ‖D.dir i * (a.re : ℂ) - D.dir j * (b.re : ℂ)‖ := by
    refine (pow_le_pow_iff_left₀ ?_ (norm_nonneg _) two_ne_zero).1 ?_
    · exact mul_nonneg (div_nonneg (norm_nonneg _) two_pos.le) (by linarith [hi.1, hj.1])
    have hn : ∀ l, (D.dir l).re ^ 2 + (D.dir l).im ^ 2 = 1 := fun l => by
      have := Complex.normSq_eq_norm_sq (D.dir l)
      rw [D.norm_dir, Complex.normSq_apply] at this
      linarith
    have hdd : d ^ 2 = (D.dir i - D.dir j).re ^ 2 + (D.dir i - D.dir j).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have he : ‖D.dir i * (a.re : ℂ) - D.dir j * (b.re : ℂ)‖ ^ 2 =
        (a.re - b.re) ^ 2 + a.re * b.re * d ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hdd]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      linear_combination (a.re ^ 2 - a.re * b.re) * hn i + (b.re ^ 2 - a.re * b.re) * hn j
    rw [he]
    have : 0 ≤ (a.re - b.re) ^ 2 * (4 - d ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg (D.dir i - D.dir j)])
    nlinarith
  have h3 : 16 * D.radius / 3 ≤ d / 2 := by linarith [D.separated i j hij]
  have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt (add_pos hi.1 hj.1))
  nlinarith [hi.2, hj.2]

/-- The sum of the pulls. -/
def correction (w : ℂ) : ℂ := ∑ j, D.dir j * pull D.radius (D.coord j w)

/-- Outside all boxes the correction vanishes. -/
theorem correction_eq_zero {w : ℂ} (h : ∀ j, weight D.radius (D.coord j w) = 0) :
    D.correction w = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [pull_eq_zero (h j), mul_zero]

/-- Inside a cone there is only the pull of its direction. -/
theorem correction_of_mem_cone {j : Fin k} {w : ℂ} (hj : D.coord j w ∈ cone D.radius) :
    D.correction w = D.dir j * pull D.radius (D.coord j w) :=
  Finset.sum_eq_single j (fun i _ hij => by
    rw [pull_eq_zero (by_contra fun h =>
      hij (D.eq_of_mem_cone (mem_cone_of_weight_ne_zero D.pos D.le h) hj)), mul_zero]) (by simp)

/-- The correction is smooth. -/
theorem contDiff_correction : ContDiff ℝ ∞ D.correction :=
  ContDiff.sum fun _ _ => contDiff_const.mul ((contDiff_pull _).comp
    (contDiff_const.mul contDiff_id))

/-- The correction has compact support. -/
theorem hasCompactSupport_correction : HasCompactSupport D.correction := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
    fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  refine hw (D.correction_eq_zero fun j => by_contra fun h => hlt ?_)
  obtain ⟨h1, h2, h3⟩ := mem_box_of_weight_ne_zero D.pos h
  rw [← D.norm_coord j w]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos (show 0 < (D.coord j w).re by nlinarith [D.pos, D.le])]
  linarith [D.le]

/-- The field on four-space. -/
def field (p : E4) : E4 := p - liftSecond (D.correction (secondCoord p))

/-- The field is smooth. -/
theorem contDiff_field : ContDiff ℝ ∞ D.field := by
  have h : D.field = fun p => p - liftSecond (D.correction (secondCoordL p)) := by
    funext p; rw [secondCoordL_apply]; rfl
  rw [h]
  exact contDiff_id.sub
    (liftSecond.contDiff.comp (D.contDiff_correction.comp secondCoordL.contDiff))

/-- The field is radial in the first coordinate. -/
theorem field_apply_first (p : E4) : D.field p 0 = p 0 ∧ D.field p 1 = p 1 := by
  simp [field, liftSecond_apply]

/-- The second coordinate of the field. -/
theorem secondCoord_field (p : E4) :
    secondCoord (D.field p) = secondCoord p - D.correction (secondCoord p) := by
  rw [← secondCoordL_apply, field, map_sub, secondCoordL_apply, secondCoordL_apply,
    secondCoord_liftSecond]

/-- In a cone the field is radial less the pull of that direction. -/
theorem coord_secondCoord_field {j : Fin k} {p : E4}
    (hj : D.coord j (secondCoord p) ∈ cone D.radius) :
    D.coord j (secondCoord (D.field p)) = D.coord j (secondCoord p) -
      pull D.radius (D.coord j (secondCoord p)) := by
  rw [secondCoord_field, D.correction_of_mem_cone hj, coord, mul_sub]
  congr 1
  exact D.coord_dir_mul j _

/-- The field is Lipschitz. -/
theorem exists_lipschitzWith : ∃ K, LipschitzWith K D.field := by
  obtain ⟨K, hK⟩ := (D.contDiff_correction.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    |>.lipschitzWith_of_hasCompactSupport D.hasCompactSupport_correction one_ne_zero
  have h : D.field = fun p => id p - (⇑liftSecond ∘ D.correction ∘ ⇑secondCoordL) p := by
    funext p; simp [field, secondCoordL_apply]
  exact ⟨_, h ▸ LipschitzWith.id.sub (liftSecond.lipschitz.comp (hK.comp secondCoordL.lipschitz))⟩

/-- The field has a global flow. -/
theorem exists_flow : ∃ φ : ℝ → E4 → E4, IsFlowOf φ D.field := by
  obtain ⟨B, hB⟩ := D.hasCompactSupport_correction.exists_bound_of_continuous
    D.contDiff_correction.continuous
  set C := ‖liftSecond‖ * B
  have hC : ∀ p : E4, ‖D.field p - p‖ ≤ C := fun p => by
    simpa [field] using (liftSecond.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg liftSecond))
  have hpos : ∀ p : E4, 0 < 1 + ‖p‖ ^ 2 := fun p => by positivity
  have hsm : ContDiff ℝ ∞ fun p : E4 => Real.log (1 + ‖p‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun p => (hpos p).ne'
  refine exists_isFlowOf_of_bound (C := 2 + C)
    (contMDiff_vectorSpace_iff_contDiff.2 D.contDiff_field) hsm.contMDiff (fun b => ?_)
    fun p => ?_
  · refine (isCompact_closedBall (0 : E4) √(Real.exp b)).of_isClosed_subset
      (isClosed_le hsm.continuous continuous_const) fun p hp => ?_
    rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) (Real.exp_pos b).le]
    linarith [(Real.log_le_iff_le_exp (hpos p)).1 hp]
  · have hd := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_add 1).log (hpos p).ne'
    unfold differential
    rw [mfderiv_eq_fderiv, hd.fderiv]
    change |(1 + ‖p‖ ^ 2)⁻¹ * (2 • (inner ℝ p (D.field p) : ℝ))| ≤ _
    have hin : |(inner ℝ p (D.field p) : ℝ)| ≤ ‖p‖ * (‖p‖ + C) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_le_norm_add_norm_sub' _ p).trans (add_le_add le_rfl (hC p))) (norm_nonneg _))
    rw [abs_mul, abs_inv, abs_of_pos (hpos p), nsmul_eq_mul, abs_mul, inv_mul_le_iff₀ (hpos p)]
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    norm_num
    nlinarith [sq_nonneg (‖p‖ - 1), norm_nonneg p]

/-- The flow of the field. -/
def flow : ℝ → E4 → E4 := D.exists_flow.choose

/-- The flow is a flow of the field. -/
theorem isFlowOf_flow : IsFlowOf D.flow D.field := D.exists_flow.choose_spec

/-- Orbits solve the equation of the field. -/
theorem hasDerivAt_flow (p : E4) (t : ℝ) :
    HasDerivAt (fun s => D.flow s p) (D.field (D.flow t p)) t :=
  hasDerivAt_iff_hasFDerivAt.2 (D.isFlowOf_flow.isIntegralCurve p t).hasFDerivAt

/-- A solution of the equation is an orbit. -/
theorem eqOn_flow {γ : ℝ → E4} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (D.field (γ t)) t) :
    EqOn (fun t => D.flow t (γ 0)) γ (Icc a b) :=
  Canon.eqOn_flow D.exists_lipschitzWith.choose_spec D.isFlowOf_flow.map_zero D.hasDerivAt_flow
    ha hb hγ

/-- The direction coordinate of an orbit. -/
def track (j : Fin k) (p : E4) (t : ℝ) : ℂ := D.coord j (secondCoord (D.flow t p))

/-- The velocity of the direction coordinate of an orbit. -/
theorem hasDerivAt_track (j : Fin k) (p : E4) (t : ℝ) :
    HasDerivAt (D.track j p) (D.coord j (secondCoord (D.field (D.flow t p)))) t := by
  have h := ((secondCoordL.hasFDerivAt.comp_hasDerivAt t (D.hasDerivAt_flow p t)).const_mul
    (conj (D.dir j)))
  unfold track coord
  simpa only [Function.comp_apply, secondCoordL_apply, Function.comp_def] using h

/-- The direction coordinate of an orbit is continuous. -/
theorem continuous_track (j : Fin k) (p : E4) : Continuous (D.track j p) :=
  continuous_iff_continuousAt.2 fun t => (D.hasDerivAt_track j p t).continuousAt

/-- Where the correction vanishes on the segment to the origin, backwards the orbit tends to the
origin. -/
theorem tendsto_origin_of_segment {p : E4}
    (h : ∀ r ∈ Ioc (0 : ℝ) 1, D.correction (r • secondCoord p) = 0) :
    Tendsto (fun t => D.flow t p) atBot (𝓝 0) := by
  have he : ∀ᶠ t in atBot, Real.exp t • p = D.flow t p := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have hsol := D.eqOn_flow (γ := fun s => Real.exp s • p) ht le_rfl (fun s hs => by
      refine ((Real.hasDerivAt_exp s).smul_const p).congr_deriv ?_
      rw [field, ← secondCoordL_apply, map_smul, secondCoordL_apply,
        h _ ⟨Real.exp_pos s, Real.exp_le_one_iff.2 hs.2⟩, map_zero, sub_zero]) ⟨le_rfl, ht⟩
    simpa using hsol.symm
  simpa using (Real.tendsto_exp_atBot.smul_const p).congr' he

/-- Limits in the past do not depend on the point of the orbit. -/
theorem tendsto_flow_iff {p q : E4} (t : ℝ) :
    Tendsto (fun s => D.flow s (D.flow t p)) atBot (𝓝 q) ↔
      Tendsto (fun s => D.flow s p) atBot (𝓝 q) := by
  simp only [← D.isFlowOf_flow.map_add]
  exact ⟨fun h => (h.comp (tendsto_atBot_add_const_right atBot (-t) tendsto_id)).congr
    fun s => by simp, fun h => h.comp (tendsto_atBot_add_const_right atBot t tendsto_id)⟩

/-- An orbit that does not come from the origin runs on one of the rays, beyond the start of the
box. -/
theorem exists_axis {p : E4} (h : ¬ Tendsto (fun t => D.flow t p) atBot (𝓝 0)) :
    ∃ j, ∀ t, D.track j p t ∈ cone D.radius ∧ (D.track j p t).im = 0 ∧
      1 / 2 - 3 * D.radius ^ 2 < (D.track j p t).re := by
  have hε := D.pos
  have hany : ∀ t, ∃ j, D.track j p t ∈ cone D.radius := fun t => by
    by_contra! hno
    refine h ((D.tendsto_flow_iff t).1 (D.tendsto_origin_of_segment fun r hr => ?_))
    refine D.correction_eq_zero fun j => by_contra fun hw => hno j ?_
    obtain ⟨h1, h2⟩ := mem_cone_of_weight_ne_zero hε D.le hw
    rw [D.coord_smul, Complex.smul_re, smul_eq_mul] at h1
    rw [D.coord_smul, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul,
      abs_of_pos hr.1] at h2
    exact ⟨pos_of_mul_pos_right h1 hr.1.le, lt_of_mul_lt_mul_left
      (lt_of_lt_of_eq h2 (mul_left_comm _ _ _)) hr.1.le⟩
  have hopen : ∀ j, IsOpen {t | D.track j p t ∈ cone D.radius} := fun j =>
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt
      Complex.continuous_im.abs (continuous_const.mul Complex.continuous_re))).preimage
        (D.continuous_track j p)
  obtain ⟨j, hj0⟩ := hany 0
  have huniv : {t | D.track j p t ∈ cone D.radius} = univ := by
    refine IsClopen.eq_univ ⟨⟨?_⟩, hopen j⟩ ⟨0, hj0⟩
    have : {t | D.track j p t ∈ cone D.radius}ᶜ =
        ⋃ i ∈ {i | i ≠ j}, {t | D.track i p t ∈ cone D.radius} := by
      ext t
      simp only [mem_compl_iff, mem_iUnion₂, mem_ofPred_eq]
      refine ⟨fun hn => ?_, fun ⟨i, hij, hi⟩ hn => hij (D.eq_of_mem_cone hi hn)⟩
      obtain ⟨i, hi⟩ := hany t
      exact ⟨i, fun e => hn (e ▸ hi), hi⟩
    rw [this]
    exact isOpen_biUnion fun i _ => hopen i
  have hcone : ∀ t, D.track j p t ∈ cone D.radius := eq_univ_iff_forall.1 huniv
  have hder : ∀ t, HasDerivAt (D.track j p)
      (D.track j p t - pull D.radius (D.track j p t)) t := fun t =>
    (D.hasDerivAt_track j p t).congr_deriv (D.coord_secondCoord_field (hcone t))
  have hright : ∀ t, 1 / 2 - 3 * D.radius ^ 2 < (D.track j p t).re := fun t => by
    by_contra! hle
    refine h ((D.tendsto_flow_iff t).1 (D.tendsto_origin_of_segment fun r hr => ?_))
    have hc : D.coord j (r • secondCoord (D.flow t p)) = r • D.track j p t := D.coord_smul j _ _
    have hmem : D.coord j (r • secondCoord (D.flow t p)) ∈ cone D.radius := by
      rw [hc]
      obtain ⟨a, b⟩ := hcone t
      refine ⟨by simpa using mul_pos hr.1 a, ?_⟩
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos hr.1]
      nlinarith [mul_lt_mul_of_pos_left b hr.1]
    rw [D.correction_of_mem_cone hmem, pull_eq_zero (weight_eq_zero hε ?_), mul_zero]
    rw [hc, Complex.smul_re, smul_eq_mul]
    exact le_trans (mul_le_of_le_one_left (hcone t).1.le hr.2) hle
  refine ⟨j, fun t => ⟨hcone t, ?_, hright t⟩⟩
  set x := fun s => (D.track j p s).re
  set y := fun s => (D.track j p s).im
  set P := fun s => weight D.radius (D.track j p s)
  have hx : ∀ s, HasDerivAt x (x s - P s * (3 / 4)) s := fun s => by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hder s)).congr_deriv ?_
    simp [x, P, pull_re]
  have hy : ∀ s, HasDerivAt y (y s - P s * (2 * y s)) s := fun s => by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hder s)).congr_deriv ?_
    simp [y, P, pull_im]
  have hP0 : ∀ s, 0 ≤ P s := fun s => weight_nonneg _ _
  have hP1 : ∀ s, P s ≤ 1 := fun s => weight_le_one _ _
  by_contra hne
  -- the height stays nonzero
  have hy0 : ∀ s, y s ≠ 0 := fun s hs => by
    have hdown : Antitone fun u => y u ^ 2 * Real.exp (-2 * u) :=
      antitone_of_hasDerivAt_nonpos (fun u => ((hy u).fun_pow 2).fun_mul
        ((hasDerivAt_id u).const_mul (-2 : ℝ)).exp) fun u => by
      have := mul_nonneg (mul_nonneg (hP0 u) (sq_nonneg (y u))) (Real.exp_pos (-2 * u)).le
      simp only [id, Pi.zero_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      nlinarith
    have hup : Monotone fun u => y u ^ 2 * Real.exp (2 * u) :=
      monotone_of_hasDerivAt_nonneg (fun u => ((hy u).fun_pow 2).fun_mul
        ((hasDerivAt_id u).const_mul (2 : ℝ)).exp) fun u => by
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 (hP1 u)) (sq_nonneg (y u)))
        (Real.exp_pos (2 * u)).le
      simp only [id, Pi.zero_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      nlinarith
    have hsq : y t ^ 2 ≤ 0 := by
      rcases le_total s t with hst | hst
      · exact nonpos_of_mul_nonpos_left ((hdown hst).trans (by simp [hs])) (Real.exp_pos _)
      · exact nonpos_of_mul_nonpos_left ((hup hst).trans (by simp [hs])) (Real.exp_pos _)
    exact hne (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _)))
  set x₀ := 1 / 2 - 3 * D.radius ^ 2
  have hx0 : 0 < x₀ := by simp only [x₀]; nlinarith [D.le]
  have hmono : Monotone fun u => x u - 2 * (Real.log (y u) - Real.log (x u)) - x₀ * u := by
    refine monotone_of_hasDerivAt_nonneg (fun u => (((hx u).fun_sub
      ((((hy u).log (hy0 u)).fun_sub ((hx u).log (hcone u).1.ne')).const_mul 2))).fun_sub
        ((hasDerivAt_id u).const_mul x₀)) fun u => ?_
    have h1 : (D.track j p u).re ≤ x u - P u * (3 / 4) -
        2 * ((y u - P u * (2 * y u)) / y u - (x u - P u * (3 / 4)) / x u) :=
      lyapunov_pos hε D.le (hy0 u) (hcone u).1
    simp only [mul_one]
    change 0 ≤ _
    linarith [hright u]
  set L := Real.log (16 * D.radius / 3)
  have hlow : ∀ u, x₀ - 2 * L ≤ x u - 2 * (Real.log (y u) - Real.log (x u)) := fun u => by
    have h1 : Real.log (y u) ≤ L + Real.log (x u) := by
      rw [← Real.log_abs, ← Real.log_mul (by positivity) (hcone u).1.ne']
      exact Real.log_le_log (abs_pos.2 (hy0 u)) (hcone u).2.le
    linarith [hright u]
  set A := x 0 - 2 * (Real.log (y 0) - Real.log (x 0))
  set u := min 0 ((x₀ - 2 * L - A - 1) / x₀)
  have h1 := hmono (show u ≤ 0 from min_le_left _ _)
  have h2 : u * x₀ ≤ x₀ - 2 * L - A - 1 := (le_div_iff₀ hx0).1 (min_le_right _ _)
  have h3 := hlow u
  simp only [mul_zero, sub_zero] at h1
  linarith

/-- The saddle beyond a hole. -/
def saddle (j : Fin k) : E4 := liftSecond (D.dir j * (3 / 4 : ℝ))

/-- A saddle sits at `3/4` in its direction. -/
theorem coord_saddle (j : Fin k) : D.coord j (secondCoord (D.saddle j)) = (3 / 4 : ℝ) := by
  rw [saddle, secondCoord_liftSecond, coord_dir_mul]

/-- Different holes have different saddles. -/
theorem saddle_injective : Injective D.saddle := fun i j h => D.dir_injective <| by
  have h := congrArg secondCoord h
  simp only [saddle, secondCoord_liftSecond] at h
  exact mul_right_cancel₀ (by norm_num) h

/-- Near the plane `w = 0` the field is radial. -/
theorem field_eq_self {p : E4} (hp : ‖secondCoord p‖ < 1 / 4) : D.field p = p := by
  rw [field, D.correction_eq_zero fun j => by_contra fun h => ?_, map_zero, sub_zero]
  have h1 := (mem_box_of_weight_ne_zero D.pos h).1
  have h2 := Complex.re_le_norm (D.coord j (secondCoord p))
  rw [D.norm_coord] at h2
  nlinarith [D.le, D.pos]

/-- The origin is a linear source. -/
theorem isLinearZero_origin : IsLinearZero D.field 0 0 := by
  refine ⟨Nat.zero_le _, OpenPartialHomeomorph.ofSet (ball 0 (1 / 4)) isOpen_ball,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ contMDiffOn_id contMDiffOn_id,
    by simp, by simp, fun x hx l => ?_⟩
  rw [D.field_eq_self ((norm_secondCoord_le x).trans_lt (mem_ball_zero_iff.1 hx))]
  change differential (𝓡 4) (𝓡 4) id x x l = _
  rw [show differential (𝓡 4) (𝓡 4) id x x = x from by
    change mfderiv (𝓡 4) (𝓡 4) id x x = x
    rw [mfderiv_eq_fderiv, fderiv_id]
    rfl]
  simp [morseSign]

/-- The linear part of the coordinates at a saddle. -/
def saddleMap (j : Fin k) : E4 ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[(D.coord j (secondCoord p)).im, (D.coord j (secondCoord p)).re, p 0, p 1]
      invFun := fun r => !₂[r 2, r 3, (D.dir j * ⟨r 1, r 0⟩).re, (D.dir j * ⟨r 1, r 0⟩).im]
      map_add' := fun p q => by
        ext l
        fin_cases l <;> simp [coord, secondCoord] <;> ring
      map_smul' := fun r p => by
        ext l
        fin_cases l <;> simp [coord, secondCoord] <;> ring
      left_inv := fun p => by
        ext l
        have h := D.dir_mul_coord j (secondCoord p)
        rw [Complex.ext_iff] at h
        simp only [Complex.mul_re, Complex.mul_im, secondCoord] at h
        fin_cases l <;> simp [Complex.mul_re, Complex.mul_im, h.1, h.2, secondCoord]
      right_inv := fun r => by
        ext l
        have h := D.coord_dir_mul j ⟨r 1, r 0⟩
        rw [Complex.ext_iff] at h
        fin_cases l <;>
          simp [secondCoord, Complex.eta, -Complex.mul_re, -Complex.mul_im, h.1, h.2] }

/-- Each saddle is a linear zero of index one. -/
theorem isLinearZero_saddle (j : Fin k) : IsLinearZero D.field (D.saddle j) 1 := by
  set A := D.saddleMap j
  set q := A (D.saddle j)
  set c : E4 ≃ₜ E4 := A.toHomeomorph.trans (Homeomorph.addRight (-q))
  set S : Set E4 := {p | |(D.coord j (secondCoord p)).re - 3 / 4| < 1 / 16 ∧
    |(D.coord j (secondCoord p)).im| < D.radius}
  have hcont : Continuous fun p : E4 => D.coord j (secondCoord p) :=
    continuous_const.mul continuous_secondCoord
  have hS : IsOpen S := (isOpen_lt ((Complex.continuous_re.comp hcont).sub continuous_const).abs
    continuous_const).inter (isOpen_lt (Complex.continuous_im.comp hcont).abs continuous_const)
  refine ⟨by norm_num, c.toOpenPartialHomeomorph.restrOpen S hS,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (A.contDiff.add contDiff_const).contMDiff.contMDiffOn
      (A.symm.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn,
    ⟨mem_univ _, ?_, ?_⟩, ?_, fun p hp l => ?_⟩
  · simp [D.coord_saddle]
  · simp [D.coord_saddle, D.pos]
  · change A (D.saddle j) + -q = 0
    exact add_neg_cancel q
  obtain ⟨-, hp1, hp2⟩ := hp
  have hx := abs_lt.1 hp1
  have hu : D.coord j (secondCoord p) ∈ cone D.radius :=
    ⟨by linarith, hp2.trans_le (by nlinarith [D.pos])⟩
  have hw : weight D.radius (D.coord j (secondCoord p)) = 1 :=
    weight_eq_one D.pos (by nlinarith [D.pos]) (by linarith) hp2.le
  have hd : differential (𝓡 4) (𝓡 4) (c.toOpenPartialHomeomorph.restrOpen S hS) p (D.field p) =
      A (D.field p) := by
    unfold differential
    rw [mfderiv_eq_fderiv,
      show ⇑(c.toOpenPartialHomeomorph.restrOpen S hS) = fun x => A x + -q from rfl,
      fderiv_add_const, A.fderiv]
    rfl
  rw [hd]
  change A (D.field p) l = morseSign 1 l * (A p + -q) l
  have hf := D.coord_secondCoord_field hu
  have hz := D.field_apply_first p
  have hq : ∀ l, q l = ![0, 3 / 4, 0, 0] l := fun l => by
    fin_cases l <;> simp [q, A, saddleMap, D.coord_saddle] <;> simp [saddle, liftSecond_apply]
  fin_cases l <;>
    simp [A, saddleMap, morseSign, hf, pull_re, pull_im, hw, hz.1, hz.2, hq] <;> ring

/-- The first coordinate of an orbit grows exponentially. -/
theorem flow_first (p : E4) (t : ℝ) {l : Fin 4} (hl : l = 0 ∨ l = 1) :
    D.flow t p l = Real.exp t * p l := by
  have hfl : ∀ q, D.field q l = q l := fun q => by
    rcases hl with rfl | rfl
    exacts [(D.field_apply_first q).1, (D.field_apply_first q).2]
  have hd : ∀ s, HasDerivAt (fun s => D.flow s p l * Real.exp (-s)) 0 s := fun s =>
    (((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt s
      (D.hasDerivAt_flow p s)).mul (hasDerivAt_neg s).exp).congr_deriv (by simp [hfl])
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [D.isFlowOf_flow.map_zero, neg_zero, Real.exp_zero, mul_one] at h
  rw [← h, mul_comm, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The saddles are fixed by the flow. -/
theorem flow_saddle (j : Fin k) (t : ℝ) : D.flow t (D.saddle j) = D.saddle j := by
  have hf : D.field (D.saddle j) = 0 := by
    have hc : D.coord j (secondCoord (D.saddle j)) ∈ cone D.radius := by
      rw [D.coord_saddle]
      exact ⟨by simp, by simpa using D.pos⟩
    have hw : weight D.radius (D.coord j (secondCoord (D.saddle j))) = 1 := by
      rw [D.coord_saddle]
      exact weight_eq_one D.pos (by simp; nlinarith [D.pos]) (by simp; norm_num)
        (by simp [D.pos.le])
    rw [field, D.correction_of_mem_cone hc, saddle, secondCoord_liftSecond, coord_dir_mul]
    rw [D.coord_saddle] at hw
    simp only [pull, hw, one_smul, Complex.ofReal_im, mul_zero]
    exact sub_eq_zero.2 rfl
  have h := D.eqOn_flow (γ := fun _ => D.saddle j) (a := min t 0) (b := max t 0) (min_le_right _ _)
    (le_max_right _ _) (fun s _ => by rw [hf]; exact hasDerivAt_const s _)
    ⟨min_le_left _ _, le_max_left _ _⟩
  exact h

/-- Along an orbit in a cone, the velocity of the real direction coordinate. -/
theorem hasDerivAt_track_re {j : Fin k} {p : E4} (hcone : ∀ t, D.track j p t ∈ cone D.radius)
    (t : ℝ) : HasDerivAt (fun s => (D.track j p s).re)
      ((D.track j p t).re - weight D.radius (D.track j p t) * (3 / 4)) t := by
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((D.hasDerivAt_track j p t).congr_deriv
    (D.coord_secondCoord_field (hcone t)))).congr_deriv ?_
  simp [track, pull_re]

/-- Every point outside the holes comes from the origin or a saddle. -/
theorem mem_lowBasin {p : E4} (h : ∀ j, D.radius ≤ ‖secondCoord p - D.dir j / 2‖) :
    p ∈ lowBasin D.flow 0 D.saddle := by
  by_cases h0 : Tendsto (fun t => D.flow t p) atBot (𝓝 0)
  · exact .inl h0
  obtain ⟨j, hj⟩ := D.exists_axis h0
  refine .inr ⟨j, ?_⟩
  set x := fun s => (D.track j p s).re
  have hε := D.pos
  have hx := D.hasDerivAt_track_re (j := j) (p := p) fun t => (hj t).1
  have hstart : 1 / 2 + D.radius ≤ x 0 := by
    have hu : D.track j p 0 = (x 0 : ℂ) := Complex.ext (by simp [x]) (by simp [(hj 0).2.1])
    have := h j
    rw [← D.norm_coord j, show D.coord j (secondCoord p - D.dir j / 2) = ((x 0 - 1 / 2 : ℝ) : ℂ) by
      rw [coord, mul_sub, ← coord, ← coord, show D.dir j / 2 = D.dir j * (1 / 2 : ℂ) by ring,
        D.coord_dir_mul, Complex.ofReal_sub, ← hu, track, D.isFlowOf_flow.map_zero]
      norm_num, Complex.norm_real, Real.norm_eq_abs] at this
    rcases le_abs.1 this with h1 | h1
    · linarith
    · nlinarith [(hj 0).2.2, D.le, show x 0 = (D.track j p 0).re from rfl]
  have hone : ∀ s, 1 / 2 + D.radius ≤ x s → x s ≤ 13 / 16 →
      weight D.radius (D.track j p s) = 1 := fun s h1 h2 =>
    weight_eq_one hε (by change _ ≤ x s; nlinarith) h2 (by simp [(hj s).2.1, hε.le])
  have hstay : ∀ t ≤ 0, 1 / 2 + D.radius ≤ x t := fun t ht => by
    have hg : ∀ s : ℝ, HasDerivAt (fun s => -x (-s))
        (x (-s) - weight D.radius (D.track j p (-s)) * (3 / 4)) s := fun s => by
      simpa [x, Function.comp_def, Pi.neg_def] using ((hx (-s)).comp s (hasDerivAt_neg s)).neg
    have := image_le_of_deriv_right_lt_deriv_boundary (a := (0 : ℝ)) (b := -t)
      (f := fun s => -x (-s)) (B := fun _ => -(1 / 2 + D.radius)) (B' := fun _ => (0 : ℝ))
      (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => (hg s).hasDerivWithinAt)
      (by simpa using hstart) (fun s => hasDerivAt_const s _) (fun s _ he => by
        have he' : x (-s) = 1 / 2 + D.radius := neg_inj.1 he
        rw [hone (-s) he'.ge (by linarith [D.le]), he']
        linarith [D.le]) (x := -t) ⟨by linarith, le_rfl⟩
    simp only [neg_neg, neg_le_neg_iff] at this
    exact this
  have hbound : ∀ t ≤ 0, (x t - 3 / 4) ^ 2 * Real.exp (-2 * t) ≤ (x 0 - 3 / 4) ^ 2 := by
    intro t ht
    have hd := fun s : ℝ => (((hx s).sub_const (3 / 4)).fun_pow 2).fun_mul
      ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic (0 : ℝ))
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
      (fun s hs => ?_)
    · simpa [x] using hm ht self_mem_Iic ht
    rw [interior_Iic] at hs
    have key : (x s - 3 / 4) ^ 2 ≤
        (x s - 3 / 4) * (x s - weight D.radius (D.track j p s) * (3 / 4)) := by
      rcases le_total (x s) (3 / 4) with h1 | h1
      · rw [hone s (hstay s hs.le) (by linarith)]
        nlinarith
      · nlinarith [weight_le_one D.radius (D.track j p s)]
    have := mul_le_mul_of_nonneg_right key (Real.exp_pos (-2 * s)).le
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    change (x s - 3 / 4) ^ 2 * _ ≤ _ at this
    nlinarith
  have hxt : Tendsto x atBot (𝓝 (3 / 4)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm'
      (a := fun t => |x 0 - 3 / 4| * Real.exp t) ?_ (by
        simpa using Real.tendsto_exp_atBot.const_mul |x 0 - 3 / 4|))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    have h1 := mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_pos (2 * t)).le
    rw [mul_assoc, ← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero, mul_one] at h1
    simpa using h1
  have heq : ∀ t, D.flow t p =
      Real.exp t • (p - liftSecond (secondCoord p)) + liftSecond (D.dir j * x t) := fun t => by
    have hu : D.track j p t = (x t : ℂ) := Complex.ext (by simp [x]) (by simp [(hj t).2.1])
    have hw := D.dir_mul_coord j (secondCoord (D.flow t p))
    rw [← track, hu] at hw
    ext l
    fin_cases l <;>
      simp [liftSecond_apply, D.flow_first p t (.inl rfl), D.flow_first p t (.inr rfl)]
    · have := congrArg Complex.re hw
      simp [secondCoord] at this ⊢
      linarith
    · have := congrArg Complex.im hw
      simp [secondCoord] at this ⊢
      linarith
  simp only [heq]
  simpa [saddle] using (Real.tendsto_exp_atBot.smul_const (p - liftSecond (secondCoord p))).add
    ((liftSecond.continuous.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp hxt).const_mul (D.dir j)))

/-- Every branch into a saddle comes from the origin. -/
theorem branch (u : Fin k) (p : E4) (hp : p ≠ D.saddle u)
    (hlim : Tendsto (fun t => D.flow t p) atTop (𝓝 (D.saddle u))) :
    Tendsto (fun t => D.flow t p) atBot (𝓝 0) := by
  by_contra h0
  obtain ⟨j, hj⟩ := D.exists_axis h0
  have hε := D.pos
  have hlt : Tendsto (D.track j p) atTop (𝓝 (D.coord j (D.dir u * (3 / 4 : ℝ)))) := by
    have hc : Continuous fun q : E4 => D.coord j (secondCoord q) :=
      continuous_const.mul continuous_secondCoord
    have h := (hc.tendsto (D.saddle u)).comp hlim
    simp only [saddle, secondCoord_liftSecond] at h
    exact h
  set a := conj (D.dir j) * D.dir u with ha
  have hca : D.coord j (D.dir u * (3 / 4 : ℝ)) = a * (3 / 4 : ℝ) := by rw [coord, ha, mul_assoc]
  rw [hca] at hlt
  have hre : 1 / 2 - 3 * D.radius ^ 2 ≤ a.re * (3 / 4) := by
    simpa using ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlt)
      (.of_forall fun t => (hj t).2.2.le)
  have him : a.im = 0 := by
    have h := tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlt)
      (tendsto_const_nhds.congr fun t => ((hj t).2.1).symm)
    simpa using h
  have hn : a.re ^ 2 = 1 := by
    have := Complex.sq_norm a
    rw [ha, norm_mul, Complex.norm_conj, D.norm_dir, D.norm_dir, ← ha, Complex.normSq_apply,
      him] at this
    linarith
  have hre1 : a.re = 1 := (sq_eq_one_iff.1 hn).resolve_right fun h => by
    rw [h] at hre
    nlinarith [D.le]
  have ha1 : a = 1 := Complex.ext (by simpa using hre1) (by simpa using him)
  obtain rfl : u = j := D.dir_injective (by
    have := congrArg (D.dir j * ·) ha1
    simp only [ha, mul_one] at this
    rwa [← coord, D.dir_mul_coord] at this)
  rw [ha1, one_mul] at hlt
  set x := fun s => (D.track u p s).re
  have hx := D.hasDerivAt_track_re (j := u) (p := p) fun t => (hj t).1
  have hxlim : Tendsto x atTop (𝓝 (3 / 4)) := by
    simpa [x, Function.comp_def] using (Complex.continuous_re.tendsto _).comp hlt
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hxlim.eventually
    (Ioo_mem_nhds (show (11 : ℝ) / 16 < 3 / 4 by norm_num)
      (show (3 : ℝ) / 4 < 13 / 16 by norm_num)))
  have hd := fun s : ℝ => ((hx s).sub_const (3 / 4)).fun_pow 2
  have hm : MonotoneOn (fun s => (x s - 3 / 4) ^ 2) (Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
      fun s hs => ?_
    rw [interior_Ici] at hs
    obtain ⟨h1, h2⟩ := hT s hs.le
    rw [weight_eq_one hε (by change _ ≤ x s; nlinarith) h2.le (by simp [(hj s).2.1, hε.le])]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul]
    nlinarith [sq_nonneg (x s - 3 / 4)]
  have hT0 : (x T - 3 / 4) ^ 2 ≤ 0 := by
    refine ge_of_tendsto (f := fun s => (x s - 3 / 4) ^ 2) ?_
      ((eventually_ge_atTop T).mono fun s hs => hm self_mem_Ici hs hs)
    simpa using (hxlim.sub_const (3 / 4)).pow 2
  have hxT : x T = 3 / 4 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm hT0 (sq_nonneg _)))
  have hz : ∀ l : Fin 4, l = 0 ∨ l = 1 → p l = 0 := fun l hl => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.tendsto (D.saddle u)).comp hlim
    have hs : EuclideanSpace.proj (𝕜 := ℝ) l (D.saddle u) = 0 := by
      rcases hl with rfl | rfl <;> simp [saddle, liftSecond_apply]
    rw [hs] at h
    have h' : Tendsto (fun t => Real.exp t * p l) atTop (𝓝 0) :=
      h.congr fun t => by simp [D.flow_first p t hl]
    refine tendsto_nhds_unique tendsto_const_nhds ?_ (l := (atTop : Filter ℝ)) (f := fun _ => p l)
    simpa [mul_right_comm, ← Real.exp_add] using h'.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hpT : D.flow T p = D.saddle u := by
    have hu : D.track u p T = ((3 / 4 : ℝ) : ℂ) :=
      Complex.ext (by simpa [x] using hxT) (by simp [(hj T).2.1])
    have hw := D.dir_mul_coord u (secondCoord (D.flow T p))
    rw [← track, hu, Complex.ext_iff] at hw
    simp only [secondCoord, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, zero_add] at hw
    ext l
    fin_cases l <;>
      simp [saddle, liftSecond_apply, D.flow_first p T (.inl rfl), D.flow_first p T (.inr rfl),
        hz 0 (.inl rfl), hz 1 (.inr rfl), hw.1, hw.2]
  refine hp ?_
  rw [← D.isFlowOf_flow.map_zero p, show (0 : ℝ) = -T + T by ring, D.isFlowOf_flow.map_add, hpT,
    D.flow_saddle]

/-- The field is a low system over the saddles. -/
theorem isLowSystem : IsLowSystem D.field D.flow 0 D.saddle where
  isFlow := D.isFlowOf_flow
  contMDiff_field := contMDiff_vectorSpace_iff_contDiff.2 D.contDiff_field
  source := D.isLinearZero_origin
  saddle := D.isLinearZero_saddle
  injective := D.saddle_injective
  branch := D.branch

/-- The field leaves the stretched spheres. -/
theorem exists_outward {η : ℝ} (p : E4) (hp : stretchSq η p = 1) :
    ∃ d > 0, HasDerivAt (fun t => stretchSq η (D.flow t p)) d 0 := by
  have hw : HasDerivAt (fun t => secondCoord (D.flow t p)) (secondCoord (D.field p)) 0 := by
    simpa [Function.comp_def, secondCoordL_apply, D.isFlowOf_flow.map_zero] using
      secondCoordL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (D.hasDerivAt_flow p 0)
  have hl : ∀ l : Fin 4, HasDerivAt (fun t => D.flow t p l) (D.field p l) 0 := fun l => by
    simpa [Function.comp_def, D.isFlowOf_flow.map_zero] using
      (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (D.hasDerivAt_flow p 0)
  refine ⟨_, ?_, ((((hl 0).fun_pow 2).fun_add ((hl 1).fun_pow 2)).div_const (η ^ 2)).fun_add
    hw.norm_sq⟩
  simp only [D.isFlowOf_flow.map_zero, D.field_apply_first p, secondCoord_field, inner_sub_right,
    real_inner_self_eq_norm_sq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have he : (2 * p 0 * p 0 + 2 * p 1 * p 1) / η ^ 2 =
      2 * ((p 0 ^ 2 + p 1 ^ 2) / η ^ 2) := by ring
  rw [stretchSq] at hp
  rw [he]
  suffices (inner ℝ (secondCoord p) (D.correction (secondCoord p)) : ℝ) < 1 by linarith
  by_cases hc : ∀ j, weight D.radius (D.coord j (secondCoord p)) = 0
  · simp [D.correction_eq_zero hc]
  push Not at hc
  obtain ⟨j, hj⟩ := hc
  rw [D.correction_of_mem_cone (mem_cone_of_weight_ne_zero D.pos D.le hj)]
  refine lt_of_eq_of_lt ?_ (weight_mul_lt_one D.pos D.le (D.coord j (secondCoord p)))
  nth_rewrite 1 [← D.dir_mul_coord j (secondCoord p)]
  rw [Complex.inner, map_mul, show D.dir j * pull D.radius (D.coord j (secondCoord p)) *
      (conj (D.dir j) * conj (D.coord j (secondCoord p))) = (D.dir j * conj (D.dir j)) *
      (pull D.radius (D.coord j (secondCoord p)) * conj (D.coord j (secondCoord p))) by ring,
    Complex.mul_conj', D.norm_dir]
  simp [pull_re, pull_im]
  ring

/-- The field runs into the holes. -/
theorem exists_inward (p : E4) (j : Fin k) (hp : ‖secondCoord p - D.dir j / 2‖ = D.radius) :
    ∃ d < 0, HasDerivAt (fun t => ‖secondCoord (D.flow t p) - D.dir j / 2‖ ^ 2) d 0 := by
  have hε := D.pos
  set u := D.coord j (secondCoord p) with hu
  have he : ∀ w : ℂ, ‖w - D.dir j / 2‖ = ‖D.coord j w - (1 / 2 : ℝ)‖ := fun w => by
    rw [← D.norm_coord j (w - D.dir j / 2), coord, mul_sub, ← coord, ← coord,
      show D.dir j / 2 = D.dir j * (1 / 2 : ℂ) by ring, D.coord_dir_mul]
    norm_num
  have hs : (u.re - 1 / 2) ^ 2 + u.im ^ 2 = D.radius ^ 2 := by
    rw [← hp, he, Complex.sq_norm, Complex.normSq_apply]
    simp [← hu]
    ring
  have hx : |u.re - 1 / 2| ≤ D.radius := abs_le_of_sq_le_sq (by nlinarith) hε.le
  have hy : |u.im| ≤ D.radius := abs_le_of_sq_le_sq (by nlinarith) hε.le
  have hcone : u ∈ cone D.radius :=
    ⟨by linarith [abs_le.1 hx, D.le], hy.trans_lt (by nlinarith [abs_le.1 hx, D.le])⟩
  refine ⟨2 * inner ℝ (u - (1 / 2 : ℝ)) (u - pull D.radius u), ?_, ?_⟩
  · refine mul_neg_of_pos_of_neg two_pos (lt_of_eq_of_lt ?_ (inner_circle_neg hε D.le hs))
    rw [Complex.inner]
    simp [pull_re, pull_im]
    ring
  · simp only [he]
    have h := ((D.hasDerivAt_track j p 0).sub_const ((1 / 2 : ℝ) : ℂ)).norm_sq
    simpa only [track, D.isFlowOf_flow.map_zero, D.coord_secondCoord_field hcone, ← hu] using h

end Holes

end Kirby.PlanarHole

namespace Kirby

open PlanarHole

/-- For every number of discs there is a low system on four-space with a saddle for each, whose
low part contains the hollow ball of the discs, whose orbits leave the stretched spheres and run
into the holes, and whose zeros of index at most one are inside every stretched hollow ball. -/
theorem exists_planarSystem (k : ℕ) :
    ∃ (c : Fin k → ℂ) (ε : ℝ)
      (Y : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (ψ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (z : Fin k → EuclideanSpace ℝ (Fin 4)),
      IsDotConfiguration (range c) ε ∧ Injective c ∧ IsLowSystem Y ψ 0 z ∧
      squeezedHollow c ε 1 ⊆ lowBasin ψ 0 z ∧
      (∀ η : ℝ, (0 : EuclideanSpace ℝ (Fin 4)) ∈ openSqueezedHollow c ε η ∧
        ∀ u, z u ∈ openSqueezedHollow c ε η) ∧
      (∀ η p, stretchSq η p = 1 → ∃ d > 0,
        HasDerivAt (fun t => stretchSq η (ψ t p)) d 0) ∧
      ∀ p i, ‖secondCoord p - c i‖ = ε → ∃ d < 0,
        HasDerivAt (fun t => ‖secondCoord (ψ t p) - c i‖ ^ 2) d 0 := by
  obtain ⟨D⟩ := nonempty_holes k
  have hhalf : ∀ i, ‖D.dir i / 2‖ = 1 / 2 := fun i => by
    rw [norm_div, D.norm_dir, RCLike.norm_ofNat]
  have hdist : ∀ i j, ‖D.dir i / 2 - D.dir j / 2‖ = ‖D.dir i - D.dir j‖ / 2 := fun i j => by
    rw [← sub_div, norm_div, RCLike.norm_ofNat]
  refine ⟨fun i => D.dir i / 2, D.radius, D.field, D.flow, D.saddle,
    ⟨finite_range _, D.pos, ?_, ?_⟩,
    fun i j h => D.dir_injective ((div_left_inj' two_ne_zero).1 h),
    D.isLowSystem, fun p hp => D.mem_lowBasin hp.2, fun η => ⟨⟨?_, fun i => ?_⟩, fun u => ?_⟩,
    fun η p => D.exists_outward p, D.exists_inward⟩
  · rintro _ ⟨i, rfl⟩
    rw [hhalf]
    linarith [D.le]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rw [hdist]
    have := D.separated i j fun h => hne (by rw [h])
    linarith [D.pos]
  · simp [stretchSq, ← secondCoordL_apply]
  · rw [← secondCoordL_apply, map_zero, zero_sub, norm_neg, hhalf]
    linarith [D.le]
  · have hw : secondCoord (D.saddle u) = D.dir u * (3 / 4 : ℝ) := secondCoord_liftSecond _
    have hn : ‖secondCoord (D.saddle u)‖ = 3 / 4 := by
      rw [hw, norm_mul, D.norm_dir, one_mul, Complex.norm_real]
      norm_num
    refine ⟨?_, fun i => ?_⟩
    · rw [stretchSq, hn, PlanarHole.Holes.saddle]
      simp [liftSecond_apply]
      norm_num
    · have := norm_sub_norm_le (secondCoord (D.saddle u)) (D.dir i / 2)
      rw [hn, hhalf] at this
      linarith [D.le]

end Kirby

end
