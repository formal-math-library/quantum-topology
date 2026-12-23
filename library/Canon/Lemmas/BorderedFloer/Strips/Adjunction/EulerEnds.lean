/-
The order of the turns of a domain at the puncture.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerSectors
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerWeight
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.FieldOrder

/-!
# The ends at the puncture

Along a small circle round the puncture the pairing of the model with the field is the spin of
the profile times a number with positive real part, whose argument tends to minus a right angle
just after a ray and to a right angle just before the next one.  So over a sector the square gains
one turn plus half the increase of the side, and with the sum over the sectors this gives twice
the order of the turns of a domain at the puncture.

## Main definitions

* `BorderedFloer.Strips.Adjunction.rayPairing`: the model's pairing with the radial field.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_sector_angle`: the angle over a sector.
* `BorderedFloer.Strips.Adjunction.hasOrder_domainTurn_puncture`: the order at the puncture.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter HeegaardFloer BorderedFloer.DomainFiniteness
open FloerAnalysis FloerAnalysis.RegionIndex FloerAnalysis.TransverseField SymmetricProductSpace

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {f : ℂ → ℝ}

variable (H) in
/-- The product of the conjugate gradient of the model at the puncture with the point. -/
def rayPairing (z : ℂ) : ℂ :=
  conj (dualVector (fderiv ℝ (endModel H.angle) z)) * z

variable (H) in
/-- It is continuous. -/
theorem continuous_rayPairing : Continuous (rayPairing H) := by
  have hd := (contDiff_endModel H.angle).continuous_fderiv (by simp)
  refine (Complex.continuous_conj.comp ?_).mul continuous_id
  exact (Complex.equivRealProdCLM.symm.continuous.comp
    ((hd.clm_apply continuous_const (g := fun _ => (1 : ℂ))).prodMk
      (hd.clm_apply continuous_const (g := fun _ => Complex.I)))).congr fun y => by
    apply Complex.ext <;> simp [dualVector, Complex.equivRealProdCLM_symm_apply]

/-- Its parts are the derivatives along the ray and across. -/
theorem rayPairing_parts (z : ℂ) :
    (rayPairing H z).re = fderiv ℝ (endModel H.angle) z z ∧
      (rayPairing H z).im = -fderiv ℝ (endModel H.angle) z (Complex.I * z) := by
  refine ⟨(apply_eq_re _ _).symm, ?_⟩
  rw [apply_eq_re _ (Complex.I * z), rayPairing, mul_left_comm, Complex.I_mul_re, neg_neg]

/-- Off the rays its real part is positive. -/
theorem re_rayPairing_pos {r θ : ℝ} (hr : 0 < r)
    (hoff : ∀ q, Complex.exp ((θ : ℂ) * Complex.I) ≠
      Complex.exp ((H.angle q : ℂ) * Complex.I)) :
    0 < (rayPairing H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [(rayPairing_parts _).1]
  refine endModel_radial_pos _ fun h0 => ?_
  rcases endModel_eq_zero.1 h0 with h | ⟨q, hq⟩
  · exact mul_ne_zero hr' (Complex.exp_ne_zero _) h
  · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hr.le] at hq
    exact hoff q (mul_left_cancel₀ hr' hq)

/-- The angle of a number with positive real part, when it is beyond the diagonals. -/
theorem arg_beyond_diagonal {w : ℂ} (hw : 0 < w.re) :
    (w.im < -w.re → Complex.arg w ∈ Ioo (-(π / 2)) (-(π / 4))) ∧
      (w.re < w.im → Complex.arg w ∈ Ioo (π / 4) (π / 2)) := by
  have hb : Complex.arg w ∈ Ioo (-(π / 2)) (π / 2) :=
    abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  have harg : Complex.arg w = Real.arctan (w.im / w.re) := by
    rw [← Complex.tan_arg, Real.arctan_tan hb.1 hb.2]
  constructor <;> intro h
  · refine ⟨hb.1, ?_⟩
    rw [harg, ← Real.arctan_one, ← Real.arctan_neg]
    exact Real.arctan_strictMono (by rw [div_lt_iff₀ hw]; linarith)
  · refine ⟨?_, hb.2⟩
    rw [harg, ← Real.arctan_one]
    exact Real.arctan_strictMono (by rw [lt_div_iff₀ hw]; linarith)

/-- The spin turns by half the angle of the profile. -/
theorem exp_angle_sum (z w : ℂ) (hw : w ≠ 0) :
    Complex.exp (((π * f z + 2 * Complex.arg w : ℝ) : ℂ) * Complex.I) =
      (w * spin f z) ^ 2 / ‖(w * spin f z) ^ 2‖ := by
  rw [show (((π * f z + 2 * Complex.arg w : ℝ) : ℂ) * Complex.I) =
      ((2 : ℕ) : ℂ) * (((π / 2 * f z : ℝ) : ℂ) * Complex.I) +
        ((2 : ℕ) : ℂ) * ((Complex.arg w : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
    HeegaardFloer.ModelDisk.exp_arg_mul_I hw, norm_pow, norm_mul, norm_spin, mul_one]
  rw [spin]
  push_cast
  ring

/-- **Next to a ray.**  The profile is near the side, and the pairing beyond a diagonal. -/
theorem eventually_beside_ray (hf : IsEndProfile H f) {r : ℝ} (hr : 0 < r) {c : ℝ}
    {qc : Fin (4 * k)}
    (hc : Complex.exp ((c : ℂ) * Complex.I) = Complex.exp ((H.angle qc : ℂ) * Complex.I)) :
    let z := fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ∀ᶠ θ in 𝓝 c, |π * f (z θ) - π * endSign Z qc| < π / 2 ∧
      ((c < θ → (rayPairing H (z θ)).im < -(rayPairing H (z θ)).re) ∧
        (θ < c → (rayPairing H (z θ)).re < (rayPairing H (z θ)).im)) := by
  intro z
  have hπ := Real.pi_pos
  have hz0 : ∀ θ, z θ ≠ 0 := fun θ =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hzc : Continuous z := by fun_prop
  have hfc : Continuous fun θ => f (z θ) := hf.continuousOn.comp_continuous hzc fun θ => hz0 θ
  have hzc' : z c = (‖z c‖ : ℂ) * Complex.exp ((H.angle qc : ℂ) * Complex.I) := by
    simp only [z, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hr.le, hc]
  have hfv : f (z c) = endSign Z qc := by
    rw [show z c = (r : ℂ) * Complex.exp ((H.angle qc : ℂ) * Complex.I) by simp only [z, hc]]
    exact hf.ray qc r hr
  have hclose : ∀ᶠ θ in 𝓝 c, |π * f (z θ) - π * endSign Z qc| < π / 2 := by
    refine (((continuous_const.mul hfc).sub continuous_const).abs.continuousAt).eventually
      (eventually_lt_nhds ?_)
    simpa [hfv] using half_pos hπ
  have hturn := hzc.continuousAt.eventually
    (eventually_endModel_turn (injective_exp_angle H) qc (hz0 c) hzc')
  have hnear : ∀ᶠ θ in 𝓝 c, |θ - c| < π :=
    ((continuous_id.sub continuous_const).abs.continuousAt).eventually
      (eventually_lt_nhds (by simpa using hπ))
  filter_upwards [hclose, hturn, hnear] with θ h1 h2 h3
  have hy : (rayCoord (H.angle qc) (z θ)).im = r * Real.sin (θ - c) := by
    rw [rayCoord_apply, show Complex.exp (((-H.angle qc : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-c : ℝ) : ℂ) * Complex.I) by
        push_cast
        rw [neg_mul, neg_mul, Complex.exp_neg, Complex.exp_neg, hc]]
    simp only [z]
    rw [mul_left_comm, ← Complex.exp_add,
      show ((-c : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I =
        ((θ - c : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  obtain ⟨e1, e2⟩ := rayPairing_parts (H := H) (z θ)
  obtain ⟨h3l, h3r⟩ := abs_lt.1 h3
  refine ⟨h1, fun hlt => ?_, fun hgt => ?_⟩
  · have hpos : 0 < r * Real.sin (θ - c) :=
      mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hlt) h3r)
    have h4 := h2 (by rw [hy]; exact hpos.ne')
    rw [hy, abs_of_pos hpos] at h4
    have := lt_of_mul_lt_mul_left h4 hpos.le
    rw [e1, e2]
    linarith
  · have hneg : r * Real.sin (θ - c) < 0 :=
      mul_neg_of_pos_of_neg hr (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.2 hgt) (by linarith))
    have h4 := h2 (by rw [hy]; exact hneg.ne)
    rw [hy, abs_of_neg hneg, neg_mul, ← mul_neg] at h4
    have := (mul_lt_mul_left_of_neg hneg).1 h4
    rw [e1, e2]
    linarith

/-- **The angle over a sector.** -/
theorem exists_sector_angle (hf : IsEndProfile H f) {r : ℝ} (hr : 0 < r) {qa qb : Fin (4 * k)}
    {a b : ℝ} (hab : a < b)
    (ha : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((H.angle qa : ℂ) * Complex.I))
    (hb : Complex.exp ((b : ℂ) * Complex.I) = Complex.exp ((H.angle qb : ℂ) * Complex.I))
    (hoff : ∀ θ ∈ Ioo a b, ∀ q, Complex.exp ((θ : ℂ) * Complex.I) ≠
      Complex.exp ((H.angle q : ℂ) * Complex.I)) :
    let z := fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let q := fun θ : ℝ => rayPairing H (z θ) * spin f (z θ)
    (∀ θ ∈ Ioo a b, q θ ≠ 0) ∧ ∃ (A : ℝ → ℝ) (ja jb : ℤ), ContinuousOn A (Ioo a b) ∧
      (∀ θ ∈ Ioo a b, Complex.exp ((A θ : ℂ) * Complex.I) = q θ ^ 2 / ‖q θ ^ 2‖) ∧
      (∀ᶠ θ in 𝓝[>] a, |A θ - 2 * π * ja| < π) ∧
      (∀ᶠ θ in 𝓝[<] b, |A θ - 2 * π * jb| < π) ∧
      2 * (jb - ja) = 2 + endSign Z qb - endSign Z qa := by
  intro z q
  have hπ := Real.pi_pos
  have hz0 : ∀ θ, z θ ≠ 0 := fun θ =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hzc : Continuous z := by fun_prop
  have hre : ∀ θ ∈ Ioo a b, 0 < (rayPairing H (z θ)).re := fun θ hθ =>
    re_rayPairing_pos hr (hoff θ hθ)
  have hw0 : ∀ θ ∈ Ioo a b, rayPairing H (z θ) ≠ 0 := fun θ hθ h0 => by
    have := hre θ hθ
    simp [h0] at this
  have hfc : Continuous fun θ => f (z θ) := hf.continuousOn.comp_continuous hzc fun θ => hz0 θ
  refine ⟨fun θ hθ => mul_ne_zero (hw0 θ hθ) (Complex.exp_ne_zero _),
    fun θ => π * f (z θ) + 2 * Complex.arg (rayPairing H (z θ)),
    (if endSign Z qa = 1 then 0 else -1), (if endSign Z qb = 1 then 1 else 0), ?_,
    fun θ hθ => exp_angle_sum _ _ (hw0 θ hθ), ?_, ?_, ?_⟩
  · intro θ hθ
    exact ((continuousAt_const.mul hfc.continuousAt).add (continuousAt_const.mul
      ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hre θ hθ)))).comp
        (f := fun θ => rayPairing H (z θ))
        ((continuous_rayPairing H).comp hzc).continuousAt))).continuousWithinAt
  rotate_left 2
  · rcases endSign_eq (Z := Z) qa with h | h <;> rcases endSign_eq (Z := Z) qb with h' | h' <;>
      rw [h, h'] <;> norm_num
  · have hev := Ioo_mem_nhdsGT hab
    filter_upwards [nhdsWithin_le_nhds (eventually_beside_ray hf hr ha), hev]
      with θ ⟨h1, h2, _⟩ hθ
    obtain ⟨g1, g2⟩ := (arg_beyond_diagonal (hre θ hθ)).1 (h2 hθ.1)
    obtain ⟨f1, f2⟩ := abs_lt.1 h1
    rw [abs_lt]
    rcases endSign_eq (Z := Z) qa with h | h <;> rw [h] at f1 f2 ⊢ <;> push_cast at f1 f2 ⊢ <;>
      norm_num <;> constructor <;> linarith
  · have hev := Ioo_mem_nhdsLT hab
    filter_upwards [nhdsWithin_le_nhds (eventually_beside_ray hf hr hb), hev]
      with θ ⟨h1, _, h2⟩ hθ
    obtain ⟨g1, g2⟩ := (arg_beyond_diagonal (hre θ hθ)).2 (h2 hθ.2)
    obtain ⟨f1, f2⟩ := abs_lt.1 h1
    rw [abs_lt]
    rcases endSign_eq (Z := Z) qb with h | h <;> rw [h] at f1 f2 ⊢ <;> push_cast at f1 f2 ⊢ <;>
      norm_num <;> constructor <;> linarith

/-- Round a whole circle with a periodic angle of the square there is a periodic angle of the
turns. -/
theorem exists_closed_lift (n : ℤ) {q : ℝ → ℂ} {t A : ℝ → ℝ} (hq : Continuous q)
    (hq0 : ∀ θ, q θ ≠ 0) (ht : Continuous t) (hA : Continuous A)
    (hslit : ∀ θ, q θ ^ 2 ∈ Complex.slitPlane ∨ ∀ᶠ s in 𝓝 θ, t s = 0)
    (hAq : ∀ θ, Complex.exp ((A θ : ℂ) * Complex.I) = q θ ^ 2 / ‖q θ ^ 2‖) {a b : ℝ}
    (hper : A b = A a ∧ t b = t a ∧ q b = q a) :
    ∃ L : ℝ → ℝ, Continuous L ∧
      (∀ θ, Complex.exp ((L θ : ℂ) * Complex.I) = turnPower n (t θ) (q θ)) ∧ L b - L a = 0 := by
  refine ⟨fun θ => n * (A θ - t θ * Complex.arg (q θ ^ 2)), ?_, fun θ => ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun θ => continuousAt_const.mul (hA.continuousAt.sub ?_)
    rcases hslit θ with hs | h0
    · exact ht.continuousAt.mul
        ((Complex.continuousAt_arg hs).comp (f := fun θ => q θ ^ 2) (hq.continuousAt.pow 2))
    · exact (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun s hs => by simp [hs])
  · obtain ⟨j, hj⟩ := exists_turns (pow_ne_zero 2 (hq0 θ)) (hAq θ)
    dsimp only
    rw [turnPower, hj, show (n : ℝ) * (Complex.arg (q θ ^ 2) + 2 * π * j -
        t θ * Complex.arg (q θ ^ 2)) = (n : ℝ) * ((1 - t θ) * Complex.arg (q θ ^ 2)) +
          2 * π * ((n * j : ℤ) : ℝ) by push_cast; ring, exp_add_turns]
  · dsimp only
    rw [hper.1, hper.2.1, hper.2.2, sub_self]

variable {V : H.Surface → ℂ} {h : H.Surface → ℝ} {C : Finset H.Surface}
  {ψ : H.Surface → OpenPartialHomeomorph H.Surface ℂ} {ε₁ ε₂ : H.Surface → ℝ}
  {φ : H.Surface → ℝ} {n : H.Surface → ℤ}

/-- Near the puncture the pairing is that of the model, turned by the spin. -/
theorem exists_pairing_puncture (hV : IsAngularField H V)
    (hh : IsAdaptedHeight H V h C ψ ε₁ ε₂) :
    ∃ f, IsEndProfile H f ∧ ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ H.endChart.target ∧
      (H.endChart.symm z ∈ (vertices H \ {H.puncture})ᶜ ∧ H.endChart.symm z ∉ C ∧
        (z ≠ 0 → V (H.endChart.symm z) ≠ 0)) ∧
      gradientPairing h V (H.endChart.symm z) = rayPairing H z * spin f z := by
  obtain ⟨hsrc, hctr, -, -, -⟩ := H.endChart_spec
  obtain ⟨r, hr, f, hf, hcomp⟩ := hV.near_puncture
  set e := H.endChart
  have h0t : (0 : ℂ) ∈ e.target := hctr ▸ e.map_source hsrc
  have hs0 : e.symm 0 = H.puncture := by rw [← hctr, e.left_inv hsrc]
  have hc : Tendsto e.symm (𝓝 0) (𝓝 H.puncture) := by
    have := (e.continuousAt_symm h0t).tendsto
    rwa [hs0] at this
  have hmodel : ∀ᶠ z in 𝓝 (0 : ℂ), h (e.symm z) = endModel H.angle z := by
    filter_upwards [hc.eventually hh.near_puncture, e.open_target.eventually_mem h0t] with z hz hzt
    rw [hz, e.right_inv hzt]
  have hpC : H.puncture ∉ C := fun hC => hh.notMem _ hC (vertices_subset (Or.inr rfl))
  refine ⟨f, hf, ?_⟩
  filter_upwards [e.open_target.eventually_mem h0t,
    hc.eventually ((((finite_vertices H).subset sdiff_subset).isClosed.isOpen_compl.eventually_mem
      (fun hm : H.puncture ∈ vertices H \ {H.puncture} => hm.2 (mem_singleton _))).and
        (C.finite_toSet.isClosed.isOpen_compl.eventually_mem hpC)),
    hmodel.eventually_nhds, Metric.ball_mem_nhds (0 : ℂ) hr] with z hzt hz hev hzr
  have hcz := hcomp _ (e.map_target hzt) (by rwa [e.right_inv hzt, ← mem_ball_zero_iff])
  rw [e.right_inv hzt] at hcz
  refine ⟨hzt, ⟨hz.1, hz.2, fun hz0 hV0 => ?_⟩, ?_⟩
  · rw [component, hV0, mul_zero] at hcz
    exact mul_ne_zero (Complex.exp_ne_zero _) hz0 hcz.symm
  · rw [gradientPairing_eq (endChart_mem H) (e.map_target hzt) ((hh.smooth _).of_le (by simp)),
      e.right_inv hzt, hcz, Filter.EventuallyEq.fderiv_eq (show h ∘ e.symm =ᶠ[𝓝 z] _ from hev),
      rayPairing]
    ring

/-- **The order of the turns at the puncture.** -/
theorem hasOrder_domainTurn_puncture (hV : IsAngularField H V)
    (hh : IsAdaptedHeight H V h C ψ ε₁ ε₂) (hφc : ContinuousOn φ (vertices H)ᶜ)
    (hφ1 : ∀ p ∈ H.alphaSet ∪ H.betaSet, φ p = 1)
    (hφ0 : ∀ p ∉ H.alphaSet ∪ H.betaSet,
      gradientPairing h V p ^ 2 ∈ Complex.slitPlane ∨ ∀ᶠ y in 𝓝 p, φ y = 0)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) :
    ∃ m : ℤ, HasOrder (fun z => domainTurn H V h φ n ((chartAt ℂ H.puncture).symm z))
        (chartAt ℂ H.puncture H.puncture) m ∧
      2 * m = (∑ q : Fin (4 * k), (n (H.sectorPoint q.castSucc) + n (H.sectorPoint q.succ))) +
        2 * endSum H n := by
  classical
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  obtain ⟨f, hf, hclean⟩ := exists_pairing_puncture hV hh
  set e := H.endChart with he
  set F := domainTurn H V h φ n with hF
  set G := fun z => F (e.symm z) with hG
  have hoff : ∀ z ∈ e.target, e.symm z ∈ (vertices H \ {H.puncture})ᶜ → z ≠ 0 →
      e.symm z ∉ vertices H := fun z hz hv hz0 hm => by
    refine hv ⟨hm, fun e' => hz0 ?_⟩
    rw [← e.right_inv hz, mem_singleton_iff.1 e', hctr]
  obtain ⟨m, hm⟩ : ∃ m, HasOrder G 0 m := by
    refine exists_hasOrder ?_
    filter_upwards [nhdsWithin_le_nhds hclean, self_mem_nhdsWithin] with z hz hz0
    refine ⟨(continuousAt_domainTurn hh hV.continuous hφc hφ1 hφ0 hn
      (hoff z hz.1 hz.2.1.1 hz0) fun _ => ⟨hz.2.1.2.1, hz.2.1.2.2 hz0⟩).comp
        (e.continuousAt_symm hz.1), ?_⟩
    exact norm_ne_zero_iff.1 (by rw [hG, hF]; simp [norm_domainTurn])
  -- in the chart at the point
  set χ := chartAt ℂ H.puncture with hχ
  have hχs := mem_chart_source ℂ H.puncture
  have hev : ∀ᶠ z in 𝓝 (χ H.puncture), z ∈ χ.target ∧ χ.symm z ∈ e.source :=
    (χ.open_target.eventually_mem (χ.map_source hχs)).and
      ((χ.continuousAt_symm (χ.map_source hχs)).eventually_mem
        (e.open_source.mem_nhds (by rwa [χ.left_inv hχs])))
  obtain ⟨hfd, hf1⟩ := differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (chartAt_mem H.puncture) (endChart_mem H) hχs hsrc
  have hord : HasOrder (fun z => F (χ.symm z)) (χ H.puncture) m := by
    have hf0 : (e ∘ χ.symm) (χ H.puncture) = 0 := by
      rw [Function.comp_apply, χ.left_inv hχs, hctr]
    have h1 : HasOrder (fun z => (e ∘ χ.symm) z - 0) (χ H.puncture) 1 := by
      simp only [sub_zero]
      refine hasOrder_of_hasFDerivAt hfd.hasDerivAt.complexToReal_fderiv hf0 ?_ ?_
      · rw [HeegaardFloer.ModelDisk.clm_det_smul]
        exact mul_pos (Complex.normSq_pos.2 hf1) (by simp [ContinuousLinearMap.det])
      · filter_upwards [nhdsWithin_le_nhds hev] with z hz
        exact (e.continuousAt hz.2).comp (χ.continuousAt_symm hz.1)
    have h2 := hm.comp h1 (by
      have := hfd.continuousAt.tendsto
      rw [show (e ∘ χ.symm) (χ H.puncture) = 0 from hf0] at this
      exact this.mono_left nhdsWithin_le_nhds)
    rw [mul_one] at h2
    refine h2.congr ?_
    filter_upwards [nhdsWithin_le_nhds hev] with z hz
    simp only [hG, Function.comp_apply, e.left_inv hz.2]
  refine ⟨m, hord, ?_⟩
  -- the circles
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hclean
  have hcircle : ∀ r, 0 < r → r < ε → r < 1 →
      let z := fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      Continuous (fun θ => φ (e.symm (z θ))) ∧
      Continuous (fun θ => gradientPairing h V (e.symm (z θ))) ∧
      (∀ θ, gradientPairing h V (e.symm (z θ)) = rayPairing H (z θ) * spin f (z θ)) ∧
      (∀ θ : ℝ, (∀ q, Complex.exp ((θ : ℂ) * Complex.I) ≠
        Complex.exp ((H.angle q : ℂ) * Complex.I)) →
          e.symm (z θ) ∉ H.alphaSet ∪ H.betaSet) ∧
      Continuous (fun θ => e.symm (z θ)) := by
    intro r hr0 hrε hr1 z
    have hz0 : ∀ θ, z θ ≠ 0 := fun θ =>
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') (Complex.exp_ne_zero _)
    have hnorm : ∀ θ, ‖z θ‖ = r := fun θ => by
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg hr0.le]
    have hzd : ∀ θ, dist (z θ) 0 < ε := fun θ => by rw [dist_zero_right, hnorm]; exact hrε
    have hyc : Continuous fun θ => e.symm (z θ) :=
      e.continuousOn_symm.comp_continuous (by fun_prop) fun θ => (hball (hzd θ)).1
    refine ⟨hφc.comp_continuous hyc fun θ =>
      hoff _ (hball (hzd θ)).1 (hball (hzd θ)).2.1.1 (hz0 θ),
      (hh.continuous_gradientPairing hV.continuous).comp hyc, fun θ => (hball (hzd θ)).2.2,
      fun θ hθ hK => ?_, hyc⟩
    obtain ⟨q, hq⟩ :=
      (symm_mem_curves_iff H (mem_ball_zero_iff.2 ((hnorm θ).trans_lt hr1)) (hz0 θ)).1 hK
    rw [hnorm] at hq
    exact hθ q (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') hq)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ε ∧ r < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε),
      nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with r h1 h2 h3 using ⟨h1, h2, h3⟩
  rcases Nat.eq_zero_or_pos (4 * k) with hk | hk
  · -- no ends
    have : IsEmpty (Fin (4 * k)) := by rw [hk]; infer_instance
    have hm0 : m = ∑ j ∈ Finset.range 1, (0 : ℤ) := by
      refine eq_sum_of_arcs hm (θ := fun j : ℕ => (j : ℝ) * (2 * π))
        (fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast j.le_succ) (by positivity))
        (by norm_num) ?_
      filter_upwards [hsmall] with r ⟨hr0, hrε, hr1⟩ j hj
      obtain rfl : j = 0 := by omega
      obtain ⟨htc, hqc, hq, hnot, hyc⟩ := hcircle r hr0 hrε hr1
      set z := fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hz
      have hK : ∀ θ, e.symm (z θ) ∉ H.alphaSet ∪ H.betaSet := fun θ => hnot θ isEmptyElim
      have hre : ∀ θ, 0 < (rayPairing H (z θ)).re := fun θ => re_rayPairing_pos hr0 isEmptyElim
      have hw0 : ∀ θ, rayPairing H (z θ) ≠ 0 := fun θ h0 => by
        have := hre θ
        simp [h0] at this
      have hzc : Continuous z := by fun_prop
      have hA : Continuous fun θ => π * f (z θ) + 2 * Complex.arg (rayPairing H (z θ)) :=
        (continuous_const.mul (hf.continuousOn.comp_continuous hzc fun θ =>
          mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') (Complex.exp_ne_zero _))).add
          (continuous_const.mul (continuous_iff_continuousAt.2 fun θ =>
            (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hre θ)))).comp
              (f := fun θ => rayPairing H (z θ))
              ((continuous_rayPairing H).comp hzc).continuousAt))
      have hzper : z (((1 : ℕ) : ℝ) * (2 * π)) = z (((0 : ℕ) : ℝ) * (2 * π)) := by
        simp [hz, Complex.exp_two_pi_mul_I]
      have hconst : ∀ θ, n (e.symm (z θ)) = n (e.symm (z 0)) := fun θ =>
        hn _ (hK 0) _ (((isPreconnected_range hyc)).subset_connectedComponentIn
          (mem_range_self (0 : ℝ)) (by rintro _ ⟨θ, rfl⟩; exact hK θ) (mem_range_self θ))
      obtain ⟨L, hLc, hLe, hLd⟩ := exists_closed_lift (n (e.symm (z 0))) hqc
        (fun θ => by rw [hq]; exact mul_ne_zero (hw0 θ) (Complex.exp_ne_zero _)) htc hA
        (fun θ => (hφ0 _ (hK θ)).imp_right fun h0 => hyc.continuousAt.eventually h0)
        (fun θ => by rw [hq]; exact exp_angle_sum _ _ (hw0 θ))
        (a := ((0 : ℕ) : ℝ) * (2 * π)) (b := ((1 : ℕ) : ℝ) * (2 * π))
        (by simp only [hzper, and_self])
      refine ⟨L, hLc.continuousOn, fun θ _ => ?_, by rw [hLd]; simp⟩
      rw [hLe θ, zero_add, hG, hF]
      change _ = domainTurn H V h φ n (e.symm (z θ)) / ‖domainTurn H V h φ n (e.symm (z θ))‖
      rw [norm_domainTurn, Complex.ofReal_one, div_one, domainTurn, if_neg (hK θ), hconst θ]
    rw [hm0, endSum]
    simp [Finset.univ_eq_empty]
  · -- the sectors
    rw [← two_mul_sum_sectors hn hk]
    set ks : ℕ → ℤ := fun j => if h : j < 4 * k then
      n (H.sectorPoint ⟨4 * k - 1 - j, by omega⟩) *
        ((if endSign Z (ccwEnd hk (j + 1)) = 1 then 1 else 0) -
          (if endSign Z (ccwEnd hk j) = 1 then 0 else -1)) else 0
    have hsum : m = ∑ j ∈ Finset.range (4 * k), ks j := by
      refine eq_sum_of_arcs hm (θ := ccwAngle H hk) (fun j hj => (ccwAngle_lt H hk hj).le)
        (ccwAngle_round H hk) ?_
      filter_upwards [hsmall] with r ⟨hr0, hrε, hr1⟩ j hj
      obtain ⟨htc, hqc, hq, hnot, hyc⟩ := hcircle r hr0 hrε hr1
      set z := fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      obtain ⟨hq0, A, ja, jb, hAc, hAq, hja, hjb, hjj⟩ := exists_sector_angle hf hr0
        (ccwAngle_lt H hk hj) (exp_ccwAngle H hk j) (exp_ccwAngle H hk (j + 1))
        fun θ hθ => exp_ne_exp_angle H hk hj hθ
      have hend : ∀ i, e.symm (z (ccwAngle H hk i)) ∈ H.alphaSet ∪ H.betaSet := fun i => by
        have hn' : ‖z (ccwAngle H hk i)‖ = r := by
          rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
            Real.norm_of_nonneg hr0.le]
        refine (symm_mem_curves_iff H (mem_ball_zero_iff.2 (hn'.trans_lt hr1))
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') (Complex.exp_ne_zero _))).2
            ⟨ccwEnd hk i, ?_⟩
        rw [hn', ← exp_ccwAngle H hk i]
      obtain ⟨L, hLc, hLe, hLd⟩ := exists_arc_lift
        (q := fun θ => gradientPairing h V (e.symm (z θ))) (t := fun θ => φ (e.symm (z θ)))
        (A := A) (ccwAngle_lt H hk hj) (n (H.sectorPoint ⟨4 * k - 1 - j, by omega⟩))
        hqc.continuousOn (fun θ hθ => by rw [hq]; exact hq0 θ hθ) htc.continuousOn
        (hφ1 _ (hend j)) (hφ1 _ (hend (j + 1)))
        (fun θ hθ => (hφ0 _ (hnot θ (exp_ne_exp_angle H hk hj hθ))).imp_right fun h0 =>
          hyc.continuousAt.eventually h0)
        hAc (fun θ hθ => by rw [hq]; exact hAq θ hθ) hja hjb
      refine ⟨L, hLc, fun θ hθ => ?_, ?_⟩
      · rw [hLe θ hθ, zero_add, hG, hF]
        change _ = domainTurn H V h φ n (e.symm (z θ)) /
          ‖domainTurn H V h φ n (e.symm (z θ))‖
        rw [norm_domainTurn, Complex.ofReal_one, div_one, domainTurn]
        split_ifs with hK
        · rw [hφ1 _ hK, turnPower_one]
        · have hθ' : θ ∈ Ioo (ccwAngle H hk j) (ccwAngle H hk (j + 1)) :=
            ⟨hθ.1.lt_of_ne fun e' => hK (e' ▸ hend j),
              hθ.2.lt_of_ne fun e' => hK (e' ▸ hend (j + 1))⟩
          rw [apply_ccwArc hn hk hj ⟨hr0, hr1⟩ hθ']
      · rw [hLd]
        simp only [ks, dif_pos hj]
        congr 3
        rcases endSign_eq (Z := Z) (ccwEnd hk (j + 1)) with h1 | h1 <;>
          rcases endSign_eq (Z := Z) (ccwEnd hk j) with h2 | h2 <;>
            simp only [h1, h2] at hjj ⊢ <;> norm_num <;> omega
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [ks, dif_pos (Finset.mem_range.1 hj)]
    rcases endSign_eq (Z := Z) (ccwEnd hk (j + 1)) with h1 | h1 <;>
      rcases endSign_eq (Z := Z) (ccwEnd hk j) with h2 | h2 <;>
        simp only [h1, h2] <;> norm_num <;> ring

end BorderedFloer.Strips.Adjunction

end
