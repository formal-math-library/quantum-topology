import Canon.Knot.DiscStringLink.Markov
import Canon.Lemmas.Knot.DiscStringLink.LinkHomotopy
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The closure of a string link is that of the figure

In the figure of Kotorii and Mizusawa the strings are closed by parallel arcs beside the cylinder.
The library closes a string link in the unit sphere of `ℂ²`, where the two faces of the cylinder are
glued.  Seen in space from the point `(i, 0)` of the sphere, this is the same link.

* `Checks.StringLinkClosure.exists_homeomorph`: the stereographic projection to space.
* `Checks.StringLinkClosure.project_toSphere`, `bijOn_bend`: it takes the solid torus to the
  cylinder bent round an axis until its faces meet.
* `Checks.StringLinkClosure.exists_isotopic_project_closure`: up to isotopy the string link lies in
  one half of this ring and its strings are closed by arcs of parallel circles in the other half.
* `Checks.StringLinkClosure.exists_disjoint_discs`: the trivial string link closes to a trivial
  link.

That every link is a closure, up to link homotopy, is `LinkHomotopy.exists_closure_linkHomotopic`.
-/

noncomputable section

open Set Real DiscStringLink

namespace Checks.StringLinkClosure

/-- The 3-sphere, as the unit sphere of `ℂ²`. -/
abbrev ThreeSphere : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- The stereographic projection of the 3-sphere from the point `(i, 0)` to the space `ℂ × ℝ`. -/
def project (x : ThreeSphere) : ℂ × ℝ :=
  ((1 - (x.1 0).im)⁻¹ • x.1 1, (1 - (x.1 0).im)⁻¹ * (x.1 0).re)

/-- The squares of the coordinates of a point of the 3-sphere add up to one. -/
theorem sq_add_sq_add_sq (x : ThreeSphere) :
    (x.1 0).re ^ 2 + (x.1 0).im ^ 2 + ‖x.1 1‖ ^ 2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  linarith

/-- Apart from the point `(i, 0)`, the imaginary part of the first coordinate is less than one. -/
theorem im_lt_one {x : ThreeSphere} (hx : x.1 ≠ !₂[Complex.I, 0]) : (x.1 0).im < 1 := by
  have h := sq_add_sq_add_sq x
  refine lt_of_le_of_ne (by nlinarith [sq_nonneg (x.1 0).re, sq_nonneg ‖x.1 1‖]) fun h1 => hx ?_
  rw [h1] at h
  have h0 : (x.1 0).re = 0 := by nlinarith [sq_nonneg (x.1 0).re, sq_nonneg ‖x.1 1‖]
  have h2 : x.1 1 = 0 := norm_eq_zero.1 (by nlinarith [sq_nonneg (x.1 0).re, sq_nonneg ‖x.1 1‖])
  ext j
  fin_cases j
  · exact Complex.ext (by simpa using h0) (by simpa using h1)
  · exact h2

/-- The scale at the point of the sphere over a point of space. -/
def scale (q : ℂ × ℝ) : ℝ := 2 / (‖q.1‖ ^ 2 + q.2 ^ 2 + 1)

/-- **The stereographic projection is a homeomorphism** from the 3-sphere without the point `(i, 0)`
onto space. -/
theorem exists_homeomorph :
    ∃ e : {x : ThreeSphere // x.1 ≠ !₂[Complex.I, 0]} ≃ₜ ℂ × ℝ, ∀ x, e x = project x := by
  have hpos : ∀ q : ℂ × ℝ, 0 < ‖q.1‖ ^ 2 + q.2 ^ 2 + 1 := fun q => by positivity
  have hs : ∀ q, scale q * (‖q.1‖ ^ 2 + q.2 ^ 2 + 1) = 2 := fun q => div_mul_cancel₀ _ (hpos q).ne'
  have hs0 : ∀ q, scale q ≠ 0 := fun q h => two_ne_zero ((hs q).symm.trans (by rw [h, zero_mul]))
  let f : ℂ × ℝ → EuclideanSpace ℂ (Fin 2) := fun q =>
    !₂[(⟨scale q * q.2, 1 - scale q⟩ : ℂ), scale q • q.1]
  have hf : ∀ q, f q ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := fun q => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    linear_combination scale q * hs q
  have hf0 : ∀ q, f q ≠ !₂[Complex.I, 0] := fun q h => hs0 q (by
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => (x 0).im) h
    simpa [f] using this)
  have hsc : Continuous scale := continuous_const.div (by fun_prop) fun q => (hpos q).ne'
  have hfc : Continuous f := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℂ).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((hsc.mul continuous_snd).prodMk (continuous_const.sub hsc))
    · exact hsc.smul continuous_fst
  have hv : ∀ x : {x : ThreeSphere // x.1 ≠ !₂[Complex.I, 0]},
      scale (project x) = 1 - (x.1.1 0).im := fun x => by
    have h0 : 0 < 1 - (x.1.1 0).im := sub_pos.2 (im_lt_one x.2)
    have h1 := sq_add_sq_add_sq x.1
    rw [scale, div_eq_iff (hpos _).ne', project, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos h0]
    field_simp
    linear_combination -h1
  refine ⟨⟨⟨fun x => project x, fun q => ⟨⟨f q, hf q⟩, hf0 q⟩, fun x => ?_, fun q => ?_⟩, ?_,
    ?_⟩, fun _ => rfl⟩
  · have h0 : 1 - (x.1.1 0).im ≠ 0 := (sub_pos.2 (im_lt_one x.2)).ne'
    refine Subtype.ext (Subtype.ext ?_)
    change f (project x) = x.1.1
    ext j
    fin_cases j
    · refine Complex.ext ?_ ?_
      · exact (congrArg (· * _) (hv x)).trans (mul_inv_cancel_left₀ h0 _)
      · exact (congrArg (1 - ·) (hv x)).trans (sub_sub_cancel _ _)
    · exact (congrArg (· • _) (hv x)).trans (smul_inv_smul₀ h0 _)
  · change project ⟨f q, hf q⟩ = q
    have h1 : 1 - (1 - scale q) = scale q := sub_sub_cancel _ _
    exact Prod.ext
      ((congrArg (fun r : ℝ => r⁻¹ • scale q • q.1) h1).trans (inv_smul_smul₀ (hs0 q) _))
      ((congrArg (fun r : ℝ => r⁻¹ * (scale q * q.2)) h1).trans (inv_mul_cancel_left₀ (hs0 q) _))
  · have hc : ∀ j : Fin 2, Continuous fun x : {x : ThreeSphere // x.1 ≠ !₂[Complex.I, 0]} =>
        x.1.1 j := fun j => by fun_prop
    have hi : Continuous fun x : {x : ThreeSphere // x.1 ≠ !₂[Complex.I, 0]} =>
        (1 - (x.1.1 0).im)⁻¹ := (continuous_const.sub (Complex.continuous_im.comp (hc 0))).inv₀
      fun x => (sub_pos.2 (im_lt_one x.2)).ne'
    exact (hi.smul (hc 1)).prodMk (hi.mul (Complex.continuous_re.comp (hc 0)))
  · exact (hfc.subtype_mk _).subtype_mk _

/-- The distance from the axis of the place of `z` in the half-plane that is turned to the ring. -/
def radius (z : ℂ) : ℝ := (√(‖z‖ ^ 2 + 1) - z.im)⁻¹

/-- The cylinder `ℂ × ℝ` bent round the axis `{0} × ℝ` to a ring: each level is a half-plane bounded
by the axis, and the height `h` is the part of a full turn by which it is turned. -/
def bend (q : ℂ × ℝ) : ℂ × ℝ :=
  (radius q.1 • (Circle.exp (2 * π * q.2) : ℂ), radius q.1 * q.1.re)

/-- The places in the half-plane are at positive distance from the axis. -/
theorem inv_radius_pos (z : ℂ) : 0 < √(‖z‖ ^ 2 + 1) - z.im :=
  sub_pos.2 ((Complex.im_le_norm z).trans_lt (Real.lt_sqrt_of_sq_lt (by linarith)))

/-- The levels are half-planes: `z` has the real part `t / r` and this imaginary part when its place
in the half-plane is at the distance `r` from the axis and at the height `t`. -/
theorem radius_eq_iff {z : ℂ} {r : ℝ} (hr : 0 < r) :
    radius z = r ↔ z.im = ((z.re ^ 2 + 1) * r - r⁻¹) / 2 := by
  have h : √(‖z‖ ^ 2 + 1) ^ 2 = z.re ^ 2 + z.im ^ 2 + 1 := by
    rw [Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hs : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hs0 : 0 < r⁻¹ := inv_pos.2 hr
  rw [radius, inv_eq_iff_eq_inv]
  constructor
  · intro e
    rw [sub_eq_iff_eq_add.1 e] at h
    linear_combination (r / 2) * h - (z.im + r⁻¹ / 2) * hs
  · intro e
    rw [sub_eq_iff_eq_add]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) ?_).1 ?_
    · rw [e]
      nlinarith [mul_pos (by positivity : 0 < z.re ^ 2 + 1) hr]
    · rw [h]
      linear_combination -(2 * r⁻¹) * e - (z.re ^ 2 + 1) * hs

/-- An angle is a part of a full turn, up to full turns. -/
theorem exp_fract (θ : ℝ) : Circle.exp (2 * π * Int.fract (θ / (2 * π))) = Circle.exp θ := by
  have h : 2 * π * Int.fract (θ / (2 * π)) = θ - ⌊θ / (2 * π)⌋ * (2 * π) := by
    rw [Int.fract, mul_sub, mul_div_cancel₀ θ (by positivity), mul_comm (2 * π)]
  rw [h, Circle.periodic_exp.sub_int_mul_eq]

/-- **The ring is the space without the axis**, covered once by the cylinder of height one. -/
theorem bijOn_bend : BijOn bend (univ ×ˢ Ico 0 1) {q | q.1 ≠ 0} := by
  have hr : ∀ z, 0 < radius z := fun z => inv_pos.2 (inv_radius_pos z)
  refine ⟨fun q _ => smul_ne_zero (hr q.1).ne' (Circle.coe_ne_zero _), ?_, ?_⟩
  · rintro ⟨z, h⟩ hh ⟨z', h'⟩ hh' e
    have e₀ : radius z • (Circle.exp (2 * π * h) : ℂ) = radius z' • (Circle.exp (2 * π * h') : ℂ) :=
      congrArg Prod.fst e
    have er : radius z = radius z' := by
      simpa only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (hr _)]
        using congrArg norm e₀
    have hre : z.re = z'.re := mul_left_cancel₀ (hr z).ne' ((congrArg Prod.snd e).trans
      (congrArg (· * _) er.symm))
    rw [er] at e₀
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext (smul_right_injective ℂ (hr z').ne' e₀))
    have hm' : h = h' + m :=
      mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) (by rw [hm]; ring)
    obtain rfl : m = 0 := by
      have h₁ : (m : ℝ) < 1 := by linarith [hh.2.2, hh'.2.1]
      have h₂ : (-1 : ℝ) < m := by linarith [hh.2.1, hh'.2.2]
      have h₁' : m < 1 := by exact_mod_cast h₁
      have h₂' : -1 < m := by exact_mod_cast h₂
      omega
    have him := (radius_eq_iff (hr z)).1 rfl
    rw [er, hre, ← (radius_eq_iff (hr z')).1 rfl] at him
    exact Prod.ext (Complex.ext hre him) (by simpa using hm')
  · rintro ⟨w, t⟩ hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    refine ⟨(⟨t / ‖w‖, (((t / ‖w‖) ^ 2 + 1) * ‖w‖ - ‖w‖⁻¹) / 2⟩, Int.fract (w.arg / (2 * π))),
      ⟨mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    have h := (radius_eq_iff (z := ⟨t / ‖w‖, (((t / ‖w‖) ^ 2 + 1) * ‖w‖ - ‖w‖⁻¹) / 2⟩) hw0).2 rfl
    rw [bend, h, exp_fract, Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    exact Prod.ext rfl (mul_div_cancel₀ t hw0.ne')

/-- The stereographic projection takes the solid torus of the closure to the ring. -/
theorem project_toSphere (z : ℂ) (h : ℝ) : project (toSphere z h) = bend (z, h) := by
  have h0 : 0 < √(‖z‖ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have h1 := inv_radius_pos z
  have h2 : 1 - (√(‖z‖ ^ 2 + 1))⁻¹ * z.im = (√(‖z‖ ^ 2 + 1))⁻¹ * (√(‖z‖ ^ 2 + 1) - z.im) := by
    rw [mul_sub, inv_mul_cancel₀ h0.ne']
  have e0 : (toSphere z h).1 0 = (√(‖z‖ ^ 2 + 1))⁻¹ • z := by simp [toSphere]
  have e1 : (toSphere z h).1 1 = (√(‖z‖ ^ 2 + 1))⁻¹ • (Circle.exp (2 * π * h) : ℂ) := by
    simp [toSphere]
  rw [project, e0, e1, Complex.smul_im, Complex.smul_re, smul_eq_mul, smul_eq_mul, h2, mul_inv,
    inv_inv, smul_smul, mul_right_comm, mul_inv_cancel₀ h0.ne', one_mul]
  refine Prod.ext rfl ?_
  change _ = (√(‖z‖ ^ 2 + 1) - z.im)⁻¹ * z.re
  field_simp

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- The closure of a string link, seen in space, at the angle `2 π s` with `0 ≤ s < 1`. -/
theorem project_closure (γ : DiscStringLink p) (i : Fin n) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    project (γ.closure i (2 * π * s)) = bend (γ.curve i s) := by
  have h : 2 * π * s / (2 * π) = s := mul_div_cancel_left₀ s (by positivity)
  rw [DiscStringLink.closure, h, Int.fract_eq_self.2 hs, project_toSphere]

/-- **The closure is that of the figure.**  Every string link `γ` is isotopic to one whose closure,
seen in space, consists of `γ` in one half of a ring and of arcs of parallel circles about the axis
of the ring, which lead from the end of each string back to its beginning, in the other half. -/
theorem exists_isotopic_project_closure (γ : DiscStringLink p) :
    ∃ γ' : DiscStringLink p, Clasper.VerticalStringLink.Isotopic γ γ' ∧ ∀ i,
      (∀ s ∈ Icc (0 : ℝ) (1 / 2), project (γ'.closure i (2 * π * s)) =
        bend ((γ.curve i (2 * s)).1, (γ.curve i (2 * s)).2 / 2)) ∧
      ∀ s ∈ Ico (1 / 2 : ℝ) 1, project (γ'.closure i (2 * π * s)) = bend (p i, s) := by
  refine ⟨γ.stack (trivial p), Clasper.StringLinkClass.mk_eq_mk_iff.1
    (mul_one (Clasper.StringLinkClass.mk γ)).symm, fun i => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · rw [project_closure _ _ ⟨hs.1, by linarith [hs.2]⟩, curve_stack, if_pos hs.2]
  · rw [project_closure _ _ ⟨by linarith [hs.1], hs.2⟩, curve_stack]
    refine congrArg bend ?_
    split_ifs with h
    · obtain rfl : s = 1 / 2 := le_antisymm h hs.1
      rw [mul_one_div_cancel two_ne_zero, curve_one]
    · exact Prod.ext rfl (show 1 / 2 + (2 * s - 1) / 2 = s by ring)

/-- **The closure of the trivial string link is a trivial link**: its components bound disjoint
discs. -/
theorem exists_disjoint_discs (p : Fin n ↪ openDisc) :
    ∃ Δ : Fin n → C(Metric.closedBall (0 : ℂ) 1, ThreeSphere),
      Function.Injective (fun w : Fin n × Metric.closedBall (0 : ℂ) 1 => Δ w.1 w.2) ∧
      ∀ i θ, Δ i ⟨Circle.exp θ, by simp⟩ = (trivial p).closure i θ := by
  -- in coordinates the `i`-th component is `(q i, c i * exp (θ * I))`
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, ∀ i, c i = (√(‖(p i : ℂ)‖ ^ 2 + 1))⁻¹ := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin n → ℂ, ∀ i, q i = c i • (p i : ℂ) := ⟨_, fun _ => rfl⟩
  have hcp : ∀ i, 0 < c i := fun i => hc i ▸ by positivity
  have hcq : ∀ i, ‖q i‖ ^ 2 + c i ^ 2 = 1 := fun i => by
    have h : 0 ≤ ‖(p i : ℂ)‖ ^ 2 + 1 := by positivity
    rw [hq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc, inv_pow, Real.sq_sqrt h]
    field_simp
  have hqi : Function.Injective q := fun i j h => by
    have hcc : c i = c j := (sq_eq_sq₀ (hcp i).le (hcp j).le).1 (by
      have h₁ := hcq i
      have h₂ := hcq j
      rw [h] at h₁
      linarith)
    rw [hq, hq, hcc] at h
    exact p.injective (Subtype.ext (smul_right_injective ℂ (hcp j).ne' h))
  -- spirals of a general slope do not meet
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ i j, i ≠ j → ∀ m : ℤ,
      (q i).arg - K * ‖q i‖ ≠ (q j).arg - K * ‖q j‖ + m * (2 * π) := by
    have hcount := countable_range fun w : Fin n × Fin n × ℤ =>
      ((q w.1).arg - (q w.2.1).arg - w.2.2 * (2 * π)) / (‖q w.1‖ - ‖q w.2.1‖)
    obtain ⟨K, hK⟩ := (hcount.dense_compl ℝ).nonempty
    refine ⟨K, fun i j hij m h => ?_⟩
    by_cases hn : ‖q i‖ = ‖q j‖
    · refine hij (hqi ?_)
      rw [← Complex.norm_mul_exp_arg_mul_I (q i), ← Complex.norm_mul_exp_arg_mul_I (q j), hn]
      refine congrArg _ (Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩)
      have h' : (q i).arg = (q j).arg + m * (2 * π) := by rw [hn] at h; linarith
      rw [h']
      push_cast
      ring
    · exact hK ⟨(i, j, m), (div_eq_iff (sub_ne_zero.2 hn)).2 (by linarith)⟩
  have hle : ∀ i (u : Metric.closedBall (0 : ℂ) 1), (c i * ‖(u : ℂ)‖) ^ 2 ≤ 1 := fun i u => by
    have h₁ : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
    have h₂ : ‖(u : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h₁
    rw [mul_pow]
    nlinarith [hcq i, sq_nonneg ‖q i‖, sq_nonneg (c i)]
  let R : Fin n → ℂ → ℝ := fun i u => √(1 - (c i * ‖u‖) ^ 2)
  let f : Fin n → ℂ → EuclideanSpace ℂ (Fin 2) := fun i u =>
    !₂[R i u * Complex.exp (((q i).arg + K * (R i u - ‖q i‖) : ℝ) * Complex.I), c i • u]
  have hf : ∀ i (u : Metric.closedBall (0 : ℂ) 1),
      f i u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := fun i u => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_smul, Real.norm_eq_abs, sq_abs,
      abs_of_pos (hcp i)]
    rw [Real.sq_sqrt (sub_nonneg.2 (hle i u)), sub_add_cancel]
  have hz : ∀ i (u : Metric.closedBall (0 : ℂ) 1), R i u = 0 → q i = 0 := fun i u h => by
    have h₁ : ‖(u : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 u.2)
    have h₂ := Real.sqrt_eq_zero'.1 h
    rw [mul_pow] at h₂
    exact norm_eq_zero.1 (by nlinarith [hcq i, sq_nonneg ‖q i‖, sq_nonneg (c i)])
  have hRc : ∀ i, Continuous (R i) := fun i => by fun_prop
  have hfc : ∀ i, Continuous (f i) := fun i => by
    refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℂ).comp (continuous_pi fun j => ?_)
    have := hRc i
    fin_cases j
    · exact (Complex.continuous_ofReal.comp this).mul (by fun_prop)
    · exact continuous_id.const_smul (c i)
  refine ⟨fun i => ⟨fun u => ⟨f i u, hf i u⟩,
    ((hfc i).comp continuous_subtype_val).subtype_mk _⟩, ?_, fun i θ => Subtype.ext ?_⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    have h₀ : R i u * Complex.exp (((q i).arg + K * (R i u - ‖q i‖) : ℝ) * Complex.I) =
        R j v * Complex.exp (((q j).arg + K * (R j v - ‖q j‖) : ℝ) * Complex.I) :=
      congrArg (fun x : ThreeSphere => x.1 0) h
    have h₁ : c i • (u : ℂ) = c j • (v : ℂ) := congrArg (fun x : ThreeSphere => x.1 1) h
    have hcu : c i * ‖(u : ℂ)‖ = c j * ‖(v : ℂ)‖ := by
      simpa [norm_smul, abs_of_pos (hcp _)] using congrArg norm h₁
    have hR : R i u = R j v := congrArg (fun t : ℝ => √(1 - t ^ 2)) hcu
    obtain rfl : i = j := by
      by_contra hij
      by_cases h0 : R j v = 0
      · exact hij (hqi ((hz i u (hR.trans h0)).trans (hz j v h0).symm))
      · rw [hR] at h₀
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
          (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) h₀)
        refine hK i j hij m ?_
        have := congrArg Complex.im hm
        simp at this
        linarith
    exact Prod.ext rfl (Subtype.ext (smul_right_injective ℂ (hcp i).ne' h₁))
  · have hRi : R i (Circle.exp θ) = ‖q i‖ := by
      have h : 1 - (c i * ‖(Circle.exp θ : ℂ)‖) ^ 2 = ‖q i‖ ^ 2 := by
        rw [Circle.norm_coe, mul_one]
        linarith [hcq i]
      exact (congrArg Real.sqrt h).trans (Real.sqrt_sq (norm_nonneg _))
    change f i (Circle.exp θ) = (toSphere (p i) (Int.fract (θ / (2 * π)))).1
    ext j
    fin_cases j
    · change (R i (Circle.exp θ) : ℂ) * Complex.exp
        (((q i).arg + K * (R i (Circle.exp θ) - ‖q i‖) : ℝ) * Complex.I) = _
      rw [hRi, sub_self, mul_zero, add_zero, Complex.norm_mul_exp_arg_mul_I, hq, hc]
      simp [toSphere]
    · change c i • (Circle.exp θ : ℂ) = _
      rw [← exp_fract θ, hc]
      simp [toSphere]

end Checks.StringLinkClosure
