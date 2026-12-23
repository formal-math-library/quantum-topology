/-
The boundary surface of the tunnel model and the discs in it bounded by its circles.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FloerAnalysis.SURG.ExpArg
import Canon.Lemmas.Manifold3.TunnelFilling.Basic
import Canon.Lemmas.Manifold3.TunnelFilling.Squeeze
import Canon.Manifold3.TunnelNumber

/-!
# The surface of a tunnel

The tunnel model is bounded by the planes `|z| = 1` outside the unit cylinder and by a surface of
revolution, the side of the tunnel, over the segment `|z| < 1`. A circle on the side which is the
graph of a function of the angle bounds a disc of the model.

## Main definitions and results

* `FloerAnalysis.Surgery.tunnelSide`, `FloerAnalysis.Surgery.sidePoint`: the side and its
  coordinates.
* `FloerAnalysis.Surgery.frontier_tunnelModel`: the boundary of the model.
* `FloerAnalysis.Surgery.exists_tunnelDisc`: the discs.
-/

open scoped Topology
open Set Filter Metric Real Manifold3 Manifold3.TunnelFilling

noncomputable section

namespace FloerAnalysis.Surgery

/-- The function whose sublevel set at zero is the tunnel model. -/
def modelDefect (q : E3) : ℝ :=
  1 - q 2 ^ 2 - 2 * (1 - smoothTransition (q 0 ^ 2 + q 1 ^ 2))

/-- The tunnel model is where this function is not positive. -/
theorem mem_tunnelModel_iff {q : E3} : q ∈ tunnelModel ↔ modelDefect q ≤ 0 := by
  rw [tunnelModel, mem_ofPred_eq, modelDefect]
  constructor <;> intro h <;> linarith

/-- The defining function is continuous. -/
theorem continuous_modelDefect : Continuous modelDefect := by
  unfold modelDefect
  exact (continuous_const.sub (by fun_prop)).sub (continuous_const.mul (continuous_const.sub
    (smoothTransition.continuous.comp (by fun_prop))))

/-- The tunnel model is closed. -/
theorem isClosed_tunnelModel : IsClosed tunnelModel := by
  simp only [Set.ext fun q => mem_tunnelModel_iff (q := q)]
  exact isClosed_le continuous_modelDefect continuous_const

/-- A point of the zero set is a limit of points where the function is positive. -/
theorem mem_closure_pos_of_eq_zero {q : E3} (hq : modelDefect q = 0) :
    q ∈ closure {x | 0 < modelDefect x} := by
  by_cases hz : q 2 = 0
  · have hhalf : smoothTransition (q 0 ^ 2 + q 1 ^ 2) = 1 / 2 := by
      rw [modelDefect, hz] at hq
      linarith
    rw [Real.smoothTransition_eq_half_iff] at hhalf
    set c : ℝ → E3 := fun l => WithLp.toLp 2 ![l * q 0, l * q 1, q 2] with hc
    have hcc : Continuous c := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    have h1 : c 1 = q := by ext i; fin_cases i <;> simp [hc]
    refine mem_closure_of_tendsto ((hcc.tendsto' 1 q h1).mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
      ?_
    filter_upwards [self_mem_nhdsWithin] with l (hl : 1 < l)
    show 0 < modelDefect (c l)
    have h2 : c l 0 ^ 2 + c l 1 ^ 2 = l ^ 2 * (1 / 2) := by
      rw [← hhalf]; simp [hc]; ring
    have h3 : (1 / 2 : ℝ) < smoothTransition (l ^ 2 * (1 / 2)) :=
      Real.half_lt_smoothTransition (by nlinarith)
    rw [modelDefect, h2, show c l 2 = 0 by simp [hc, hz]]
    linarith
  · set c : ℝ → E3 := fun l => WithLp.toLp 2 ![q 0, q 1, l * q 2] with hc
    have hcc : Continuous c := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    have h1 : c 1 = q := by ext i; fin_cases i <;> simp [hc]
    refine mem_closure_of_tendsto ((hcc.tendsto' 1 q h1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))
      ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with l (hl : l < 1)
      (hl0 : 0 < l)
    show 0 < modelDefect (c l)
    have hpos : 0 < (1 - l ^ 2) * q 2 ^ 2 :=
      mul_pos (by nlinarith) (pow_two_pos_of_ne_zero hz)
    simp only [modelDefect] at hq ⊢
    simp only [hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith

/-- A point of the zero set is a limit of points where the function is negative. -/
theorem mem_closure_neg_of_eq_zero {q : E3} (hq : modelDefect q = 0) :
    q ∈ closure {x | modelDefect x < 0} := by
  obtain ⟨σ, hσ, hσq⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 ≤ σ * q 2 := by
    rcases le_total 0 (q 2) with h | h
    · exact ⟨1, by simp, by simpa⟩
    · exact ⟨-1, by simp, by linarith⟩
  set c : ℝ → E3 := fun l => WithLp.toLp 2 ![q 0, q 1, q 2 + σ * l] with hc
  have hcc : Continuous c := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have h0 : c 0 = q := by ext i; fin_cases i <;> simp [hc]
  refine mem_closure_of_tendsto ((hcc.tendsto' 0 q h0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    ?_
  filter_upwards [self_mem_nhdsWithin] with l (hl : 0 < l)
  show modelDefect (c l) < 0
  have h2 : q 2 ^ 2 < c l 2 ^ 2 := by
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    simp only [hc, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h3 : (σ * l) ^ 2 = l ^ 2 := by rw [mul_pow, hσ2, one_mul]
    nlinarith [mul_nonneg hσq hl.le, mul_pos hl hl]
  simp only [modelDefect] at hq ⊢
  simp only [hc, Matrix.cons_val_zero, Matrix.cons_val_one] at h2 ⊢
  linarith

/-- The interior of the tunnel model is where the function is negative. -/
theorem interior_tunnelModel : interior tunnelModel = {q | modelDefect q < 0} := by
  refine subset_antisymm (fun q hq => ?_) (interior_maximal (fun q (hq : modelDefect q < 0) =>
    mem_tunnelModel_iff.2 hq.le) (isOpen_lt continuous_modelDefect continuous_const))
  refine lt_of_le_of_ne (mem_tunnelModel_iff.1 (interior_subset hq)) fun h => ?_
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 (mem_closure_pos_of_eq_zero h) _ isOpen_interior hq
  exact (not_le.2 hx') (mem_tunnelModel_iff.1 (interior_subset hx))

/-- The tunnel model is the closure of its interior. -/
theorem closure_interior_tunnelModel : closure (interior tunnelModel) = tunnelModel := by
  refine ((closure_mono interior_subset).trans isClosed_tunnelModel.closure_eq.le).antisymm
    fun q hq => ?_
  rw [interior_tunnelModel]
  rcases (mem_tunnelModel_iff.1 hq).lt_or_eq with h | h
  exacts [subset_closure h, mem_closure_neg_of_eq_zero h]

/-- The side of a tunnel: the boundary of the model over the open segment `|z| < 1`. -/
def tunnelSide : Set E3 :=
  {q | |q 2| < 1 ∧ modelDefect q = 0}

/-- A foot of a tunnel: the discs of the planes `|z| = 1` inside the model. -/
def tunnelFeet : Set E3 :=
  {q | |q 2| = 1 ∧ q 0 ^ 2 + q 1 ^ 2 < 1}

/-- **The boundary of the tunnel model**: its side, and the planes outside the feet. -/
theorem frontier_tunnelModel :
    frontier tunnelModel = tunnelSide ∪ ({q | |q 2| = 1} \ tunnelFeet) := by
  rw [frontier, isClosed_tunnelModel.closure_eq, interior_tunnelModel]
  ext q
  simp only [Set.mem_sdiff, mem_tunnelModel_iff, mem_ofPred_eq, not_lt, ← le_antisymm_iff, mem_union,
    tunnelSide, tunnelFeet]
  constructor
  · intro h
    have hle : q 2 ^ 2 ≤ 1 := by
      rw [modelDefect] at h
      linarith [smoothTransition.le_one (q 0 ^ 2 + q 1 ^ 2)]
    rcases (sq_le_one_iff_abs_le_one _).1 hle |>.lt_or_eq with hz | hz
    · exact Or.inl ⟨hz, h⟩
    · refine Or.inr ⟨hz, fun hr => ?_⟩
      have h2 : q 2 ^ 2 = 1 := by rw [← sq_abs, hz, one_pow]
      rw [modelDefect, h2] at h
      linarith [smoothTransition.lt_one_of_lt_one hr.2]
  · rintro (⟨-, h⟩ | ⟨hz, hr⟩)
    · exact h
    · have h2 : q 2 ^ 2 = 1 := by rw [← sq_abs, hz, one_pow]
      rw [modelDefect, h2, smoothTransition.one_of_one_le (not_lt.1 fun h => hr ⟨hz, h⟩)]
      ring

/-- The smooth transition increases strictly on the unit interval. -/
theorem strictMonoOn_transition : StrictMonoOn smoothTransition (Icc 0 1) :=
  fun _ ha _ hb hab => Real.smoothTransition_lt_of_lt ha.1 hb.2 hab

/-- The smooth transition as a self-homeomorphism of the unit interval. -/
def transitionHomeo : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x : Icc (0 : ℝ) 1 =>
      (⟨smoothTransition x, smoothTransition.nonneg _, smoothTransition.le_one _⟩ : Icc (0 : ℝ) 1))
      ⟨fun x y h => Subtype.ext (strictMonoOn_transition.injOn x.2 y.2 (congrArg Subtype.val h)),
        fun y => by
          obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc zero_le_one
            smoothTransition.continuous.continuousOn
            (show (y : ℝ) ∈ Icc (smoothTransition 0) (smoothTransition 1) by
              rw [smoothTransition.zero, smoothTransition.one]; exact y.2)
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
    ((smoothTransition.continuous.comp continuous_subtype_val).subtype_mk _)

/-- The squared radius of the side of a tunnel at the height `z`. -/
def sideSq (z : ℝ) : ℝ :=
  (transitionHomeo.symm (projIcc 0 1 zero_le_one ((1 + z ^ 2) / 2)) : Icc (0 : ℝ) 1)

/-- The squared radius is continuous. -/
theorem continuous_sideSq : Continuous sideSq :=
  continuous_subtype_val.comp (transitionHomeo.symm.continuous.comp
    (continuous_projIcc.comp (by fun_prop)))

/-- The squared radius lies in the unit interval. -/
theorem sideSq_mem (z : ℝ) : sideSq z ∈ Icc (0 : ℝ) 1 :=
  (transitionHomeo.symm (projIcc 0 1 zero_le_one ((1 + z ^ 2) / 2))).2

/-- The defining equation of the squared radius. -/
theorem smoothTransition_sideSq {z : ℝ} (hz : |z| ≤ 1) :
    smoothTransition (sideSq z) = (1 + z ^ 2) / 2 := by
  have hmem : (1 + z ^ 2) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by nlinarith [(sq_le_one_iff_abs_le_one z).2 hz]⟩
  have := congrArg Subtype.val (transitionHomeo.apply_symm_apply (projIcc 0 1 zero_le_one
    ((1 + z ^ 2) / 2)))
  rw [sideSq, projIcc_of_mem _ hmem]
  rw [projIcc_of_mem _ hmem] at this
  exact this

/-- The squared radius is positive on the segment. -/
theorem sideSq_pos {z : ℝ} (hz : |z| ≤ 1) : 0 < sideSq z := by
  by_contra h
  have := smoothTransition_sideSq hz
  rw [smoothTransition.zero_of_nonpos (not_lt.1 h)] at this
  linarith [sq_nonneg z]

/-- At the ends of the segment the side reaches the unit circle. -/
theorem sideSq_eq_one {z : ℝ} (hz : |z| = 1) : sideSq z = 1 := by
  have h := smoothTransition_sideSq hz.le
  rw [show z ^ 2 = 1 by rw [← sq_abs, hz, one_pow]] at h
  exact (sideSq_mem z).2.antisymm (smoothTransition.eq_one_iff_one_le.1 (by linarith))

/-- The point of the side of a tunnel with the given height and angle. -/
def sidePoint (z : ℝ) (u : Circle) : E3 :=
  WithLp.toLp 2 ![√(sideSq z) * (u : ℂ).re, √(sideSq z) * (u : ℂ).im, z]

/-- The height of a point of the side. -/
theorem sidePoint_two (z : ℝ) (u : Circle) : sidePoint z u 2 = z := by simp [sidePoint]

/-- The distance from the axis of a point of the side. -/
theorem sidePoint_sq (z : ℝ) (u : Circle) :
    sidePoint z u 0 ^ 2 + sidePoint z u 1 ^ 2 = sideSq z := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h
  simp only [sidePoint, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
    Real.sq_sqrt (sideSq_mem z).1]
  linear_combination sideSq z * h

/-- The coordinates of the side are continuous. -/
theorem continuous_sidePoint : Continuous fun p : ℝ × Circle => sidePoint p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : Continuous fun p : ℝ × Circle => √(sideSq p.1) :=
    Real.continuous_sqrt.comp (continuous_sideSq.comp continuous_fst)
  fin_cases i <;> simp <;> fun_prop

/-- The coordinates of the side are injective. -/
theorem sidePoint_injective {z z' : ℝ} (hz : |z| ≤ 1) {u u' : Circle}
    (h : sidePoint z u = sidePoint z' u') : z = z' ∧ u = u' := by
  have h2 : z = z' := by simpa [sidePoint_two] using congrArg (fun q : E3 => q 2) h
  subst h2
  have hr : √(sideSq z) ≠ 0 := Real.sqrt_ne_zero'.2 (sideSq_pos hz)
  refine ⟨rfl, Subtype.ext (Complex.ext ?_ ?_)⟩
  · exact mul_left_cancel₀ hr (by simpa [sidePoint] using congrArg (fun q : E3 => q 0) h)
  · exact mul_left_cancel₀ hr (by simpa [sidePoint] using congrArg (fun q : E3 => q 1) h)

/-- A point of the segment's closed slab with the radius of the side is on the zero set. -/
theorem modelDefect_sidePoint {z : ℝ} (hz : |z| ≤ 1) (u : Circle) :
    modelDefect (sidePoint z u) = 0 := by
  rw [modelDefect, sidePoint_sq, sidePoint_two, smoothTransition_sideSq hz]
  ring

/-- **The side of a tunnel is parametrised by height and angle.** -/
theorem tunnelSide_eq :
    tunnelSide = (fun p : ℝ × Circle => sidePoint p.1 p.2) '' (Ioo (-1) 1 ×ˢ univ) := by
  ext q
  constructor
  · rintro ⟨hz, hq⟩
    have hu : q 0 ^ 2 + q 1 ^ 2 = sideSq (q 2) := by
      have h1 := smoothTransition_sideSq hz.le
      rw [modelDefect] at hq
      have h2 : smoothTransition (q 0 ^ 2 + q 1 ^ 2) < 1 := by
        nlinarith [(sq_lt_one_iff_abs_lt_one (q 2)).2 hz]
      have h3 : q 0 ^ 2 + q 1 ^ 2 ≤ 1 := le_of_lt (not_le.1 fun hle => by
        rw [smoothTransition.one_of_one_le hle] at h2; exact lt_irrefl _ h2)
      exact strictMonoOn_transition.injOn ⟨by positivity, h3⟩ (sideSq_mem _)
        (by rw [h1]; linarith)
    have hpos : 0 < √(sideSq (q 2)) := Real.sqrt_pos.2 (sideSq_pos hz.le)
    have hn : ‖((q 0 : ℂ) + q 1 * Complex.I) / √(sideSq (q 2))‖ = 1 := by
      rw [norm_div, Complex.norm_add_mul_I, hu, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos, div_self hpos.ne']
    refine ⟨(q 2, ⟨((q 0 : ℂ) + q 1 * Complex.I) / √(sideSq (q 2)), mem_sphere_zero_iff_norm.2 hn⟩),
      ⟨abs_lt.1 hz, mem_univ _⟩, ?_⟩
    ext i
    fin_cases i <;> simp [sidePoint, Complex.div_ofReal_re, Complex.div_ofReal_im,
      mul_div_cancel₀ _ hpos.ne']
  · rintro ⟨⟨z, u⟩, ⟨hz, -⟩, rfl⟩
    refine ⟨?_, modelDefect_sidePoint (abs_lt.2 hz).le u⟩
    rw [sidePoint_two]
    exact abs_lt.2 hz

/-- **A graph circle on the side bounds a disc of the model** that meets the boundary of the
model in that circle only. -/
theorem exists_tunnelDisc {f : Circle → ℝ} (hf : Continuous f) (hf1 : ∀ u, |f u| < 1) :
    ∃ D : closedBall (0 : ℂ) 1 → E3, Continuous D ∧ Function.Injective D ∧
      (∀ z, |D z 2| < 1 ∧ D z ∈ tunnelModel) ∧
      (∀ z : closedBall (0 : ℂ) 1, D z ∈ frontier tunnelModel ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = sidePoint (f u) u := by
  set F : closedBall (0 : ℂ) 1 → ℝ := fun z => ‖(z : ℂ)‖ * f (Circle.exp (Complex.arg (z : ℂ)))
  have hF : Continuous F := (continuous_norm_mul_comp_exp_arg hf).comp continuous_subtype_val
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z =>
    mem_closedBall_zero_iff.1 z.2
  have hF1 : ∀ z, |F z| < 1 := fun z => by
    rw [show |F z| = ‖(z : ℂ)‖ * |f (Circle.exp (Complex.arg (z : ℂ)))| by
      simp [F, abs_mul]]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hle z)).trans_lt (hf1 _)
  set D : closedBall (0 : ℂ) 1 → E3 := fun z =>
    WithLp.toLp 2 ![√(sideSq (F z)) * (z : ℂ).re, √(sideSq (F z)) * (z : ℂ).im, F z] with hD
  have hDz : ∀ z, D z 2 = F z := fun z => by simp [hD]
  have hr : ∀ z, D z 0 ^ 2 + D z 1 ^ 2 = sideSq (F z) * ‖(z : ℂ)‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [hD, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
      Real.sq_sqrt (sideSq_mem _).1]
    ring
  have hneg : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → modelDefect (D z) < 0 := fun z hz => by
    have h1 := Real.smoothTransition_lt_of_lt
      (mul_nonneg (sideSq_mem (F z)).1 (sq_nonneg ‖(z : ℂ)‖)) (sideSq_mem (F z)).2
      (mul_lt_of_lt_one_right (sideSq_pos (hF1 z).le) (pow_lt_one₀ (norm_nonneg _) hz two_ne_zero))
    rw [smoothTransition_sideSq (hF1 z).le] at h1
    rw [modelDefect, hr, hDz]
    linarith
  have hzero : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → modelDefect (D z) = 0 := fun z hz => by
    rw [modelDefect, hr, hDz, hz, one_pow, mul_one, smoothTransition_sideSq (hF1 z).le]
    ring
  refine ⟨D, ?_, fun z z' h => ?_, fun z => ⟨(hDz z).symm ▸ hF1 z, ?_⟩, fun z => ?_,
    fun z u hzu => ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h : Continuous fun z => √(sideSq (F z)) :=
      Real.continuous_sqrt.comp (continuous_sideSq.comp hF)
    fin_cases i <;> simp <;> fun_prop
  · have h2 : F z = F z' := by simpa [hDz] using congrArg (fun q : E3 => q 2) h
    have hne : √(sideSq (F z)) ≠ 0 := Real.sqrt_ne_zero'.2 (sideSq_pos (hF1 z).le)
    refine Subtype.ext (Complex.ext ?_ ?_)
    · exact mul_left_cancel₀ hne (by simpa [hD, ← h2] using congrArg (fun q : E3 => q 0) h)
    · exact mul_left_cancel₀ hne (by simpa [hD, ← h2] using congrArg (fun q : E3 => q 1) h)
  · rw [mem_tunnelModel_iff]
    rcases (hle z).lt_or_eq with h | h
    exacts [(hneg z h).le, (hzero z h).le]
  · rw [frontier_tunnelModel]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact (hle z).eq_or_lt.resolve_right fun hlt => (hneg z hlt).ne h
      · rw [mem_ofPred_eq, hDz] at h
        exact absurd h (hF1 z).ne
    · exact fun h => Or.inl ⟨(hDz z).symm ▸ hF1 z, hzero z h⟩
  · have : F z = f u := by simp [F, hzu, Circle.exp_arg, Circle.norm_coe]
    simp [hD, sidePoint, this, hzu]

end FloerAnalysis.Surgery
