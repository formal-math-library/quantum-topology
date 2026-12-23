import Canon.Lemmas.ComplementaryLemmas.Plumbing.Family

/-!
# Regions of spheres that are plumbed from a diagram

For every φ³-diagram of type `(0, 4)` the four-pointed spheres that are plumbed from it form a
connected region of the family of the points `0`, `x`, `1`, `∞`. On this region the modulus has a
continuous logarithm, and it becomes arbitrarily small.
-/

open CFT CFT.Phi3Diagram Set Filter
open scoped Manifold Topology

noncomputable section

namespace ComplementaryLemmas.Plumbing

/-! ### The cross ratio as a function of the parameter -/

/-- The coordinate of a channel is an involution. -/
theorem channelCoord_channelCoord (k : Fin 3) (x : ℂ) : channelCoord k (channelCoord k x) = x := by
  fin_cases k
  · rfl
  · exact sub_sub_cancel 1 x
  · exact inv_inv x

/-- The turned cross ratio turned again. -/
theorem turned_turned_self (d : Fin 2) {x : ℂ} (h1 : x ≠ 1) : turned d (turned d x) = x := by
  fin_cases d
  · rfl
  · exact turned_turned 1 h1

/-- The upper half plane goes to one of the half planes. -/
theorem exists_im_eq (k : Fin 3) (d : Fin 2) : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ x : ℂ, ∃ r : ℝ, 0 < r ∧
    (channelCoord k (turned d x)).im = r * (ε * x.im) := by
  have hi (x : ℂ) : ∃ r : ℝ, 0 < r ∧ x⁻¹.im = r * (-1 * x.im) := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨1, one_pos, by simp⟩
    · refine ⟨(Complex.normSq x)⁻¹, inv_pos.2 (Complex.normSq_pos.2 hx), ?_⟩
      rw [Complex.inv_im]
      ring
  have hk : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ x : ℂ, ∃ r : ℝ, 0 < r ∧
      (channelCoord k x).im = r * (ε * x.im) := by
    fin_cases k
    · exact ⟨1, one_mul 1, fun x => ⟨1, one_pos, by simp [channelCoord]⟩⟩
    · exact ⟨-1, by norm_num, fun x => ⟨1, one_pos, by simp [channelCoord]⟩⟩
    · exact ⟨-1, by norm_num, hi⟩
  have hd : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ x : ℂ, ∃ r : ℝ, 0 < r ∧
      (turned d x).im = r * (ε * x.im) := by
    fin_cases d
    · exact ⟨1, one_mul 1, fun x => ⟨1, one_pos, by simp [turned]⟩⟩
    · refine ⟨-1, by norm_num, fun x => ?_⟩
      rcases eq_or_ne x 1 with rfl | hx
      · exact ⟨1, one_pos, by simp [turned]⟩
      · obtain ⟨r, hr, h⟩ := hi (x - 1)
        refine ⟨r, hr, ?_⟩
        have h1 : x / (x - 1) = 1 + (x - 1)⁻¹ := by
          have := sub_ne_zero.2 hx
          field_simp
          ring
        show (x / (x - 1)).im = _
        rw [h1, Complex.add_im, h]
        simp
  obtain ⟨ε, hε, hk⟩ := hk
  obtain ⟨ε', hε', hd⟩ := hd
  refine ⟨ε * ε', by rw [mul_mul_mul_comm, hε, hε', one_mul], fun x => ?_⟩
  obtain ⟨r, hr, h⟩ := hk (turned d x)
  obtain ⟨r', hr', h'⟩ := hd x
  refine ⟨r * r', mul_pos hr hr', ?_⟩
  rw [h, h']
  ring

variable (k : Fin 3) (d : Fin 2)

/-- The ratio of the modulus with which the sphere with the marks `0`, `x`, `1`, `∞` is plumbed. -/
def ratio (b : fourPoints.base) : ℂ := turned d (channelCoord k (b.1 0))

/-- The parameter is not real. -/
theorem im_pos (b : fourPoints.base) : 0 < (b.1 0).im := b.2

/-- The coordinate of the parameter in a channel is neither `0` nor `1`. -/
theorem channelCoord_ne (b : fourPoints.base) :
    channelCoord k (b.1 0) ≠ 0 ∧ channelCoord k (b.1 0) ≠ 1 := by
  obtain ⟨h0, h1⟩ := ne_of_im_pos (im_pos b)
  fin_cases k
  · exact ⟨h0, h1⟩
  · exact ⟨sub_ne_zero.2 h1.symm, fun h => h0 (sub_eq_self.1 h)⟩
  · exact ⟨inv_ne_zero h0, inv_eq_one.not.2 h1⟩

/-- The parameter is given by the ratio. -/
theorem channelCoord_ratio (b : fourPoints.base) :
    channelCoord k (turned d (ratio k d b)) = b.1 0 := by
  rw [ratio, turned_turned_self d (channelCoord_ne k b).2, channelCoord_channelCoord]

/-- The ratio is given by the parameter. -/
theorem ratio_eq_iff {b : fourPoints.base} {x : ℂ} (hx : x ≠ 1) :
    b.1 0 = channelCoord k (turned d x) ↔ ratio k d b = x := by
  constructor
  · intro h
    rw [ratio, h, channelCoord_channelCoord, turned_turned_self d hx]
  · rintro rfl
    exact (channelCoord_ratio k d b).symm

/-- The ratio is not real. -/
theorem im_ratio_ne_zero (b : fourPoints.base) : (ratio k d b).im ≠ 0 := by
  obtain ⟨ε, -, h⟩ := exists_im_eq k d
  obtain ⟨r, -, h⟩ := h (ratio k d b)
  rw [channelCoord_ratio] at h
  intro h0
  have := im_pos b
  rw [h, h0, mul_zero, mul_zero] at this
  exact lt_irrefl 0 this

/-- The coordinate of a channel is continuous off `0`. -/
theorem continuous_channelCoord {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) : Continuous fun x => channelCoord k (f x) := by
  fin_cases k
  · exact hf
  · exact continuous_const.sub hf
  · exact hf.inv₀ h0

/-- The turned cross ratio is continuous off `1`. -/
theorem continuous_turned {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h1 : ∀ x, f x ≠ 1) : Continuous fun x => turned d (f x) := by
  fin_cases d
  · exact hf
  · exact hf.div (hf.sub continuous_const) fun x => sub_ne_zero.2 (h1 x)

/-- The ratio is a continuous function of the parameter. -/
theorem continuous_ratio : Continuous (ratio k d) :=
  continuous_turned d (continuous_channelCoord k ((continuous_apply 0).comp
    (continuous_subtype_val (p := fun x => x ∈ upperHalf)))
    fun b => (ne_of_im_pos (im_pos b)).1) fun b => (channelCoord_ne k b).2

/-- The region of the surfaces that are plumbed with the same diagram. -/
def region : Set fourPoints.base := {b | ‖ratio k d b‖ < 1 / 9}

/-- The region is connected. -/
theorem isPreconnected_region : IsPreconnected (region k d) := by
  obtain ⟨ε, hε, h⟩ := exists_im_eq k d
  have hpos (x : ℂ) : 0 < (channelCoord k (turned d x)).im ↔ 0 < ε * x.im := by
    obtain ⟨r, hr, h⟩ := h x
    rw [h, mul_pos_iff_of_pos_left hr]
  let D : Set ℂ := Metric.ball 0 (1 / 9) ∩ {x | 0 < ε * x.im}
  have hD : Convex ℝ D := (convex_ball _ _).inter
    (convex_halfSpace_gt (f := fun x : ℂ => ε * x.im) ⟨fun x y => by simp [mul_add],
      fun c x => by simp [mul_left_comm]⟩ 0)
  let g (x : D) : fourPoints.base := ⟨fun _ => channelCoord k (turned d x), (hpos x).2 x.2.2⟩
  have h1 (x : D) : x.1 ≠ 1 := fun h => by
    have := mem_ball_zero_iff.1 x.2.1
    rw [h, norm_one] at this
    norm_num at this
  have h0 (x : D) : turned d x.1 ≠ 0 := by
    have h0 : x.1 ≠ 0 := fun h => by
      have h2 := x.2.2
      rw [mem_ofPred_eq, h, Complex.zero_im, mul_zero] at h2
      exact lt_irrefl 0 h2
    fin_cases d
    · exact h0
    · exact (div_sub_one_ne h0 (h1 x)).1
  have hg : range g = region k d := by
    ext b
    constructor
    · rintro ⟨x, rfl⟩
      rw [region, mem_ofPred_eq, (ratio_eq_iff k d (h1 x)).1 rfl]
      exact mem_ball_zero_iff.1 x.2.1
    · intro hb
      refine ⟨⟨ratio k d b, mem_ball_zero_iff.2 hb, (hpos _).1 ?_⟩,
        Subtype.ext (funext fun i => ?_)⟩
      · rw [channelCoord_ratio]
        exact im_pos b
      · rw [Subsingleton.elim i 0]
        exact channelCoord_ratio k d b
  rw [← hg]
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.1 hD.isPreconnected
  exact isPreconnected_range (Continuous.subtype_mk (continuous_pi fun _ =>
    continuous_channelCoord k (continuous_turned d continuous_subtype_val h1) h0) _)

/-! ### The moduli and the dual cycles -/

/-- A number on the propagator, and `0` on the legs. -/
def onPropagator (Γ : Phi3Diagram 0 4) (w : ℂ) (h : Fin Γ.vertices × Fin 3) : ℂ :=
  if Γ.pair h = h then 0 else w

variable {Γ : Phi3Diagram 0 4} {a : Fin Γ.vertices × Fin 3}

/-- The numbers in the punctured disc are the moduli of the diagram. -/
theorem onPropagator_mem {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ < 1) :
    onPropagator Γ w ∈ Γ.PlumbingModulus := by
  refine ⟨fun h hh => ?_, fun h hh => if_pos hh⟩
  have hh' : Γ.pair (Γ.pair h) ≠ Γ.pair h := by rwa [Γ.pair_pair, ne_comm]
  rw [onPropagator, onPropagator, if_neg hh, if_neg hh']
  exact ⟨rfl, h0, h1⟩

/-- The logarithms of a number are the dual cycles of the diagram. -/
theorem onPropagator_mem_dualCycles {w τ : ℂ} (h : Complex.exp τ = w) :
    onPropagator Γ τ ∈ Γ.DualCycles (onPropagator Γ w) := by
  refine ⟨fun h hh => ?_, fun h hh => if_pos hh⟩
  have hh' : Γ.pair (Γ.pair h) ≠ Γ.pair h := by rwa [Γ.pair_pair, ne_comm]
  rw [onPropagator, onPropagator, onPropagator, if_neg hh, if_neg hh', if_neg hh]
  exact ⟨rfl, by assumption⟩

/-- A function with one value on the propagator that vanishes on the legs. -/
theorem IsPropagator.eq_onPropagator (ha : IsPropagator Γ a) {t : Fin Γ.vertices × Fin 3 → ℂ}
    (h1 : t (Γ.pair a) = t a) (h2 : ∀ h, Γ.pair h = h → t h = 0) : t = onPropagator Γ (t a) := by
  funext h
  by_cases hh : Γ.pair h = h
  · rw [onPropagator, if_pos hh, h2 h hh]
  · rw [onPropagator, if_neg hh]
    rcases ha.2 h hh with rfl | rfl
    · rfl
    · exact h1

/-- The sum over the half-edges. -/
theorem IsPropagator.sum_mul_onPropagator (ha : IsPropagator Γ a)
    (g : Fin Γ.vertices × Fin 3 → ℂ) (τ : ℂ) :
    ∑ h, g h * onPropagator Γ τ h = (g a + g (Γ.pair a)) * τ := by
  rw [Fintype.sum_eq_add a (Γ.pair a) ha.pair_ne.symm fun h hh => ?_, onPropagator, onPropagator,
    if_neg ha.pair_ne, if_neg ha.pair_pair_ne, add_mul]
  rw [onPropagator, if_pos, mul_zero]
  by_contra h1
  exact (ha.2 h h1).elim hh.1 hh.2

/-- The product of the factors of the two ends of the propagator. -/
def propagatorFactor (a : Fin Γ.vertices × Fin 3) : ℂ := slotFactor a.2 * slotFactor (Γ.pair a).2

/-- The factor is `9` or `-9`. -/
theorem propagatorFactor_eq (a : Fin Γ.vertices × Fin 3) :
    propagatorFactor a = (9 : ℝ) ∨ propagatorFactor a = (-9 : ℝ) := by
  have h (s t : Fin 3) : slotFactor s * slotFactor t = (9 : ℝ) ∨
      slotFactor s * slotFactor t = (-9 : ℝ) := by
    fin_cases s <;> fin_cases t <;> norm_num [slotFactor]
  exact h _ _

/-- The modulus with which the surface over a parameter is plumbed. -/
def modulus (a : Fin Γ.vertices × Fin 3) (k : Fin 3) (d : Fin 2) (b : fourPoints.base) : ℂ :=
  propagatorFactor a * ratio k d b

/-- The modulus is not real. -/
theorem im_modulus_ne_zero (b : fourPoints.base) : (modulus a k d b).im ≠ 0 := by
  rcases propagatorFactor_eq a with h9 | h9 <;> rw [modulus, h9, Complex.im_ofReal_mul]
  all_goals exact mul_ne_zero (by norm_num) (im_ratio_ne_zero k d b)

/-- The absolute value of the modulus. -/
theorem norm_modulus (b : fourPoints.base) : ‖modulus a k d b‖ = 9 * ‖ratio k d b‖ := by
  rw [modulus, propagatorFactor, norm_mul, norm_mul, norm_slotFactor, norm_slotFactor]
  norm_num

/-- The surfaces over the region have moduli and dual cycles. -/
theorem onPropagator_modulus_mem {b : fourPoints.base} (hb : b ∈ region k d) :
    onPropagator Γ (modulus a k d b) ∈ Γ.PlumbingModulus ∧
      onPropagator Γ (Complex.log (modulus a k d b)) ∈
        Γ.DualCycles (onPropagator Γ (modulus a k d b)) := by
  have h0 : modulus a k d b ≠ 0 := fun h0 => im_modulus_ne_zero k d b (by rw [h0]; rfl)
  have h1 : ‖ratio k d b‖ < 1 / 9 := hb
  exact ⟨onPropagator_mem h0 (by rw [norm_modulus]; linarith),
    onPropagator_mem_dualCycles (Complex.exp_log h0)⟩

/-- **The surfaces over the region are plumbed from the diagram.** -/
theorem IsChannel.isPlumbedOver (h : IsChannel Γ a k d) : Γ.IsPlumbedOver fourPoints (region k d)
    fun b => onPropagator Γ (Complex.log (modulus a k d b)) := by
  have hc : Continuous (modulus a k d) := continuous_const.mul (continuous_ratio k d)
  refine ⟨isOpen_lt (continuous_ratio k d).norm continuous_const, isPreconnected_region k d,
    (continuous_pi fun x => ?_).continuousOn, fun b hb => ?_⟩
  · by_cases hx : Γ.pair x = x
    · simp only [onPropagator, if_pos hx]
      exact continuous_const
    · simp only [onPropagator, if_neg hx]
      exact hc.clog fun b => Or.inr (im_modulus_ne_zero k d b)
  · obtain ⟨hq, ht⟩ := onPropagator_modulus_mem (a := a) k d hb
    refine ⟨_, hq, ht, (h.isPlumbed_iff hq b).2 ?_⟩
    rw [ratio_eq_iff k d (h.1.plumbedRatio_ne hq).2, plumbedRatio, onPropagator, if_neg h.1.pair_ne]
    exact (mul_div_cancel_left₀ _ (mul_ne_zero (slotFactor_ne_zero _) (slotFactor_ne_zero _))).symm

/-- The region touches the degeneration of the surfaces. -/
theorem exists_norm_modulus_lt (a : Fin Γ.vertices × Fin 3) (k : Fin 3) (d : Fin 2) {r : ℝ}
    (hr : 0 < r) : ∃ b ∈ region k d, ‖modulus a k d b‖ < r := by
  obtain ⟨ε, hε, h⟩ := exists_im_eq k d
  obtain ⟨δ, h0, h1⟩ := exists_between (lt_min (div_pos hr (by norm_num : (0 : ℝ) < 9))
    (by norm_num : (0 : ℝ) < 1 / 9))
  obtain ⟨h2, h3⟩ := lt_min_iff.1 h1
  let x : ℂ := (ε * δ : ℝ) * Complex.I
  obtain ⟨s, hs, h⟩ := h x
  have hx : ‖x‖ = δ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul, Real.norm_of_nonneg h0.le]
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp
  have hb : 0 < (channelCoord k (turned d x)).im := by
    rw [h, Complex.im_ofReal_mul, Complex.I_im, mul_one, ← mul_assoc ε, hε, one_mul]
    exact mul_pos hs h0
  have h4 : ratio k d ⟨fun _ => channelCoord k (turned d x), hb⟩ = x :=
    (ratio_eq_iff k d fun h5 => by rw [h5, norm_one] at hx; linarith).1 rfl
  refine ⟨⟨fun _ => channelCoord k (turned d x), hb⟩, ?_, ?_⟩
  · rw [region, mem_ofPred_eq, h4, hx]
    exact h3
  · rw [norm_modulus, h4, hx]
    linarith

/-- **Every diagram has a region of surfaces** of the family that are plumbed from it, with
arbitrarily small moduli. -/
theorem exists_isPlumbedOver (Γ : Phi3Diagram 0 4) : ∃ W t, Γ.IsPlumbedOver fourPoints W t ∧
    ∀ r > 0, ∃ b ∈ W, ∃ q ∈ Γ.PlumbingModulus, t b ∈ Γ.DualCycles q ∧ ‖q‖ < r := by
  obtain ⟨a, k, d, h⟩ := exists_isChannel Γ
  refine ⟨_, _, h.isPlumbedOver, fun r hr => ?_⟩
  obtain ⟨b, hb, hbr⟩ := exists_norm_modulus_lt a k d hr
  obtain ⟨hq, ht⟩ := onPropagator_modulus_mem (a := a) k d hb
  refine ⟨b, hb, _, hq, ht, (pi_norm_lt_iff hr).2 fun x => ?_⟩
  by_cases hx : Γ.pair x = x
  · rwa [onPropagator, if_pos hx, norm_zero]
  · rwa [onPropagator, if_neg hx]

end ComplementaryLemmas.Plumbing
