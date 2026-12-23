import Canon.Lemmas.ComplementaryLemmas.IsingFourSpin
import Canon.Lemmas.ComplementaryLemmas.Plumbing.Expansion

/-!
# The four-spin function of the Ising model satisfies duality

The four-spin function of the critical Ising model at the points `0`, `x`, `1`, `∞` is
`(|1 + √(1 - x)| + |1 - √(1 - x)|) / (2 |x (1 - x)| ^ (1 / 4))`. For every φ³-diagram it is the sum
of the absolute squares of two functions that expand as the blocks of the diagram, for the conformal
weights `0`, `1 / 16` and `1 / 2` of the labels `1`, `σ` and `ψ`.
-/

open CFT CFT.Phi3Diagram Set Filter
open scoped Manifold Topology

noncomputable section

namespace ComplementaryLemmas.Plumbing

open IsingFourSpin FourPointDiagram

/-- The four-spin function of the critical Ising model. -/
def fourSpin (x : ℂ) : ℝ :=
  (‖1 + (1 - x).sqrt‖ + ‖1 - (1 - x).sqrt‖) / (2 * ‖x * (1 - x)‖ ^ (1 / 4 : ℝ))

/-- The factor that the blocks have in common. -/
def commonFactor (x : ℂ) : ℂ := x ^ (-1 / 8 : ℂ) * (1 - x) ^ (-1 / 8 : ℂ)

/-- The blocks of the four-spin function in the three channels. -/
def spinBlock (k : Fin 3) (i : Fin 2) (x : ℂ) : ℂ := commonFactor x * channel k i x

/-- The eighth power of the common factor. -/
theorem commonFactor_pow_eight (x : ℂ) : commonFactor x ^ 8 = x⁻¹ * (1 - x)⁻¹ := by
  have h (z : ℂ) : (z ^ (-1 / 8 : ℂ)) ^ 8 = z⁻¹ := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_neg_one]
    norm_num
  rw [commonFactor, mul_pow, h, h]

variable {x : ℂ}

/-- **The four-spin function is the sum of the absolute squares of the blocks.** -/
theorem sum_norm_spinBlock (hx : 0 < x.im) (k : Fin 3) :
    ∑ i, ‖spinBlock k i x‖ ^ 2 = fourSpin x := by
  have h1 : ‖commonFactor x‖ ^ 2 = (‖x * (1 - x)‖ ^ (1 / 4 : ℝ))⁻¹ := by
    have h : (‖commonFactor x‖ ^ 2) ^ 4 = ‖x * (1 - x)‖⁻¹ := by
      rw [← pow_mul, ← norm_pow, commonFactor_pow_eight, ← mul_inv, norm_inv]
    rw [← Real.inv_rpow (norm_nonneg _), ← h, one_div]
    exact (Real.pow_rpow_inv_natCast (sq_nonneg _) four_ne_zero).symm
  have h2 : ‖vacuumBlock x‖ ^ 2 = ‖1 + (1 - x).sqrt‖ / 2 := by
    rw [← norm_pow, vacuumBlock_pow_two, norm_div, Complex.norm_ofNat]
  have h3 : ‖energyBlock x‖ ^ 2 = ‖1 - (1 - x).sqrt‖ / 2 := by
    rw [← norm_pow, energyBlock_pow_two, norm_div, Complex.norm_ofNat]
  simp_rw [spinBlock, norm_mul, mul_pow]
  rw [← Finset.mul_sum, sum_norm_channel hx, h1, h2, h3, fourSpin]
  field_simp

/-- The common factor has no zeros. -/
theorem commonFactor_ne_zero (h0 : x ≠ 0) (h1 : x ≠ 1) : commonFactor x ≠ 0 := fun h => by
  have h2 := commonFactor_pow_eight x
  rw [h, zero_pow (by norm_num), eq_comm] at h2
  exact mul_ne_zero (inv_ne_zero h0) (inv_ne_zero (sub_ne_zero.2 h1.symm)) h2

/-- The blocks are holomorphic on the upper half plane. -/
theorem differentiableAt_spinBlock (hx : 0 < x.im) (k : Fin 3) (i : Fin 2) :
    DifferentiableAt ℂ (spinBlock k i) x := by
  have h0 : x ∈ Complex.slitPlane := Or.inr hx.ne'
  have h1 : 1 - x ∈ Complex.slitPlane := Or.inr (by simpa using hx.ne')
  have hP := analyticAt_vacuumBlock h1
  have hc (j : Fin 2) : DifferentiableAt ℂ (channel 0 j) x := by
    fin_cases j
    · exact hP.differentiableAt
    · exact ((analyticAt_sqrt h0).div (analyticAt_const.mul hP)
        (mul_ne_zero two_ne_zero (vacuumBlock_ne_zero x))).differentiableAt
  have hf : DifferentiableAt ℂ commonFactor x :=
    (differentiableAt_id.cpow_const h0).mul
      (((differentiableAt_const 1).sub differentiableAt_id).cpow_const h1)
  have hs : DifferentiableAt ℂ (fun x => commonFactor x * ∑ j, mixing k i j * channel 0 j x) x :=
    hf.mul (DifferentiableAt.fun_sum fun j _ => (hc j).const_mul _)
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hx] with y hy
  rw [spinBlock, channel_eq hy]

/-! ### The expansion of the blocks -/

/-- The exponent of a block at the degeneration, in eighths. -/
def blockExponent (k : Fin 3) (i : Fin 2) : ℤ := ![-1, -1, 0] k + 4 * i.val

/-- The part of a block that is holomorphic at the degeneration. -/
def regularPart (i : Fin 2) (x : ℂ) : ℂ := ![vacuumBlock x, (2 * vacuumBlock x)⁻¹] i

/-- The eighth power of a block in the coordinate of its channel. -/
theorem exists_spinBlock_pow (k : Fin 3) (i : Fin 2) : ∃ c : ℂ, ∀ x : ℂ, x ≠ 0 → x ≠ 1 →
    spinBlock k i x ^ 8 = c * (channelCoord k x ^ blockExponent k i *
      (1 - channelCoord k x)⁻¹) * regularPart i (channelCoord k x) ^ 8 := by
  have h8 (x : ℂ) : x.sqrt ^ 8 = x ^ 4 := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, sqrt_pow_two]
  have h8' (x : ℂ) : x.sqrt.sqrt ^ 8 = x ^ 2 := by
    rw [h8, show 4 = 2 * 2 from rfl, pow_mul, sqrt_pow_two]
  have hB (x : ℂ) (i : Fin 2) : ![vacuumBlock, energyBlock] i x ^ 8 =
      x ^ (4 * i.val) * regularPart i x ^ 8 := by
    fin_cases i
    · simp [regularPart]
    · show (x.sqrt / (2 * vacuumBlock x)) ^ 8 = x ^ 4 * ((2 * vacuumBlock x)⁻¹) ^ 8
      rw [div_eq_mul_inv, mul_pow, h8]
  have hz (k : Fin 3) (u : ℂ) (hu : u ≠ 0) : u ^ blockExponent k i =
      u ^ (![-1, -1, 0] k : ℤ) * u ^ (4 * i.val) := by
    rw [blockExponent, zpow_add₀ hu]
    norm_cast
  refine ⟨![1, 1, -1] k, fun x h0 h1 => ?_⟩
  have h1' : 1 - x ≠ 0 := sub_ne_zero.2 h1.symm
  rw [spinBlock, mul_pow, commonFactor_pow_eight]
  fin_cases k
  · have hc : channel 0 i x = ![vacuumBlock, energyBlock] i x := by fin_cases i <;> rfl
    show x⁻¹ * (1 - x)⁻¹ * channel 0 i x ^ 8 =
      1 * (x ^ blockExponent 0 i * (1 - x)⁻¹) * regularPart i x ^ 8
    rw [hc, hB, hz 0 x h0]
    simp
    ring
  · have hc : channel 1 i x = ![vacuumBlock, energyBlock] i (1 - x) := by fin_cases i <;> rfl
    show x⁻¹ * (1 - x)⁻¹ * channel 1 i x ^ 8 =
      1 * ((1 - x) ^ blockExponent 1 i * (1 - (1 - x))⁻¹) * regularPart i (1 - x) ^ 8
    rw [hc, hB, hz 1 _ h1']
    simp
    ring
  · have hc : channel 2 i x = x.sqrt.sqrt * ![vacuumBlock, energyBlock] i x⁻¹ := by
      fin_cases i <;> rfl
    show x⁻¹ * (1 - x)⁻¹ * channel 2 i x ^ 8 =
      -1 * (x⁻¹ ^ blockExponent 2 i * (1 - x⁻¹)⁻¹) * regularPart i x⁻¹ ^ 8
    have hx : x⁻¹ * (1 - x)⁻¹ * x ^ 2 = -1 * (1 - x⁻¹)⁻¹ := by
      rw [show 1 - x⁻¹ = -1 * (1 - x) * x⁻¹ by field_simp; ring]
      field_simp
    rw [hc, mul_pow, hB, hz 2 _ (inv_ne_zero h0), h8']
    simp only [Matrix.cons_val, zpow_zero]
    linear_combination x⁻¹ ^ (4 * i.val) * regularPart i x⁻¹ ^ 8 * hx

/-- The powers of the coordinate of a channel in terms of the ratio. -/
theorem exists_turned_zpow (d : Fin 2) (M : ℤ) : ∃ (n : ℤ) (c : ℂ), ∀ x : ℂ, x ≠ 1 →
    turned d x ^ M * (1 - turned d x)⁻¹ = c * x ^ M * (1 - x) ^ n := by
  fin_cases d
  · exact ⟨-1, 1, fun x _ => by simp [turned]⟩
  · refine ⟨1 - M, (-1) ^ M, fun x h1 => ?_⟩
    have h2 : 1 - x ≠ 0 := sub_ne_zero.2 h1.symm
    have h3 : x / (x - 1) = -1 * x * (1 - x)⁻¹ := by
      rw [← neg_sub 1 x]
      field_simp
    have h4 : 1 - x / (x - 1) = (1 - x)⁻¹ := by
      rw [h3]
      field_simp
      ring
    show (x / (x - 1)) ^ M * (1 - x / (x - 1))⁻¹ = _
    rw [h4, h3, mul_zpow, mul_zpow, inv_inv, inv_zpow', sub_eq_add_neg 1 M, zpow_add₀ h2, zpow_one]
    ring

/-- The part of a block that is holomorphic at the degeneration, in terms of the ratio. -/
theorem analyticAt_regularPart (d : Fin 2) (i : Fin 2) (n : ℤ) {x : ℂ}
    (h1 : 1 - x ∈ Complex.slitPlane) (h2 : 1 - turned d x ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun x => Complex.exp (n / 8 * Complex.log (1 - x)) *
      regularPart i (turned d x)) x := by
  have hx : x - 1 ≠ 0 := fun h => by
    rw [← neg_sub, h, neg_zero] at h1
    exact Complex.zero_notMem_slitPlane h1
  have ht : AnalyticAt ℂ (turned d) x := by
    fin_cases d
    · exact analyticAt_id
    · exact analyticAt_id.div (analyticAt_id.sub analyticAt_const) hx
  have hP := (analyticAt_vacuumBlock h2).fun_comp ht
  refine (analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).clog h1)).cexp.mul ?_
  fin_cases i
  · exact hP
  · exact (analyticAt_const.mul hP).inv (mul_ne_zero two_ne_zero (vacuumBlock_ne_zero _))

/-- This part has no zeros. -/
theorem regularPart_ne_zero (i : Fin 2) (x : ℂ) : regularPart i x ≠ 0 := by
  have h := vacuumBlock_ne_zero x
  fin_cases i
  · exact h
  · exact inv_ne_zero (mul_ne_zero two_ne_zero h)

/-- The turned cross ratio is not real if the cross ratio is not. -/
theorem im_turned_ne_zero (d : Fin 2) (hx : x.im ≠ 0) : (turned d x).im ≠ 0 := by
  obtain ⟨ε, hε, h⟩ := exists_im_eq 0 d
  obtain ⟨r, hr, h⟩ := h x
  exact ne_of_eq_of_ne h (mul_ne_zero hr.ne' (mul_ne_zero (fun h0 => by simp [h0] at hε) hx))

/-- A block as a function on the family is holomorphic. -/
theorem mdifferentiable_spinBlock (k : Fin 3) (i : Fin 2) : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ)
    fun b : fourPoints.base => spinBlock k i (b.1 0) := fun b =>
  (differentiableAt_spinBlock (im_pos b) k i).mdifferentiableAt.comp b (mdifferentiable_parameter b)

variable {Γ : Phi3Diagram 0 4} {a : Fin Γ.vertices × Fin 3} {k : Fin 3} {d : Fin 2}

/-- The labels on the propagator. -/
theorem IsPropagator.label_eq (ha : IsPropagator Γ a) (i : Fin 2) :
    (labelling Γ i).label a = FourPointDiagram.inner i ∧
      (labelling Γ i).label (Γ.pair a) = FourPointDiagram.inner i :=
  ⟨if_neg ha.pair_ne, if_neg ha.pair_pair_ne⟩

/-- **The blocks of the four-spin function expand as the blocks of the diagram**, for the conformal
weights of the Ising model. -/
theorem IsChannel.hasExpansion_spinBlock (hΓ : IsChannel Γ a k d) {W : Set fourPoints.base}
    {t : fourPoints.base → Fin Γ.vertices × Fin 3 → ℂ} (hW : Γ.IsPlumbedOver fourPoints W t) :
    Γ.HasExpansion ![0, 1 / 16, 1 / 2] (labelling Γ) W t fun i b => spinBlock k i (b.1 0) := by
  choose c hc using exists_spinBlock_pow k
  choose n c' hc' using fun i => exists_turned_zpow d (blockExponent k i)
  refine hΓ.hasExpansion hW (fun i => (mdifferentiable_spinBlock k i).continuous)
    (S := fun i x => Complex.exp (n i / 8 * Complex.log (1 - x)) * regularPart i (turned d x))
    (fun i => ?_) (fun i x hx => ?_) (n := 8) (by norm_num) (M := blockExponent k)
    (C := fun i => c i * c' i) (fun i b => ?_) (α := (![-1, -1, 0] k : ℤ) / 8) fun i => ?_
  · have h0 : turned d 0 = 0 := by fin_cases d <;> simp [turned]
    exact analyticAt_regularPart d i (n i) (by simp) (by simp [h0])
  · refine ⟨(analyticAt_regularPart d i (n i) (Or.inr ?_) (Or.inr ?_)).continuousAt,
      mul_ne_zero (Complex.exp_ne_zero _) (regularPart_ne_zero i _)⟩
    · simpa using hx
    · simpa using im_turned_ne_zero d hx
  · have h1 : ratio k d b ≠ 1 := fun h => im_ratio_ne_zero k d b (by rw [h, Complex.one_im])
    have h2 : channelCoord k (b.1 0) = turned d (ratio k d b) :=
      (turned_turned_self d (channelCoord_ne k b).2).symm
    have h3 : 1 - ratio k d b ≠ 0 := sub_ne_zero.2 h1.symm
    rw [hc i _ (ne_of_im_pos (im_pos b)).1 (ne_of_im_pos (im_pos b)).2, h2, hc' i _ h1, mul_pow,
      ← Complex.exp_nat_mul, ← mul_assoc _ _ (Complex.log _), Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num : (8 : ℂ) ≠ 0), Complex.exp_int_mul, Complex.exp_log h3]
    ring
  · rw [(hΓ.1.label_eq i).1, (hΓ.1.label_eq i).2, blockExponent]
    fin_cases i
    · simp [FourPointDiagram.inner]
    · simp [FourPointDiagram.inner]
      ring

/-! ### Duality -/

/-- Functions on the upper half plane, times the common factor of the blocks. -/
def mulCommonFactor : ({x : ℂ | 0 < x.im} → ℂ) →ₗ[ℂ] fourPoints.base → ℂ where
  toFun f b := commonFactor (b.1 0) * f ⟨b.1 0, im_pos b⟩
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The common factor can be cancelled. -/
theorem injective_mulCommonFactor : Function.Injective mulCommonFactor := fun _ _ h =>
  funext fun x => mul_left_cancel₀ (commonFactor_ne_zero (ne_of_im_pos x.2).1 (ne_of_im_pos x.2).2)
    (congrFun h ⟨fun _ => x.1, x.2⟩)

/-- The blocks of every channel are linearly independent. -/
theorem linearIndependent_spinBlock (k : Fin 3) :
    LinearIndependent ℂ fun i (b : fourPoints.base) => spinBlock k i (b.1 0) :=
  (linearIndependent_channel k).map' mulCommonFactor
    (LinearMap.ker_eq_bot.2 injective_mulCommonFactor)

/-- The space that is spanned by the blocks. -/
def spinSpace : Submodule ℂ (fourPoints.base → ℂ) :=
  .span ℂ (range fun i b => spinBlock 0 i (b.1 0))

/-- The blocks of every channel span this space. -/
theorem span_spinBlock (k : Fin 3) :
    Submodule.span ℂ (range fun i (b : fourPoints.base) => spinBlock k i (b.1 0)) = spinSpace := by
  have h (k : Fin 3) : Submodule.span ℂ (range fun i (b : fourPoints.base) =>
      spinBlock k i (b.1 0)) = (Submodule.span ℂ (range fun i (x : {x : ℂ | 0 < x.im}) =>
        channel k i x)).map mulCommonFactor := by
    rw [Submodule.map_span, ← range_comp]
    rfl
  rw [spinSpace, h, h, span_channel k]

/-- The four-spin function as a sum over the blocks. -/
theorem fourSpin_eq_sum (k : Fin 3) (b : fourPoints.base) : (fourSpin (b.1 0) : ℂ) =
    ∑ i, spinBlock k i (b.1 0) * starRingEnd ℂ (spinBlock k i (b.1 0)) := by
  rw [← sum_norm_spinBlock (im_pos b) k, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.mul_conj', Complex.ofReal_pow]

/-- **The four-spin function of the Ising model satisfies duality.** -/
theorem satisfiesDuality_fourSpin : SatisfiesDuality couplings id ![0, 1 / 16, 1 / 2]
    ![0, 1 / 16, 1 / 2] (fun _ => 1) fourPoints (fun b => fourSpin (b.1 0)) spinSpace := by
  intro Γ
  refine ⟨exists_isPlumbedOver Γ, fun W t hW => ?_⟩
  obtain ⟨a, k, d, hΓ⟩ := exists_isChannel Γ
  have hE := hΓ.hasExpansion_spinBlock hW
  have hm := mdifferentiable_spinBlock k
  exact ⟨Fin 2, inferInstance, .ofBijective _ (bijective_labelling Γ),
    fun i b => spinBlock k i (b.1 0), fun i b => spinBlock k i (b.1 0), hm, hm,
    fourSpin_eq_sum k, linearIndependent_spinBlock k, span_spinBlock k, hE, hE⟩

end ComplementaryLemmas.Plumbing
