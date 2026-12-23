import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.SignExists
import Canon.Lemmas.BareCurves.RealVolumes
import Canon.Lemmas.BareCurves.Ring.Degree
import Canon.Lemmas.BareCurves.Ring.Isomorphic
import Canon.Lemmas.BareCurves.Ring.Surface
import Canon.Lemmas.BareCurves.Tube.FibreCurves
import Canon.Lemmas.BareCurves.Tube.ModelPath

/-!
# The simple curves of the model

In each fibre of the model with holomorphic curves there is exactly one embedded curve: the piece of
the quadric that is bounded by the Lagrangians. It has area `√2` and a sign. The other curves in the
fibre are coverings of it with at least two sheets.

The coordinate of the quadric turns curves in the fibre into holomorphic functions with values in a
ring, which have a number of sheets. It is the area, divided by that of the ring. The area of the
ring is less than `2 * √2`, so it is `√2`, as all areas are multiples of `√2`.

## Main results

* `BareCurves.exists_modelCurve_piece`: the simple curve in a fibre.
-/

open Manifold MeasureTheory Set SkeinCount TopologicalSpace
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

variable {x ρ c c' : ℝ}

/-- A smooth form in the plane that is the area form of the curves in the fibres. -/
private theorem exists_fibreForm (ρ c' : ℝ) : ∃ τ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ τ ∧
    ∀ w : ℂ, √|fibreLevel ρ| ≤ ‖w‖ → ∀ a b, τ w ![a, b] =
      c' * ρ / 2 * (1 + fibreLevel ρ ^ 2 / ‖w‖ ^ 4) * (conj a * b).im := by
  set l := fibreLevel ρ
  let D (w : ℂ) : ℝ := (‖w‖ ^ 2) ^ 2 + Real.smoothTransition (2 - 2 * ‖w‖ ^ 2 / |l|)
  have hD (w : ℂ) : D w ≠ 0 := by
    have h1 := Real.smoothTransition.nonneg (2 - 2 * ‖w‖ ^ 2 / |l|)
    rcases eq_or_ne w 0 with rfl | h
    · have h2 : D 0 = 1 := by
        simp [D, Real.smoothTransition.one_of_one_le]
      rw [h2]
      exact one_ne_zero
    · have h2 : 0 < ‖w‖ := norm_pos_iff.2 h
      have : 0 < D w := by positivity
      exact this.ne'
  have hn : ContDiff ℝ ∞ fun w : ℂ => ‖w‖ ^ 2 := contDiff_norm_sq ℝ
  have hDs : ContDiff ℝ ∞ D := (hn.pow 2).add (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul hn).div_const _)))
  let α : ℂ [⋀^Fin 2]→L[ℝ] ℝ := planeForm.toFun 0
  refine ⟨fun w => (c' * ρ / 2 * (1 + l ^ 2 / D w)) • α, ?_, fun w hw a b => ?_⟩
  · exact (contDiff_const.mul (contDiff_const.add (contDiff_const.div hDs hD))).smul contDiff_const
  · have h1 : l ^ 2 / D w = l ^ 2 / ‖w‖ ^ 4 := by
      rcases eq_or_ne l 0 with h | h
      · simp [h]
      · have h2 : Real.smoothTransition (2 - 2 * ‖w‖ ^ 2 / |l|) = 0 := by
          refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
          rw [le_div_iff₀ (abs_pos.2 h)]
          exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_left (norm_nonneg w)).1 hw) zero_le_two
        have h3 : D w = ‖w‖ ^ 4 := by
          simp only [D, h2]
          ring
        rw [h3]
    have h2 : α ![a, b] = (conj a * b).im := (planeForm_apply 0 a b).trans (by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring)
    rw [ContinuousAlternatingMap.smul_apply, h2, h1, smul_eq_mul]

/-- The area of two tangent vectors of a curve in a fibre. -/
private theorem im_add_im (ρ l : ℝ) (w a b : ℂ) :
    (conj (slopeCoordinate ρ⁻¹ ((1 - l / w ^ 2) / 2 * a)) *
        slopeCoordinate ρ⁻¹ ((1 - l / w ^ 2) / 2 * b)).im +
      (conj (slopeCoordinate ρ⁻¹ (Complex.I * ((1 + l / w ^ 2) / 2 * a))) *
        slopeCoordinate ρ⁻¹ (Complex.I * ((1 + l / w ^ 2) / 2 * b))).im =
      ρ / 2 * (1 + l ^ 2 / ‖w‖ ^ 4) * (conj a * b).im := by
  have h1 (k : ℂ) : (conj (k * a) * (k * b)).im = Complex.normSq k * (conj a * b).im := by
    rw [map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
  have h2 : Complex.normSq (l / w ^ 2) = l ^ 2 / ‖w‖ ^ 4 := by
    simp [Complex.normSq_eq_norm_sq, ← pow_mul]
  rw [im_conj_slopeCoordinate, im_conj_slopeCoordinate, ← mul_assoc Complex.I,
    ← mul_assoc Complex.I, h1, h1, ← h2]
  generalize (l / w ^ 2 : ℂ) = z
  simp only [Complex.normSq_apply]
  simp
  ring

/-- The area form of a curve in a fibre, in the coordinate. -/
private theorem pullbackTwoForm_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → modelSpace} {f : S → ℂ}
    {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace} (hσ : IsProductForm c c' σ)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) (hf0 : ∀ p, fibreLevel ρ = 0 ∨ f p ≠ 0)
    (hu : ∀ p, (u p).1 = fibrePoint x ρ (f p)) {τ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ} {p : S}
    (hτ : ∀ a b, τ (f p) ![a, b] =
      c' * ρ / 2 * (1 + fibreLevel ρ ^ 2 / ‖f p‖ ^ 4) * (conj a * b).im) :
    pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u σ.toFun p =
      pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) f τ p := by
  obtain ⟨-, h1⟩ := mfderiv_of_eq_fibrePoint hf hf0 hu
  ext v
  have h2 {V : Type} (g : EuclideanSpace ℝ (Fin 2) → V) :
      (fun i => g (v i)) = ![g (v 0), g (v 1)] := funext fun i => by fin_cases i <;> rfl
  have h3 := hσ.2.2 (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (v 0))
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (v 1))
  have h4 := hτ (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p (v 0)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p (v 1))
  refine (congrArg (σ.toFun (u p)) (h2 _)).trans (h3.trans (Eq.trans ?_
    ((congrArg (τ (f p)) (h2 _)).trans h4).symm))
  have h5 := h1 p (v 0)
  have h6 := h1 p (v 1)
  dsimp only at h5 h6
  rw [h5, h6]
  simp only [Matrix.cons_val]
  rw [map_zero, zero_mul, Complex.zero_im, zero_div, mul_zero, zero_add]
  exact (congrArg (c' * ·) (im_add_im ρ _ (f p) _ _)).trans (by ring)

/-- The area of a curve in a fibre is not too large. -/
private theorem integral_fibreForm_le (hc : 0 < c') (hρ : 0 < ρ) {τ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ w : ℂ, √|fibreLevel ρ| ≤ ‖w‖ → ∀ a b, τ w ![a, b] =
      c' * ρ / 2 * (1 + fibreLevel ρ ^ 2 / ‖w‖ ^ 4) * (conj a * b).im) {δ : ℝ}
    (hδ : ∀ w : ℂ, √|fibreLevel ρ| ≤ ‖w‖ → fibreLevel ρ ^ 2 / ‖w‖ ^ 4 ≤ δ) :
    ∫ w in {w : ℂ | ‖w‖ ∈ Icc √|fibreLevel ρ| (2 + ρ⁻¹)}, τ w ![1, Complex.I] ≤
      c' * ρ / 2 * (1 + δ) * (Real.pi * ((2 + ρ⁻¹) ^ 2 - |fibreLevel ρ|)) := by
  set r := √|fibreLevel ρ| with hr
  have hrR : r < 2 + ρ⁻¹ := sqrt_abs_fibreLevel_lt hρ
  have hK : IsCompact {w : ℂ | ‖w‖ ∈ Icc r (2 + ρ⁻¹)} :=
    (isCompact_closedBall 0 (2 + ρ⁻¹)).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
      fun w hw => mem_closedBall_zero_iff.2 hw.2
  have h1 : volume.real {w : ℂ | ‖w‖ ∈ Icc r (2 + ρ⁻¹)} =
      Real.pi * ((2 + ρ⁻¹) ^ 2 - |fibreLevel ρ|) := by
    have h1 := integral_ring_moment (Real.sqrt_nonneg _) hrR.le 0 0
    rw [if_pos rfl] at h1
    simp only [pow_zero, mul_one, setIntegral_const, Complex.real_smul] at h1
    rw [← Complex.ofReal_inj, h1, ← Real.sq_sqrt (abs_nonneg (fibreLevel ρ))]
    simp
  have hi : IntegrableOn (fun w => τ w ![1, Complex.I]) {w : ℂ | ‖w‖ ∈ Icc r (2 + ρ⁻¹)} :=
    ((continuous_eval_const _).comp hτ.continuous).continuousOn.integrableOn_compact hK
  have h2 := setIntegral_mono_on (μ := volume) (f := fun w => τ w ![1, Complex.I])
    (g := fun _ => c' * ρ / 2 * (1 + δ)) (s := {w : ℂ | ‖w‖ ∈ Icc r (2 + ρ⁻¹)}) ?_ ?_
      hK.measurableSet fun w hw => ?_
  · refine h2.trans_eq ?_
    rw [setIntegral_const, h1, smul_eq_mul, mul_comm]
  · exact hi
  · exact continuousOn_const.integrableOn_compact hK
  · have h2 : (conj 1 * Complex.I : ℂ).im = 1 := by simp
    rw [hτ' w hw.1, h2, mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (hδ w hw.1) 1) (by positivity)

variable {t : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace}

/-- **The number of sheets** of a holomorphic curve in a fibre. -/
private theorem exists_sheets (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t)
    (hσ : IsProductForm c c' σ) (hρ : modelSlope t x = ρ) {τ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ w : ℂ, √|fibreLevel ρ| ≤ ‖w‖ → ∀ a b, τ w ![a, b] =
      c' * ρ / 2 * (1 + fibreLevel ρ ^ 2 / ‖w‖ ^ 4) * (conj a * b).im)
    {u : BareMap (range modelBrane)} (hu : u.IsHolomorphic fun _ => modelStructure t)
    (hux : ∀ p, u.toFun p ∈ modelPiece x ρ) :
    ∃ f : u.carrier → ℂ, IsHolomorphicFunction f ∧ (∀ p, (u.toFun p).1 = fibrePoint x ρ (f p)) ∧
      ∃ d : ℕ, area u σ =
          d * ∫ w in {w : ℂ | ‖w‖ ∈ Icc √|fibreLevel ρ| (2 + ρ⁻¹)}, τ w ![1, Complex.I] ∧
        (Function.Injective f → d ≤ 1) ∧ (d = 1 → Function.Injective f ∧
          range f = {w | ‖w‖ ∈ Icc √|fibreLevel ρ| (2 + ρ⁻¹)} ∧
            ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p)) := by
  subst hρ
  have h0 := modelSlope_pos t x
  have hx' := fibreLevel_of_mem ht hx
  have hf := isHolomorphicFunction_fibreCoord hx'.1 hu fun p => (hux p).1
  set ρ := modelSlope t x
  set f : u.carrier → ℂ := fun p => fibreCoord ρ (u.toFun p).1
  have h1 (p) : ‖f p‖ ∈ Icc √|fibreLevel ρ| (2 + ρ⁻¹) ∧ (u.toFun p).1 = fibrePoint x ρ (f p) := by
    obtain ⟨w, hw, h⟩ := (mem_modelPiece_iff_exists h0).1 (hux p)
    have h2 : f p = w := by
      simp only [f, h, fibreCoord_fibrePoint h0.ne']
    exact h2 ▸ ⟨hw, h⟩
  have h2 (p) (h : 0 < √|fibreLevel ρ|) : f p ≠ 0 := norm_pos_iff.1 (h.trans_le (h1 p).1.1)
  obtain ⟨d, hd, -, hd1, hd2⟩ := exists_degree hf (Real.sqrt_nonneg _) (sqrt_abs_fibreLevel_lt h0)
    (fun p hp => (mem_range_modelBrane_iff h0 hx' (h1 p).1.1 (h1 p).2).1 (u.mapsTo_boundary hp)) h2
    fun p => by
      obtain ⟨q, hq, h⟩ := u.isBare p
      exact ⟨q, hq, fun h' => h (Subtype.ext (by rw [(h1 q).2, (h1 p).2, h']))⟩
  refine ⟨f, hf, fun p => (h1 p).2, d, Eq.trans ?_ (hd τ hτ), hd1, hd2⟩
  exact congrArg (integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)) (funext fun p =>
    pullbackTwoForm_eq hσ hf.1 (fun p => or_iff_not_imp_left.2 fun h =>
      h2 p (Real.sqrt_pos.2 (abs_pos.2 h))) (fun p => (h1 p).2) (hτ' _ (h1 p).1.1))

/-- The coordinate of a tangent vector of a curve in a fibre. -/
private theorem fibreCoord_velocity (hρ : ρ ≠ 0) (l w η : ℂ) :
    fibreCoord ρ ![0, slopeCoordinate ρ⁻¹ ((1 - l / w ^ 2) / 2 * η),
      slopeCoordinate ρ⁻¹ (Complex.I * ((1 + l / w ^ 2) / 2 * η))] = η := by
  simp [fibreCoord, slopeCoordinate_slopeCoordinate_inv hρ]
  linear_combination -((1 + l / w ^ 2) / 2 * η) * Complex.I_sq

/-- **The simple curve** in a fibre. -/
private theorem exists_curve (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t)
    (hρ : modelSlope t x = ρ) : ∃ (v : BareMap (range modelBrane)) (f : v.carrier → ℂ),
      v.IsHolomorphic (fun _ => modelStructure t) ∧ IsClean (Fin 3 → ℂ) v ∧
        range v.toFun = modelPiece x ρ ∧ v ∈ BareMap.reduced (range modelBrane) ∧
        Nonempty v.carrier ∧ IsHolomorphicFunction f ∧ Function.Injective f ∧
        range f = {w | ‖w‖ ∈ Icc √|fibreLevel ρ| (2 + ρ⁻¹)} ∧
        (∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p)) ∧
        ∀ p, (v.toFun p).1 = fibrePoint x ρ (f p) := by
  have h0 : 0 < ρ := hρ ▸ modelSlope_pos t x
  have hx' := hρ ▸ fibreLevel_of_mem ht hx
  have hr := sqrt_abs_fibreLevel_lt h0
  obtain ⟨S, _, _, _, f, hS, hf, hf1, hf2, hf3, hfb, -⟩ :=
    exists_ringSurface (Real.sqrt_nonneg _) hr
  have hfr (p) : ‖f p‖ ∈ Icc √|fibreLevel ρ| (2 + ρ⁻¹) := hf2.le ⟨p, rfl⟩
  have hf0 (p) : fibreLevel ρ = 0 ∨ f p ≠ 0 := or_iff_not_imp_left.2 fun h =>
    norm_pos_iff.1 ((Real.sqrt_pos.2 (abs_pos.2 h)).trans_le (hfr p).1)
  let u (p : S) : modelSpace := ⟨fibrePoint x ρ (f p), Complex.ofReal_ne_zero.2 hx'.1.ne'⟩
  have huf (p) : fibreCoord ρ (u p).1 = f p := fibreCoord_fibrePoint h0.ne' _
  obtain ⟨hu, hu'⟩ := mfderiv_of_eq_fibrePoint hf.1 hf0 (u := u) (x := x) fun p => rfl
  have hu1 : Function.Injective u := fun p q h => hf1 (by rw [← huf, h, huf])
  have hne (p) : ∃ q ∈ connectedComponent p, f q ≠ f p :=
    exists_ne_of_partialDeriv_ne_zero fun h => by
      have h1 : EuclideanSpace.single 1 (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) :=
        hf3 p (h.trans (map_zero _).symm)
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  let v : BareMap (range modelBrane) :=
    { carrier := S
      toFun := u
      continuous_toFun := hu.continuous
      mapsTo_boundary := fun p hp =>
        (mem_range_modelBrane_iff h0 hx' (hfr p).1 rfl).2 ((hfb p).1 hp)
      isBare := fun p => by
        obtain ⟨q, hq, h⟩ := hne p
        exact ⟨q, hq, fun h' => h (by rw [← huf, h', huf])⟩ }
  refine ⟨v, f, ⟨hu, fun p => mfderiv_eq_modelStructure hx'.1 hρ hf hf0 (fun p => rfl) p⟩,
    ⟨hu, hu1, fun p => ?_, fun p hp h => ?_⟩, ?_,
      fun p => hf.exists_mem_boundary (hne p), ?_, hf, hf1, hf2, hf3, fun p => rfl⟩
  · have h1 (a : EuclideanSpace ℝ (Fin 2)) :
        fibreCoord ρ (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p a) =
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p a : ℂ) := by
      rw [hu' p a]
      exact fibreCoord_velocity h0.ne' _ _ _
    exact fun a b h => hf3 p ((h1 a).symm.trans ((congrArg (fun v : Fin 3 → ℂ => fibreCoord ρ v)
      h).trans (h1 b)))
  · exact (𝓡∂ 2).disjoint_interior_boundary.le_bot
      ⟨hp, (hfb p).2 ((mem_range_modelBrane_iff h0 hx' (hfr p).1 rfl).1 h)⟩
  · ext z
    rw [mem_modelPiece_iff_exists h0]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨f p, hfr p, rfl⟩
    · rintro ⟨w, hw, h⟩
      obtain ⟨p, rfl⟩ := hf2.ge hw
      exact ⟨p, Subtype.ext h.symm⟩
  · obtain ⟨p, -⟩ := hf2.ge (show ‖((2 + ρ⁻¹ : ℝ) : ℂ)‖ ∈ _ by
      rw [Complex.norm_of_nonneg (by positivity)]
      exact right_mem_Icc.2 hr.le)
    exact ⟨p⟩

/-- The area of a curve with one sheet is less than `2 * √2`. -/
private theorem integral_lt (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t)
    (hρ : modelSlope t x = ρ) {τ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτ' : ∀ w : ℂ, √|fibreLevel ρ| ≤ ‖w‖ → ∀ a b, τ w ![a, b] =
      √2 / (4 * Real.pi) * ρ / 2 * (1 + fibreLevel ρ ^ 2 / ‖w‖ ^ 4) * (conj a * b).im) :
    ∫ w in {w : ℂ | ‖w‖ ∈ Icc √|fibreLevel ρ| (2 + ρ⁻¹)}, τ w ![1, Complex.I] < 2 * √2 := by
  have h0 : 0 < ρ := hρ ▸ modelSlope_pos t x
  have hs : 0 < √2 := by positivity
  have h1 (w : ℂ) (hw : √|fibreLevel ρ| ≤ ‖w‖) : fibreLevel ρ ^ 2 / ‖w‖ ^ 4 ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    rw [← sq_abs, pow_mul ‖w‖ 2 2]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Real.sqrt_le_left (norm_nonneg w)).1 hw) 2
  have h2 := integral_fibreForm_le (by positivity) h0 hτ hτ' h1
  rcases modelPoints_cases ht hx with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, h, -⟩ <;>
    obtain rfl := hρ.symm.trans h
  · refine h2.trans_lt ?_
    norm_num [fibreLevel]
    field_simp
    norm_num
  · refine h2.trans_lt ?_
    norm_num [fibreLevel]
    field_simp
    norm_num
  · have h3 := integral_fibreForm_le (by positivity) h0 hτ hτ' (δ := 0) fun w _ => by
      norm_num [fibreLevel]
    refine h3.trans_lt ?_
    norm_num [fibreLevel]
    field_simp
    norm_num

/-- **The simple curve of the model**: in each fibre with curves there is one embedded curve of area
`√2`, and it has a sign. -/
theorem exists_modelCurve_piece (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t)
    (hσ : IsProductForm (2 * Real.pi * Real.log 2)⁻¹ (√2 / (4 * Real.pi)) σ) {closes}
    (hcl : IsSpinTest (o := thickeningOrientation modelRegion) closes) :
    ∃ (v : BareMap (range modelBrane)) (δ : ℤˣ), v.IsHolomorphic (fun _ => modelStructure t) ∧
      IsClean (Fin 3 → ℂ) v ∧ HasSignFor (modelStructure t) modelBrane closes v.toFun δ ∧
      range v.toFun = modelPiece x (modelSlope t x) ∧ v ∈ BareMap.reduced (range modelBrane) ∧
      area v σ = √2 ∧ ∀ w : BareMap (range modelBrane),
        w.IsHolomorphic (fun _ => modelStructure t) →
        (∀ p, w.toFun p ∈ modelPiece x (modelSlope t x)) → area w σ = √2 → w.IsIsomorphic v := by
  obtain ⟨v, f, hv, hclean, hr, hred, ⟨p₀⟩, hf, hf1, hf2, hf3, hvf⟩ := exists_curve ht hx rfl
  have hvx (p) : v.toFun p ∈ modelPiece x (modelSlope t x) := hr.le ⟨p, rfl⟩
  have hadm := isAdmissiblePath_model hσ hcl (τ := fun _ => t) contDiff_const
  obtain ⟨Ω, hΩ⟩ := hadm.exists_isRealVolumeForm 0
  obtain ⟨O, hO, hJ, -⟩ := hadm.isSmoothFamily 0
  obtain ⟨δ, hδ⟩ := exists_hasSignFor (isBorderedCurve_of_isHolomorphic hadm.isLagrangianEmbedding
    (hJ 0 (mem_of_mem_nhds hO)) (hadm.isTamed 0) hv hclean.2.2.1) hcl (hΩ.isRealVolume hv.1)
    (isRigid_model ht hx hv hclean hvx)
  obtain ⟨τ, hτ, hτ'⟩ := exists_fibreForm (modelSlope t x) (√2 / (4 * Real.pi))
  have h0 := modelSlope_pos t x
  have hs : 0 < √2 := by positivity
  obtain ⟨n, hn, -⟩ := exists_area_eq_mul hσ hv fun p => ⟨x, hx, hvx p⟩
  obtain ⟨g, hg, hvg, d, hd, hd1, -⟩ := exists_sheets ht hx hσ rfl hτ hτ' hv hvx
  obtain rfl : g = f := funext fun p => by
    rw [← fibreCoord_fibrePoint h0.ne' (g p), ← hvg, hvf, fibreCoord_fibrePoint h0.ne']
  have hA := integral_lt ht hx rfl hτ hτ'
  have hpos := area_pos_model hσ hv p₀
  have hd' : d = 1 := (hd1 hf1).antisymm (Nat.one_le_iff_ne_zero.2 fun h => by simp [hd, h] at hpos)
  rw [hd', Nat.cast_one, one_mul] at hd
  rw [← hd] at hA
  have hn' : n = 1 := by
    rw [hn] at hA hpos
    refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hpos)
    have h1 := lt_of_mul_lt_mul_right hA hs.le
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h1)
  rw [hn', Nat.cast_one, one_mul] at hn
  refine ⟨v, δ, hv, hclean, hδ, hr, hred, hn, fun w hw hwx hwa => ?_⟩
  obtain ⟨g, hg, hwg, k, hk, -, hk1⟩ := exists_sheets ht hx hσ rfl hτ hτ' hw hwx
  rw [← hd, hn, hwa] at hk
  have hk' : k = 1 := by
    have h1 := mul_right_cancel₀ hs.ne' (hk.symm.trans (one_mul _).symm)
    exact_mod_cast h1
  obtain ⟨hg1, hg2, hg3⟩ := hk1 hk'
  obtain ⟨e, he, hge⟩ := exists_biholomorphism hg hf hg1 hf1 hg3 hf3 (hg2.trans hf2.symm)
  exact ⟨e, he, funext fun p => Subtype.ext (by
    rw [Function.comp_apply, hvf, hwg, ← hge, Function.comp_apply])⟩

end BareCurves
