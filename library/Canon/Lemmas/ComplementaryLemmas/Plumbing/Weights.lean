import Canon.Lemmas.ComplementaryLemmas.Plumbing.FourSpin
import Canon.Lemmas.ComplementaryLemmas.Plumbing.Growth
import Canon.Lemmas.ComplementaryLemmas.Polarisation

/-!
# Duality determines the conformal weights

If the four-spin function of the Ising model satisfies duality for some conformal weights, then the
weights of the labels `ψ` and `1` differ by `1 / 2` up to an integer: the blocks are multiplied by
`e ^ (2 π i h)` when the modulus turns around zero.
-/

open CFT CFT.Phi3Diagram Set Filter
open scoped Manifold Topology ComplexConjugate Real

noncomputable section

namespace ComplementaryLemmas.Plumbing

open FourPointDiagram

/-! ### Relations between multivalued functions -/

/-- A relation between functions with exponents at `0` stays true when the variable turns around
`0`. -/
theorem exists_sum_exp_mul_eq_zero {I : Type*} [Fintype I] {c : I → ℂ} {g : I → ℂ → ℂ}
    (hg : ∀ i, AnalyticAt ℂ (g i) 0) {r : ℝ} (hr : 0 < r)
    (h : ∀ w : ℂ, w.im < 0 → ‖w‖ < r → ∑ i, Complex.exp (c i * Complex.log w) * g i w = 0) :
    ∃ s > 0, ∀ w : ℂ, w.im < 0 → ‖w‖ < s → ∑ i, Complex.exp (c i * (2 * π * Complex.I)) *
      (Complex.exp (c i * Complex.log w) * g i w) = 0 := by
  obtain ⟨s, hs, hgs⟩ : ∃ s > 0, ∀ w, ‖w‖ < s → ∀ i, AnalyticAt ℂ (g i) w := by
    obtain ⟨s, hs, h⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_all.2 fun i => (hg i).eventually_analyticAt)
    exact ⟨s, hs, fun w hw => h w (mem_ball_zero_iff.2 hw)⟩
  let R := Real.log (min r s)
  let H : Set ℂ := {T | T.re < R}
  let Θ (T : ℂ) : ℂ := ∑ i, Complex.exp (c i * T) * g i (Complex.exp T)
  have hH {T : ℂ} : T ∈ H ↔ ‖Complex.exp T‖ < min r s := by
    rw [Complex.norm_exp, ← Real.lt_log_iff_exp_lt (lt_min hr hs)]
    rfl
  have hΘ : AnalyticOnNhd ℂ Θ H := fun T hT => by
    have h1 := (hH.1 hT).trans_le (min_le_right r s)
    exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_const.mul analyticAt_id).cexp.mul
      ((hgs _ h1 i).fun_comp analyticAt_cexp)
  have h0 : EqOn Θ 0 H := by
    have hU : IsOpen {T : ℂ | T.re < R ∧ -π < T.im ∧ T.im < 0} :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have h1 : (⟨R - 1, -1⟩ : ℂ) ∈ {T : ℂ | T.re < R ∧ -π < T.im ∧ T.im < 0} :=
      ⟨sub_one_lt R, neg_lt_neg (one_lt_two.trans_le Real.two_le_pi), neg_one_lt_zero⟩
    refine hΘ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_lt R).isPreconnected h1.1 ?_
    filter_upwards [hU.mem_nhds h1] with T hT
    have h2 := h (Complex.exp T) (by
      rw [Complex.exp_im]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt hT.2.2 hT.2.1))
      ((hH.1 hT.1).trans_le (min_le_left r s))
    rwa [Complex.log_exp hT.2.1 (hT.2.2.le.trans Real.pi_pos.le)] at h2
  refine ⟨min r s, lt_min hr hs, fun w hw hws => ?_⟩
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have h1 := h0 (x := Complex.log w + 2 * π * Complex.I) (hH.2 (by
    rwa [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_log hw0]))
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
  rw [mul_add, Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
    Complex.exp_log hw0]
  ring

/-! ### Holomorphic functions on the family -/

/-- The parameter is an open embedding of the base of the family in the plane. -/
theorem isOpenEmbedding_parameter :
    Topology.IsOpenEmbedding fun b : fourPoints.base => b.1 0 :=
  (Homeomorph.funUnique (Fin 1) ℂ).isOpenEmbedding.comp upperHalf.isOpenEmbedding'

/-- A function on the family as a function on the plane. -/
def onPlane (F : fourPoints.base → ℂ) : ℂ → ℂ :=
  Function.extend (fun b : fourPoints.base => b.1 0) F 0

/-- The values of this function. -/
theorem onPlane_apply (F : fourPoints.base → ℂ) (b : fourPoints.base) : onPlane F (b.1 0) = F b :=
  isOpenEmbedding_parameter.injective.extend_apply F 0 b

/-- A holomorphic function on the family is holomorphic on the upper half plane. -/
theorem differentiableOn_onPlane {F : fourPoints.base → ℂ}
    (hF : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) F) :
    DifferentiableOn ℂ (onPlane F) {x | 0 < x.im} := by
  intro x hx
  let b : upperHalf := ⟨fun _ => x, hx⟩
  have h0 : (fun v : Fin 1 → ℂ => onPlane F (v 0)) ∘ (Subtype.val : upperHalf → _) = F :=
    funext (onPlane_apply F)
  have h1 : MDifferentiableAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) (fun v : Fin 1 → ℂ => onPlane F (v 0)) b.1 :=
    (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val _ b).2 (by
      rw [h0]
      exact hF b)
  exact (h1.differentiableAt.comp (f := fun (x : ℂ) (_ : Fin 1) => x) x
    (differentiableAt_pi.2 fun _ => differentiableAt_id)).differentiableWithinAt

/-- **Polarisation** on the family. -/
theorem sum_mul_conj_eq_of_mdifferentiable {I J : Type*} [Fintype I] [Fintype J]
    {f g : I → fourPoints.base → ℂ} {f' g' : J → fourPoints.base → ℂ}
    (hf : ∀ i, MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) (f i))
    (hg : ∀ i, MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) (g i))
    (hf' : ∀ j, MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) (f' j))
    (hg' : ∀ j, MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) (g' j))
    (h : ∀ b, ∑ i, f i b * conj (g i b) = ∑ j, f' j b * conj (g' j b)) (b b' : fourPoints.base) :
    ∑ i, f i b * conj (g i b') = ∑ j, f' j b * conj (g' j b') := by
  have h1 := sum_mul_conj_eq (isOpen_lt continuous_const Complex.continuous_im)
    (convex_halfSpace_im_gt 0).isPreconnected (fun i => differentiableOn_onPlane (hf i))
    (fun i => differentiableOn_onPlane (hg i)) (fun j => differentiableOn_onPlane (hf' j))
    (fun j => differentiableOn_onPlane (hg' j)) (fun x hx => ?_) (im_pos b) (im_pos b')
  · simpa only [onPlane_apply] using h1
  · have h2 := h ⟨fun _ => x, hx⟩
    simp only [← onPlane_apply] at h2
    exact h2

/-- A holomorphic function on the family that vanishes where the modulus is small vanishes. -/
theorem eq_zero_of_norm_modulus_lt {Γ : Phi3Diagram 0 4} (a : Fin Γ.vertices × Fin 3) (k : Fin 3)
    (d : Fin 2) {E : fourPoints.base → ℂ} (hE : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) E) {r : ℝ}
    (hr : 0 < r) (h : ∀ b, ‖modulus a k d b‖ < r → E b = 0) : E = 0 := by
  obtain ⟨b, -, hb⟩ := exists_norm_modulus_lt a k d hr
  have h1 : ∀ᶠ b' in 𝓝 b, onPlane E (b'.1 0) = 0 := by
    filter_upwards [(isOpen_lt (continuous_const.mul (continuous_ratio k d)).norm
      continuous_const).mem_nhds hb] with b' hb'
    rw [onPlane_apply]
    exact h b' hb'
  have h2 : ∀ᶠ x in 𝓝 (b.1 0), onPlane E x = 0 := by
    rw [← isOpenEmbedding_parameter.map_nhds_eq]
    exact h1
  have h3 := ((differentiableOn_onPlane hE).analyticOnNhd (isOpen_lt continuous_const
    Complex.continuous_im)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (im_pos b) h2
  exact funext fun b => (onPlane_apply E b).symm.trans (h3 (im_pos b))

/-! ### The exponents of the blocks -/

/-- The parameter with a given modulus. -/
theorem exists_modulus_eq {w : ℂ} (hw : w.im < 0) : ∃ b, crossedModulus b = w := by
  have h : 0 < ((9 : ℝ) * w⁻¹).im := by
    rw [Complex.im_ofReal_mul, Complex.inv_im]
    exact mul_pos (by norm_num) (div_pos (neg_pos.2 hw) (Complex.normSq_pos.2 fun h => by
      simp [h] at hw))
  refine ⟨⟨fun _ => (9 : ℝ) * w⁻¹, h⟩, ?_⟩
  show (3 * 3 : ℂ) * ((9 : ℝ) * w⁻¹)⁻¹ = w
  rw [mul_inv, inv_inv]
  push_cast
  ring

/-- The modulus lies in the lower half plane. -/
theorem im_crossedModulus_neg (b : fourPoints.base) : (crossedModulus b).im < 0 := by
  have h : crossedModulus b = (9 : ℝ) * (b.1 0)⁻¹ := by
    show (3 * 3 : ℂ) * (b.1 0)⁻¹ = _
    norm_num
  rw [h, Complex.im_ofReal_mul, Complex.inv_im]
  exact mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos (neg_neg_of_pos (im_pos b))
    (Complex.normSq_pos.2 (ne_of_im_pos (im_pos b)).1))

/-- **The exponents of two families of functions agree.** If a function `B` is a combination of
independent functions `F i` and all of them expand with exponents at the degeneration, then the
exponent of `B` is one of those of the `F i`, up to an integer. -/
theorem exists_exp_eq {I : Type*} [Fintype I] {F : I → fourPoints.base → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) (F i)) (hI : LinearIndependent ℂ F)
    {B : fourPoints.base → ℂ} (hB : B ≠ 0) (hBF : B ∈ Submodule.span ℂ (range F))
    {c : I → ℂ} {g : I → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) 0) {β : ℂ} {p : ℂ → ℂ}
    (hp : AnalyticAt ℂ p 0) {r : ℝ} (hr : 0 < r)
    (hFg : ∀ i b, ‖crossedModulus b‖ < r →
      F i b = Complex.exp (c i * Complex.log (crossedModulus b)) * g i (crossedModulus b))
    (hBp : ∀ b, ‖crossedModulus b‖ < r →
      B b = Complex.exp (β * Complex.log (crossedModulus b)) * p (crossedModulus b)) :
    ∃ i, Complex.exp (c i * (2 * π * Complex.I)) = Complex.exp (β * (2 * π * Complex.I)) := by
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hBF
  have hmb (b : fourPoints.base) : B b = ∑ i, m i * F i b := by
    rw [← hm, Finset.sum_apply]
    rfl
  obtain ⟨s, hs, h⟩ := exists_sum_exp_mul_eq_zero (I := Option I)
    (c := fun i => i.elim β c) (g := fun i => i.elim p fun i w => -m i * g i w)
    (Option.rec hp fun i => analyticAt_const.mul (hg i)) hr (fun w hw hwr => by
      obtain ⟨b, rfl⟩ := exists_modulus_eq hw
      have h1 := hmb b
      rw [hBp b hwr] at h1
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, h1,
        ← Finset.sum_add_distrib, hFg _ b hwr]
      exact Finset.sum_eq_zero fun i _ => by ring)
  by_contra! hne
  refine hB ?_
  have h0 : ∑ i, (m i * (Complex.exp (c i * (2 * π * Complex.I)) -
      Complex.exp (β * (2 * π * Complex.I)))) • F i = 0 := by
    refine eq_zero_of_norm_modulus_lt (Γ := crossedDiagram) ((0, 2) : Fin 2 × Fin 3) 2 0 ?_
      (lt_min hr hs) fun b hb => ?_
    · exact Finset.sum_induction _ (MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ))
        (fun _ _ => MDifferentiable.add) mdifferentiable_const fun i _ => (hF i).const_smul _
    · have h1 := h _ (im_crossedModulus_neg b) (hb.trans_le (min_le_right r s))
      have hbr := hb.trans_le (min_le_left r s)
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, ← hBp b hbr, hmb b,
        Finset.mul_sum, ← Finset.sum_add_distrib] at h1
      rw [Finset.sum_apply, ← neg_eq_zero, ← h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, hFg i b hbr]
      ring
  have h1 := Fintype.linearIndependent_iff.1 hI _ h0
  rw [← hm]
  exact Finset.sum_eq_zero fun i _ => by
    rw [(mul_eq_zero.1 (h1 i)).resolve_right (sub_ne_zero.2 (hne i)), zero_smul]

/-- The weights of one side of the four-spin function. -/
theorem exists_weight_sub_eq_of_hasExpansion {h : Fin 3 → ℂ} {I : Type*} [Fintype I]
    (e : I ≃ crossedDiagram.Labelling couplings id fun _ => 1) {F F' : I → fourPoints.base → ℂ}
    (hF : ∀ i, MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) (F i))
    (hF' : ∀ i, MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) (F' i))
    (hA : ∀ b : fourPoints.base, (fourSpin (b.1 0) : ℂ) = ∑ i, F i b * conj (F' i b))
    (hE : crossedDiagram.HasExpansion h e (region 2 0)
      (fun b => onPropagator crossedDiagram (Complex.log (crossedModulus b))) F) :
    ∃ n : ℤ, h 2 - h 0 = 1 / 2 + n := by
  have hΓ := isChannel_crossedDiagram
  obtain ⟨α, g, r, hr, hg⟩ := hΓ.1.exists_eq_exp_mul hE
  obtain ⟨β, p, s, hs, hp⟩ := hΓ.1.exists_eq_exp_mul (hΓ.hasExpansion_spinBlock hΓ.isPlumbedOver)
  have hm := mdifferentiable_spinBlock 2
  have hL := linearIndependent_spinBlock 2
  have hP := mem_span_of_sum_mul_conj_eq hL (sum_mul_conj_eq_of_mdifferentiable hm hm hF hF'
    fun b => (fourSpin_eq_sum 2 b).symm.trans (hA b))
  have hI : LinearIndependent ℂ F := by
    have h1 : Fintype.card I = Fintype.card (Fin 2) :=
      Fintype.card_congr (e.trans (Equiv.ofBijective _ (bijective_labelling crossedDiagram)).symm)
    have := FiniteDimensional.span_of_finite ℂ (finite_range F)
    rw [linearIndependent_iff_card_le_finrank_span, h1, ← finrank_span_eq_card hL]
    exact Submodule.finrank_mono (Submodule.span_le.2 (range_subset_iff.2 hP))
  have key (j : Fin 2) : ∃ (l : Fin 2) (n : ℤ), α + h (FourPointDiagram.inner l) =
      β + ![0, 1 / 2] j + n := by
    obtain ⟨i, hi⟩ := exists_exp_eq hF hI (hL.ne_zero j) (hP j)
      (fun i => (hg i).1) (hp j).1 (lt_min hr hs)
      (fun i b hb => (hg i).2 b (hb.trans_le (min_le_left r s)))
      fun b hb => (hp j).2 b (hb.trans_le (min_le_right r s))
    obtain ⟨l, hl⟩ := (bijective_labelling crossedDiagram).2 (e i)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hi
    rw [← add_mul, ← hl, (hΓ.1.label_eq l).1, (hΓ.1.label_eq l).2, (hΓ.1.label_eq j).1,
      (hΓ.1.label_eq j).2, add_self_div_two, add_self_div_two] at hn
    refine ⟨l, n, (mul_right_cancel₀ Complex.two_pi_I_ne_zero hn).trans ?_⟩
    fin_cases j <;> rfl
  obtain ⟨l, n, h0⟩ := key 0
  obtain ⟨l', n', h1⟩ := key 1
  have h2 : h (FourPointDiagram.inner l') - h (FourPointDiagram.inner l) =
      1 / 2 + ((n' - n : ℤ) : ℂ) := by
    push_cast
    simp only [Matrix.cons_val] at h0 h1
    linear_combination h1 - h0
  have h3 (m : ℤ) : (0 : ℂ) ≠ 1 / 2 + m := fun h => by
    have h4 : ((2 * m + 1 : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination -2 * h
    have h5 := Int.cast_eq_zero.1 h4
    omega
  fin_cases l <;> fin_cases l'
  · exact absurd ((sub_self _).symm.trans h2) (h3 _)
  · exact ⟨_, h2⟩
  · refine ⟨n - n' - 1, ?_⟩
    have h4 : h 0 - h 2 = 1 / 2 + ((n' - n : ℤ) : ℂ) := h2
    push_cast at h4 ⊢
    linear_combination -h4
  · exact absurd ((sub_self _).symm.trans h2) (h3 _)

/-- **Duality determines the conformal weights** of `ψ` on both sides, up to an integer. -/
theorem exists_weight_sub_eq {h h' : Fin 3 → ℂ} {V : Submodule ℂ (fourPoints.base → ℂ)}
    (H : SatisfiesDuality couplings id h h' (fun _ => 1) fourPoints
      (fun b => fourSpin (b.1 0)) V) :
    (∃ n : ℤ, h 2 - h 0 = 1 / 2 + n) ∧ ∃ n : ℤ, h' 2 - h' 0 = 1 / 2 + n := by
  obtain ⟨I, _, e, F, F', hF, hF', hA, -, -, hE, hE'⟩ :=
    (H crossedDiagram).2 _ _ isChannel_crossedDiagram.isPlumbedOver
  refine ⟨exists_weight_sub_eq_of_hasExpansion e hF hF' hA hE,
    exists_weight_sub_eq_of_hasExpansion e hF' hF (fun b => ?_) hE'⟩
  rw [← Complex.conj_ofReal, show (fourSpin (b.1 0) : ℂ) = _ from hA b, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_conj, mul_comm]

end ComplementaryLemmas.Plumbing
