/-
A nontrivial class on a surface bundle over the circle that does not fibre.
-/
import Canon.Lemmas.CircleFibration.CoverCohomology
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# A class that does not fibre on a surface bundle

Let `ζ : N → ℂ` be a continuous function that avoids `0` and `1`, and let `g : N → S¹` be its
direction `ζ / |ζ|`.  On the infinite cyclic covering of `N` that unwraps `g` the function `ζ`
has a continuous logarithm `L`, which avoids the points `2πki`.  If `N` contains a loop that `ζ`
carries onto a small round circle about `1`, this loop lifts to the covering in infinitely many
ways, and the direction of `L - 2πki` winds once around the `k`-th lift and not at all around the
others.  So the first cohomology of the covering has infinite rank, and the class of `g` does not
fibre over the circle: the infinite cyclic covering of a fibred class is the product of the line
and a compact surface.

The example is the product of the circle and the pair of pants, with `ζ` the position in the
pair of pants seen from the centre of one hole: the class of the projection to the circle fibres,
and the class that counts the turns around that hole does not, although it is not trivial.

## Main results

* `Circle.degree_direction_log_add`: the winding of the logarithm of a small circle about `1`
  around the points `2πmi`.
* `Topology.CircleBundle.not_finite_H1_unwrapped_of_direction`: the infinite cyclic covering of
  the direction of such a function `ζ` has first cohomology of infinite rank.
* `Topology.CircleBundle.not_hasChiMinus_fibre_of_direction`: no fibration with compact
  orientable surfaces as fibres induces the class of the direction of `ζ`.
* `Topology.CircleBundle.exists_direction_circle_prod_pants`: on the product of the circle and
  the pair of pants, a class that is not trivial and that no such fibration induces.
-/

open Bruschlinsky Topology.CircleBundle Real

noncomputable section

namespace Circle

/-- The points `1 + ρ w`, for `w` on the unit circle and `0 < ρ ≤ 1/2`, lie in the slit plane. -/
theorem one_add_mul_mem_slitPlane {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (w : Circle) :
    (1 : ℂ) + ρ * w ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h1 := Complex.abs_re_le_norm (w : ℂ)
  rw [Circle.norm_coe] at h1
  have h2 := neg_abs_le (w : ℂ).re
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith

/-- The logarithm of `1 + ρ w` is continuous in the point `w` of the unit circle. -/
theorem continuous_log_one_add_mul {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    Continuous fun w : Circle => Complex.log (1 + ρ * (w : ℂ)) :=
  Continuous.clog (by fun_prop) (one_add_mul_mem_slitPlane hρ hρ')

/-- **The winding of a lifted small circle.**  For `0 < ρ ≤ 1/2` the logarithm of the circle
`1 + ρ w` about `1` is a small loop about the origin that winds once around it and not at all
around the other points `2πmi` of the kernel of the exponential: the directions of
`log (1 + ρ w) + 2πmi` form a loop of degree `1` for `m = 0` and of degree `0` otherwise. -/
theorem degree_direction_log_add {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (m : ℤ)
    (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) = (Complex.log (1 + ρ * w) + 2 * π * m * Complex.I) /
      ‖Complex.log (1 + ρ * w) + 2 * π * m * Complex.I‖) :
    Circle.degree u = if m = 0 then 1 else 0 := by
  have hcont := continuous_log_one_add_mul hρ hρ'
  have harg1 : ∀ w : Circle, -π < (Complex.log (1 + ρ * (w : ℂ))).im := fun w => by
    rw [Complex.log_im]
    exact Complex.neg_pi_lt_arg _
  have harg2 : ∀ w : Circle, (Complex.log (1 + ρ * (w : ℂ))).im ≤ π := fun w => by
    rw [Complex.log_im]
    exact Complex.arg_le_pi _
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · -- the loop lies in the lower half plane
    rw [if_neg hm.ne]
    refine Circle.degree_eq_zero_of_re_pos u
      ⟨fun w => Complex.log (1 + ρ * (w : ℂ)) + 2 * π * m * Complex.I, by fun_prop⟩
      Complex.I (fun w => ?_) hu
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    have := harg2 w
    simp only [ContinuousMap.coe_mk, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.pi_pos]
  · -- the loop winds once around the origin
    rw [if_pos rfl]
    have hE : ∀ w : Circle, ‖Complex.log (1 + ρ * (w : ℂ)) - ρ * (w : ℂ)‖ ≤ ρ / 2 := fun w => by
      have hz : ‖(ρ : ℂ) * (w : ℂ)‖ = ρ := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      have h1 := Complex.norm_log_one_add_sub_self_le (z := (ρ : ℂ) * (w : ℂ))
        (by rw [hz]; linarith)
      rw [hz] at h1
      have h2 : (1 - ρ)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      have h3 : ρ ^ 2 * (1 - ρ)⁻¹ / 2 ≤ ρ / 2 := by
        have : ρ ^ 2 * (1 - ρ)⁻¹ ≤ ρ ^ 2 * 2 := by gcongr
        nlinarith
      exact h1.trans h3
    let q : C(Circle, ℂ) :=
      ⟨fun w => Complex.log (1 + ρ * (w : ℂ)) * ((w⁻¹ : Circle) : ℂ), by fun_prop⟩
    have hq : ∀ w : Circle, q w = ρ + (Complex.log (1 + ρ * (w : ℂ)) - ρ * w) *
        ((w⁻¹ : Circle) : ℂ) := fun w => by
      have hw : (w : ℂ) * ((w⁻¹ : Circle) : ℂ) = 1 := by
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      simp only [q, ContinuousMap.coe_mk]
      linear_combination (ρ : ℂ) * hw
    have hre : ∀ w : Circle, 0 < ((1 : ℂ) * q w).re := fun w => by
      have h1 : ‖(Complex.log (1 + ρ * (w : ℂ)) - ρ * w) * ((w⁻¹ : Circle) : ℂ)‖ ≤ ρ / 2 := by
        rw [norm_mul, Circle.norm_coe, mul_one]
        exact hE w
      have h2 := Complex.abs_re_le_norm
        ((Complex.log (1 + ρ * (w : ℂ)) - ρ * w) * ((w⁻¹ : Circle) : ℂ))
      have h3 := neg_abs_le ((Complex.log (1 + ρ * (w : ℂ)) - ρ * w) * ((w⁻¹ : Circle) : ℂ)).re
      rw [one_mul, hq w, Complex.add_re, Complex.ofReal_re]
      linarith
    have hq0 : ∀ w, q w ≠ 0 := fun w hw => by
      have := hre w
      simp [hw] at this
    obtain ⟨v, hv⟩ := Circle.exists_direction q hq0
    have hv0 : Circle.degree v = 0 := Circle.degree_eq_zero_of_re_pos v q 1 hre hv
    have huv : u = ContinuousMap.id Circle * v := by
      ext w
      have hn : ‖q w‖ = ‖Complex.log (1 + ρ * (w : ℂ))‖ := by
        simp only [q, ContinuousMap.coe_mk]
        rw [norm_mul, Circle.norm_coe, mul_one]
      have hw : (w : ℂ) * ((w⁻¹ : Circle) : ℂ) = 1 := by
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      rw [hu, ContinuousMap.mul_apply, ContinuousMap.id_apply, Circle.coe_mul, hv, hn]
      simp only [q, ContinuousMap.coe_mk, Int.cast_zero, mul_zero, zero_mul, add_zero]
      rw [mul_div_assoc', mul_left_comm, hw, mul_one]
    rw [huv, Circle.degree_mul, Circle.degree_id, hv0, add_zero]
  · -- the loop lies in the upper half plane
    rw [if_neg hm.ne']
    refine Circle.degree_eq_zero_of_re_pos u
      ⟨fun w => Complex.log (1 + ρ * (w : ℂ)) + 2 * π * m * Complex.I, by fun_prop⟩
      (-Complex.I) (fun w => ?_) hu
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hm
    have := harg1 w
    simp only [ContinuousMap.coe_mk, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.pi_pos]

end Circle

namespace Topology.CircleBundle

variable {N : Type*} [TopologicalSpace N]

/-- On the unwrapped space of the direction `g = ζ / |ζ|` of a nowhere vanishing function `ζ`,
the function `ζ` has a continuous logarithm: `log |ζ x| + r i` at the point `(x, r)`. -/
theorem exists_log_unwrapped (ζ : C(N, ℂ)) (h0 : ∀ x, ζ x ≠ 0) (g : C(N, Circle))
    (hg : ∀ x, (g x : ℂ) = ζ x / ‖ζ x‖) :
    ∃ L : C(Unwrapped g, ℂ), (∀ p, Complex.exp (L p) = ζ p.1.1) ∧
      ∀ p, L p = (Real.log ‖ζ p.1.1‖ : ℂ) + (p.1.2 : ℂ) * Complex.I := by
  have hc : Continuous fun p : Unwrapped g =>
      (Real.log ‖ζ p.1.1‖ : ℂ) + (p.1.2 : ℂ) * Complex.I := by
    have h1 : Continuous fun p : Unwrapped g => Real.log ‖ζ p.1.1‖ :=
      Continuous.log (by fun_prop) fun p => norm_ne_zero_iff.2 (h0 _)
    fun_prop
  refine ⟨⟨_, hc⟩, fun p => ?_, fun p => rfl⟩
  have hn : (‖ζ p.1.1‖ : ℂ) ≠ 0 := by
    simpa using h0 p.1.1
  have h2 : Complex.exp ((p.1.2 : ℂ) * Complex.I) = ζ p.1.1 / ‖ζ p.1.1‖ := by
    rw [← hg, p.2, Circle.coe_exp]
  simp only [ContinuousMap.coe_mk]
  rw [Complex.exp_add, h2, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 _)),
    mul_div_cancel₀ _ hn]

/-- A loop of `N` that `ζ` carries onto the circle `1 + ρ w` about `1` lifts to the unwrapped
space of the direction of `ζ`, at every height `arg (1 + ρ w) + 2πj`. -/
theorem exists_loop_unwrapped (ζ : C(N, ℂ)) (g : C(N, Circle))
    (hg : ∀ x, (g x : ℂ) = ζ x / ‖ζ x‖) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    (ℓ : C(Circle, N)) (hℓ : ∀ w : Circle, ζ (ℓ w) = 1 + ρ * w) (j : ℤ) :
    ∃ Λ : C(Circle, Unwrapped g),
      ∀ w, (Λ w).1 = (ℓ w, Complex.arg (1 + ρ * (w : ℂ)) + 2 * π * j) := by
  have hmem : ∀ w : Circle,
      g (ℓ w) = Circle.exp (Complex.arg (1 + ρ * (w : ℂ)) + 2 * π * j) := fun w => by
    have hz : (1 : ℂ) + ρ * w ≠ 0 := Complex.slitPlane_ne_zero
      (Circle.one_add_mul_mem_slitPlane hρ hρ' w)
    have hn : (‖(1 : ℂ) + ρ * w‖ : ℂ) ≠ 0 := by simpa using hz
    have h1 := Complex.norm_mul_exp_arg_mul_I ((1 : ℂ) + ρ * w)
    refine Circle.ext ?_
    rw [hg, hℓ, Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add,
      show (2 : ℂ) * π * j * Complex.I = j * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, div_eq_iff hn]
    linear_combination -h1
  have hcont : Continuous fun w : Circle => Complex.arg (1 + ρ * (w : ℂ)) + 2 * π * j := by
    refine Continuous.add (continuous_iff_continuousAt.2 fun w => ?_) continuous_const
    exact ContinuousAt.comp (g := Complex.arg) (f := fun w : Circle => (1 : ℂ) + ρ * (w : ℂ))
      (Complex.continuousAt_arg (Circle.one_add_mul_mem_slitPlane hρ hρ' w))
      (by fun_prop : Continuous fun w : Circle => (1 : ℂ) + ρ * (w : ℂ)).continuousAt
  exact ⟨⟨fun w => ⟨(ℓ w, Complex.arg (1 + ρ * (w : ℂ)) + 2 * π * j), hmem w⟩,
    (ℓ.continuous.prodMk hcont).subtype_mk _⟩, fun w => rfl⟩

/-- **A covering with first cohomology of infinite rank.**  Let `ζ : N → ℂ` avoid `0` and `1`,
let `g` be its direction `ζ / |ζ|`, and let a loop `ℓ` of `N` be carried by `ζ` onto the round
circle of radius `ρ ≤ 1/2` about `1`.  Then the classes of maps to the circle of the infinite
cyclic covering of `N` that unwraps `g` do not form a finitely generated group: the directions
of `log ζ - 2πki`, for `k` an integer, are linearly independent classes. -/
theorem not_finite_H1_unwrapped_of_direction (ζ : C(N, ℂ)) (h0 : ∀ x, ζ x ≠ 0)
    (h1 : ∀ x, ζ x ≠ 1) (g : C(N, Circle)) (hg : ∀ x, (g x : ℂ) = ζ x / ‖ζ x‖) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (ℓ : C(Circle, N)) (hℓ : ∀ w : Circle, ζ (ℓ w) = 1 + ρ * w) :
    ¬ Module.Finite ℤ (H1 (Unwrapped g)) := by
  intro hfin
  obtain ⟨L, hexp, hL⟩ := exists_log_unwrapped ζ h0 g hg
  -- the directions of `L - 2πki`
  have hne : ∀ (k : ℤ) (p : Unwrapped g), L p - 2 * π * k * Complex.I ≠ 0 := fun k p hp => by
    refine h1 p.1.1 ?_
    rw [← hexp, sub_eq_zero.1 hp,
      show (2 : ℂ) * π * k * Complex.I = k * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hdir : ∀ k : ℤ, ∃ U : C(Unwrapped g, Circle),
      ∀ p, (U p : ℂ) = (L p - 2 * π * k * Complex.I) / ‖L p - 2 * π * k * Complex.I‖ := fun k =>
    Circle.exists_direction ⟨fun p => L p - 2 * π * k * Complex.I, by fun_prop⟩ (hne k)
  choose U hU using hdir
  -- the lifts of the loop
  choose Λ hΛ using exists_loop_unwrapped ζ g hg hρ hρ' ℓ hℓ
  have hLΛ : ∀ (j : ℤ) (w : Circle),
      L (Λ j w) = Complex.log (1 + ρ * (w : ℂ)) + 2 * π * j * Complex.I := fun j w => by
    rw [hL, hΛ, hℓ, Complex.log]
    push_cast
    ring
  have hdeg : ∀ j k : ℤ, degree (Λ j) (cls (U k)) = if j = k then 1 else 0 := fun j k => by
    rw [degree_cls]
    have h := Circle.degree_direction_log_add hρ hρ' (j - k) ((U k).comp (Λ j)) fun w => by
      rw [ContinuousMap.comp_apply, hU, hLΛ]
      push_cast
      ring_nf
    rw [h]
    simp only [sub_eq_zero]
  have hli : LinearIndependent ℤ fun k : ℤ => cls (U k) := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have h := congrArg (degree (Λ j)) hc
    rw [map_sum, map_zero] at h
    simp only [map_smul, hdeg, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    rwa [Finset.sum_ite_eq, if_pos hj] at h
  have := hli.finite_of_isNoetherian
  exact not_finite ℤ

end Topology.CircleBundle

namespace Circle

variable {N : Type*} [TopologicalSpace N]

/-- On a path connected and locally path connected space, a map to the circle that winds a
circle of the space around the circle a non-zero number of times induces a non-trivial class on
the fundamental group. -/
theorem windingNumber_comp_map_ne_one_of_degree_ne_zero [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] (g : C(N, Circle)) (ℓ : C(Circle, N))
    (h : Circle.degree (g.comp ℓ) ≠ 0) (x₀ : N) :
    (Circle.windingNumber (g x₀)).comp (FundamentalGroup.map g x₀) ≠ 1 := by
  intro h1
  have h2 : loopDegree x₀ g = 1 := MonoidHom.ext fun γ =>
    (Circle.ofAdd_round_monodromy_exp _ _).symm.trans (DFunLike.congr_fun h1 γ)
  exact h (isNull_iff_degree_eq_zero.1 ((isNull_of_loopDegree_eq_one x₀ h2).comp ℓ))

end Circle

namespace Topology.CircleBundle

variable {N : Type*} [TopologicalSpace N]

/-- **A class that no fibration with surface fibres induces.**  Let `N` be path connected and
locally path connected, let `ζ : N → ℂ` avoid `0` and `1`, and let a loop of `N` be carried by
`ζ` onto the round circle of radius `ρ ≤ 1/2` about `1`.  Then no locally trivial map
`f : N → S¹` that induces the same homomorphism on fundamental groups as the direction
`g = ζ / |ζ|` has a compact orientable surface as fibre: the infinite cyclic covering that
unwraps `g` has first cohomology of infinite rank. -/
theorem not_hasChiMinus_fibre_of_direction [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    (ζ : C(N, ℂ)) (h0 : ∀ x, ζ x ≠ 0) (h1 : ∀ x, ζ x ≠ 1) (g : C(N, Circle))
    (hg : ∀ x, (g x : ℂ) = ζ x / ‖ζ x‖) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    (ℓ : C(Circle, N)) (hℓ : ∀ w : Circle, ζ (ℓ w) = 1 + ρ * w) (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Bundle.Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N)
    (hfg : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) =
        Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ)) (c : ℕ) :
    ¬ Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c := fun hc =>
  not_finite_H1_unwrapped_of_direction ζ h0 h1 g hg hρ hρ' ℓ hℓ
    (finite_H1_unwrapped_of_windingNumber_eq f hf x₀ hc g hfg)

end Topology.CircleBundle

namespace Surface

/-- The round circles of radius `1/4` about the centres `(±1/2, 0)` of the two holes lie in the
pair of pants: they are its two inner boundary circles. -/
theorem circle_mem_pants (s : ℝ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) (w : Circle) :
    (!₂[s + 1 / 4 * (w : ℂ).re, 1 / 4 * (w : ℂ).im] : EuclideanSpace ℝ (Fin 2)) ∈
      {x : EuclideanSpace ℝ (Fin 2) |
        ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]} := by
  have hw : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hre : |(w : ℂ).re| ≤ 1 := by
    have := Complex.abs_re_le_norm (w : ℂ)
    rwa [Circle.norm_coe] at this
  have h1 := neg_abs_le (w : ℂ).re
  have h2 := le_abs_self (w : ℂ).re
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rcases hs with rfl | rfl <;> simp <;> nlinarith
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.le_sqrt (by norm_num) (by positivity)]
    simp only [Real.dist_eq, sq_abs]
    rcases hs with rfl | rfl <;> simp <;> nlinarith
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.le_sqrt (by norm_num) (by positivity)]
    simp only [Real.dist_eq, sq_abs]
    rcases hs with rfl | rfl <;> simp <;> nlinarith

/-- A point of the plane whose coordinates are those of one of the centres `(±1/2, 0)` of the
holes is not in the pair of pants. -/
theorem notMem_pants_of_eq {x : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : s = 1 / 2 ∨ s = -(1 / 2))
    (h0 : x 0 = s) (h1 : x 1 = 0) :
    x ∉ {x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]} := by
  rintro ⟨-, h2, h3⟩
  have hx : x = !₂[s, 0] := by
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  rcases hs with rfl | rfl
  · rw [hx, dist_self] at h3
    norm_num at h3
  · rw [hx, dist_self] at h2
    norm_num at h2

end Surface

namespace Topology.CircleBundle

open Metric

/-- **A nontrivial class on a surface bundle that no fibration induces.**  Let `P` be the pair
of pants, the closed unit disc of the plane minus the open discs of radius `1/4` about
`(-1/2, 0)` and `(1/2, 0)`, and let `g : S¹ × P → S¹` send `(z, x)` to the direction of `x` seen
from the centre `(-1/2, 0)` of the first hole.  The homomorphism that `g` induces on the
fundamental group, which counts the turns around the first hole, is not trivial, and no locally
trivial map `S¹ × P → S¹` that induces the same homomorphism has a compact orientable surface
as fibre. -/
theorem exists_direction_circle_prod_pants
    (x₀ : Circle × ↥{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]}) :
    ∃ g : C(Circle × ↥{x : EuclideanSpace ℝ (Fin 2) |
        ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]}, Circle),
      (∀ p, (g p : ℂ) =
        (((p.2 : EuclideanSpace ℝ (Fin 2)) 0 + 1 / 2 : ℝ) +
            ((p.2 : EuclideanSpace ℝ (Fin 2)) 1 : ℝ) * Complex.I) /
          ‖(((p.2 : EuclideanSpace ℝ (Fin 2)) 0 + 1 / 2 : ℝ) : ℂ) +
            ((p.2 : EuclideanSpace ℝ (Fin 2)) 1 : ℝ) * Complex.I‖) ∧
      (Circle.windingNumber (g x₀)).comp (FundamentalGroup.map g x₀) ≠ 1 ∧
      ∀ f : C(Circle × ↥{x : EuclideanSpace ℝ (Fin 2) |
          ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]}, Circle),
        (∀ b : Circle, ∃ e : Bundle.Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) →
        (∀ γ, Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) =
          Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ)) →
        ∀ c : ℕ, ¬ Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c := by
  have hset : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      (ball !₂[-(1 / 2), 0] (1 / 4) ∪ ball !₂[1 / 2, 0] (1 / 4)) =
      {x : EuclideanSpace ℝ (Fin 2) |
        ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]} := by
    ext x
    simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, Set.mem_union, mem_ball, not_or,
      not_lt, Set.mem_ofPred_eq]
  have hP := Surface.isOfType_pants.of_homeomorph (Homeomorph.setCongr hset)
  have := hP.connectedSpace
  have := hP.locallyPathConnectedSpace
  have : PathConnectedSpace ↥{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]} :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  have := Circle.locallyPathConnectedSpace
  -- the position seen from the centre of the first hole, as a complex number
  let ζ : C(Circle × ↥{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]}, ℂ) :=
    ⟨fun p => (((p.2 : EuclideanSpace ℝ (Fin 2)) 0 + 1 / 2 : ℝ) : ℂ) +
      ((p.2 : EuclideanSpace ℝ (Fin 2)) 1 : ℝ) * Complex.I, by fun_prop⟩
  have hζ : ∀ p, ζ p = (((p.2 : EuclideanSpace ℝ (Fin 2)) 0 + 1 / 2 : ℝ) : ℂ) +
      ((p.2 : EuclideanSpace ℝ (Fin 2)) 1 : ℝ) * Complex.I := fun p => rfl
  have h0 : ∀ p, ζ p ≠ 0 := fun p hp => by
    have hre := congrArg Complex.re hp
    have him := congrArg Complex.im hp
    simp only [hζ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    exact Surface.notMem_pants_of_eq (Or.inr rfl) (by linarith) him p.2.2
  have h1 : ∀ p, ζ p ≠ 1 := fun p hp => by
    have hre := congrArg Complex.re hp
    have him := congrArg Complex.im hp
    simp only [hζ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.one_im] at hre him
    exact Surface.notMem_pants_of_eq (Or.inl rfl) (by linarith) him p.2.2
  obtain ⟨g, hg⟩ := Circle.exists_direction ζ h0
  -- the boundary circles of the two holes
  let ℓ : ℝ → C(Circle, Circle × ↥{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]}) := fun s =>
    if hs : s = 1 / 2 ∨ s = -(1 / 2) then
      ⟨fun w => (1, ⟨!₂[s + 1 / 4 * (w : ℂ).re, 1 / 4 * (w : ℂ).im],
        Surface.circle_mem_pants s hs w⟩), by fun_prop⟩
    else ContinuousMap.const _ x₀
  have hℓ : ∀ (s : ℝ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) (w : Circle),
      ζ (ℓ s w) = ((s + 1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * w := fun s hs w => by
    simp only [ℓ, dif_pos hs, hζ, ContinuousMap.coe_mk]
    refine Complex.ext ?_ ?_
    · simp
      ring
    · simp
  refine ⟨g, fun p => by rw [hg, hζ], ?_, ?_⟩
  · -- the boundary circle of the first hole is wound once around the circle
    refine Circle.windingNumber_comp_map_ne_one_of_degree_ne_zero g (ℓ (-(1 / 2))) ?_ x₀
    have hid : g.comp (ℓ (-(1 / 2))) = ContinuousMap.id Circle := by
      ext w
      have h4 : ((-(1 / 2) + 1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (w : ℂ) = (1 / 4 : ℂ) * w := by
        push_cast
        ring
      rw [ContinuousMap.comp_apply, hg, hℓ _ (Or.inr rfl), h4, norm_mul, Circle.norm_coe, mul_one]
      norm_num
    rw [hid, Circle.degree_id]
    exact one_ne_zero
  · intro f hf hfg c
    refine not_hasChiMinus_fibre_of_direction ζ h0 h1 g hg (ρ := 1 / 4) (by norm_num)
      (by norm_num) (ℓ (1 / 2)) (fun w => ?_) f hf x₀ hfg c
    rw [hℓ _ (Or.inl rfl)]
    norm_num

end Topology.CircleBundle

end
