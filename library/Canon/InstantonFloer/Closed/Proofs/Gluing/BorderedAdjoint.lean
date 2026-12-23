/-
Adjoint solutions of a moving equation bordered by one function.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.RegularAdjoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingCokernel

/-!
# The adjoint equation of a bordered moving equation

Let a moving equation bordered by a function of paths be bounded below by `c` and solvable.  Its
bounded solutions are the multiples of one path `k` with value one and supremum at most `c`.  A
right hand side of the reversed equation with the adjoint term has a bounded solution exactly when
it is orthogonal to `k`: so one test path near the function takes up the component along `k`, with
a coefficient bounded by the integral of the norm, and by duality so is the integral of the norm
of a strong solution of the reversed equation.

## Main results

* `FarTopology.InstantonClosed.exists_kernel_of_bordered`: the line of solutions.
* `FarTopology.InstantonClosed.mem_reversed_rightHandSides_of_orthogonal`: solvability.
* `FarTopology.InstantonClosed.exists_coefficient_orthogonal`: the coefficient of the test path.
* `FarTopology.InstantonClosed.integral_norm_le_of_reversed`: the integral of the solution.
-/

open Set Module MeasureTheory Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed

open Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- **The line of solutions.**  An equation bordered by one function, bounded below and solvable,
is onto with a linear bound, and its solutions are the multiples of one with value one. -/
theorem exists_kernel_of_bordered {B : ℝ → H →L[ℝ] H} (q : (ℝ →ᵇ H) →L[ℝ] ℝ) {c : ℝ}
    (hlow : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v → ‖v‖ ≤ c * (‖f‖ + |q v|))
    (hex : ∀ (f : ℝ →ᵇ H) (y : ℝ), ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ q v = y) :
    pathRightHandSides i A B = ⊤ ∧ finrank ℝ (pathSolutions i A B) = 1 ∧
      (∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ ‖v‖ ≤ c * ‖f‖) ∧
      ∃ k : ℝ →ᵇ H, IsWeakPath i A B 0 k ∧ q k = 1 ∧ ‖k‖ ≤ c := by
  obtain ⟨k, hk, hk1⟩ := hex 0 1
  refine ⟨Submodule.eq_top_iff'.2 fun f => mem_pathRightHandSides.2
      ((hex f 0).imp fun v hv => hv.1), ?_, fun f => ?_, k, hk, hk1,
    by simpa [hk1] using hlow 0 k hk⟩
  · refine finrank_eq_one (⟨k, hk⟩ : pathSolutions i A B) (fun h0 => ?_) fun v => ⟨q v.1, ?_⟩
    · rw [show k = 0 from congrArg Subtype.val h0, map_zero] at hk1
      exact zero_ne_one hk1
    · refine Subtype.ext (eq_comm.1 (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)))
      have h : IsWeakPath i A B 0 (v.1 - q v.1 • k : ℝ →ᵇ H) :=
        mem_pathSolutions.1 (Submodule.sub_mem _ v.2 (Submodule.smul_mem _ _ hk))
      simpa [hk1] using hlow 0 _ h
  · obtain ⟨v, hv, hv0⟩ := hex f 0
    exact ⟨v, hv, by simpa [hv0] using hlow f v hv⟩

variable {B B' : ℝ → H →L[ℝ] H} (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫)

include hadj in
/-- Where the equation is onto, the reversed one has no decaying strong solution. -/
theorem eq_zero_of_isStrongPath_reversed (htop : pathRightHandSides i A B = ⊤) {x : ℝ →ᵇ H}
    (hx : IsStrongPath i (fun t => A (-t)) B' x) : x = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ →ᵇ H, IsWeakPath i A B
      (x.compContinuous ⟨fun t => -t, continuous_neg⟩) v :=
    mem_pathRightHandSides.1 (htop ▸ Submodule.mem_top)
  have h := integral_inner_eq_zero_of_isStrongPath (B := B') (B' := B)
    (fun t p q => by rw [real_inner_comm q (B t p), real_inner_comm (B' (-t) q) p, hadj, neg_neg])
    hx (f := x.compContinuous ⟨fun t => -t, continuous_neg⟩) (x := v)
    (by simpa only [neg_neg] using hv)
  obtain ⟨⟨κ, hκ, hd⟩, -⟩ := hx
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    real_inner_self_eq_norm_sq] at h
  refine BoundedContinuousFunction.ext fun t => ?_
  have hi : Integrable fun t => ‖x (-t)‖ ^ 2 := by
    simpa [real_inner_self_eq_norm_sq] using integrable_inner_reverse x.continuous hκ hd
      (x.compContinuous ⟨fun t => -t, continuous_neg⟩)
  have h0 := congrFun ((((x.continuous.comp continuous_neg).norm.pow 2).ae_eq_iff_eq volume
    continuous_const).1 ((integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖x (-t)‖) hi).1 h))
  have h2 := h0 (-t)
  simp only [Pi.pow_apply, Function.comp_apply, neg_neg] at h2
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

include hadj in
/-- **The reversed equation is solvable orthogonally to the solutions.**  If the equation is onto
with the multiples of one strong path as solutions, the reversed one has no solution but zero and
the two indices cancel, then a bounded path orthogonal to that path is a right hand side of the
reversed equation. -/
theorem mem_reversed_rightHandSides_of_orthogonal (htop : pathRightHandSides i A B = ⊤)
    (hone : finrank ℝ (pathSolutions i A B) = 1)
    (hrev : ∀ x : ℝ →ᵇ H, IsWeakPath i (fun t => A (-t)) B' 0 x → x = 0)
    (hsum : pathIndex i A B + pathIndex i (fun t => A (-t)) B' = 0)
    [FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i (fun t => A (-t)) B')]
    {k : ℝ →ᵇ H} (hk : IsStrongPath i A B k) (hk0 : k ≠ 0) {f : ℝ →ᵇ H}
    (hf : ∫ t, ⟪f t, k (-t)⟫ = 0) :
    f ∈ pathRightHandSides i (fun t => A (-t)) B' := by
  set R := pathRightHandSides i (fun t => A (-t)) B'
  have h1 : finrank ℝ ((ℝ →ᵇ H) ⧸ R) = 1 := by
    have hbot : pathSolutions i (fun t => A (-t)) B' = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun x hx => hrev x hx
    have hz : finrank ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A B) = 0 := by
      have : Subsingleton ((ℝ →ᵇ H) ⧸ pathRightHandSides i A B) :=
        Submodule.Quotient.subsingleton_iff.2 htop
      exact finrank_zero_of_subsingleton
    rw [pathIndex, pathIndex, hone, hz, hbot, finrank_bot, show pathRightHandSides i
      (fun t => A (-t)) B' = R from rfl] at hsum
    omega
  obtain ⟨⟨κ, hκ, hd⟩, -⟩ := id hk
  have hint : ∀ g : ℝ →ᵇ H, Integrable fun t => ⟪g t, k (-t)⟫ := fun g =>
    integrable_inner_reverse k.continuous hκ hd g
  let ℓ : (ℝ →ᵇ H) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ t, ⟪g t, k (-t)⟫
      map_add' := fun g g' => by simpa [inner_add_left] using integral_add (hint g) (hint g')
      map_smul' := fun a g => by simp [real_inner_smul_left, integral_const_mul] }
  have hle : R ≤ LinearMap.ker ℓ := fun g hg => by
    obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 hg
    exact integral_inner_eq_zero_of_isStrongPath hadj hk hx
  set u : ℝ →ᵇ H := k.compContinuous ⟨fun t => -t, continuous_neg⟩
  have hu : ℓ u ≠ 0 := fun h0 => hk0 <| BoundedContinuousFunction.ext fun t => by
    have hi : Integrable fun t => ‖k (-t)‖ ^ 2 := by
      simpa [u, real_inner_self_eq_norm_sq] using hint u
    have := congrFun ((((k.continuous.comp continuous_neg).norm.pow 2).ae_eq_iff_eq volume
      continuous_const).1 ((integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖k (-t)‖) hi).1
        (by simpa [ℓ, u, real_inner_self_eq_norm_sq] using h0)))
    have h2 := this (-t)
    simp only [Pi.pow_apply, Function.comp_apply, neg_neg] at h2
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (Submodule.Quotient.mk u : (ℝ →ᵇ H) ⧸ R)
    fun h0 => hu (hle ((Submodule.Quotient.mk_eq_zero R).1 h0))).1 h1 (Submodule.Quotient.mk f)
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at ha
  have h := hle ha
  rw [LinearMap.mem_ker, map_sub, map_smul, show ℓ f = 0 from hf, zero_sub, neg_eq_zero,
    smul_eq_zero] at h
  rcases h with h | h
  · simpa [h] using ha
  · exact absurd h hu

omit hadj in
/-- **The coefficient of the test path.**  A path pairing with `k` to nearly one takes up the
component of any path along `k`, with a coefficient bounded by the integral of its norm. -/
theorem exists_coefficient_orthogonal {k : ℝ →ᵇ H} {c : ℝ} (hk : ‖k‖ ≤ c) {h g : ℝ → H}
    (hh : Integrable fun t => ⟪h t, k t⟫) (hg : Integrable g)
    (hhk : |(∫ t, ⟪h t, k t⟫) - 1| ≤ 1 / 2) :
    ∃ m, |m| ≤ 2 * c * ∫ t, ‖g t‖ ∧ ∫ t, ⟪m • h t - g t, k t⟫ = 0 := by
  have hgk : ∀ t, ‖⟪g t, k t⟫‖ ≤ c * ‖g t‖ := fun t => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((k.norm_coe_le_norm t).trans hk) (norm_nonneg _)
  have hgi : Integrable fun t => ⟪g t, k t⟫ := (hg.norm.const_mul c).mono'
    (hg.aestronglyMeasurable.inner k.continuous.aestronglyMeasurable) (.of_forall hgk)
  set J := ∫ t, ⟪h t, k t⟫
  have hJ : 1 / 2 ≤ J := by linarith [(abs_le.1 hhk).1]
  refine ⟨(∫ t, ⟪g t, k t⟫) / J, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by linarith : 0 < J), div_le_iff₀ (by linarith)]
    have h1 := norm_integral_le_of_norm_le (hg.norm.const_mul c) (.of_forall hgk)
    rw [Real.norm_eq_abs, integral_const_mul] at h1
    refine h1.trans ?_
    have h0 : 0 ≤ c * ∫ t, ‖g t‖ :=
      mul_nonneg ((norm_nonneg k).trans hk) (integral_nonneg fun t => norm_nonneg _)
    nlinarith
  · simp only [inner_sub_left, real_inner_smul_left]
    rw [integral_sub (hh.const_mul _) hgi, integral_const_mul, div_mul_cancel₀ _ (by linarith),
      sub_self]

include hadj in
/-- **The integral of a solution of the reversed equation.**  If the equation has for bounded
right hand sides solutions bounded by `c`, the integral of the norm of a strong solution of the
reversed equation tending to zero is at most `c` times that of its right hand side. -/
theorem integral_norm_le_of_reversed {c G : ℝ} (hc : 0 ≤ c)
    (hsolve : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ ‖v‖ ≤ c * ‖f‖)
    {w : ℝ → S} {g : ℝ → H} (hgc : Continuous g)
    (hw : ∀ t, HasDerivAt (fun s => i (w s)) (A t (w t) + B' (-t) (i (w t)) + g t) t)
    (hw0 : Tendsto (fun t => ‖i (w t)‖) (cocompact ℝ) (𝓝 0))
    (hG : ∀ R, 0 ≤ R → ∫ t in -R..R, ‖g t‖ ≤ G) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in -R..R, ‖i (w t)‖ ≤ c * G := by
  have hwc : Continuous fun t => i (w t) :=
    continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  refine integral_norm_le_of_duality (q := fun t => i (w t)) hc hwc hgc hw0 hG (fun ε hε => ?_) hR
  set n : ℝ → ℝ := fun t => √(‖i (w t)‖ ^ 2 + ε ^ 2)
  have hn : ∀ t, 0 < n t := fun t => Real.sqrt_pos.2 (by positivity)
  have hnc : Continuous n := ((hwc.norm.pow 2).add continuous_const).sqrt
  set φ : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (n t)⁻¹ • i (w t))
    ((hnc.inv₀ fun t => (hn t).ne').smul hwc) 1 fun t => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hn t).le, inv_mul_le_one₀ (hn t)]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  obtain ⟨v, hv, hvn⟩ := hsolve φ
  refine ⟨v, v.continuous, fun t => (v.norm_coe_le_norm t).trans (hvn.trans
    (mul_le_of_le_one_right hc (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      zero_le_one _))), fun t => (hv.hasDerivAt_inner v.continuous (hw t)).congr_deriv ?_⟩
  rw [inner_add_right, inner_add_right, show φ t = (n t)⁻¹ • i (w t) from rfl,
    real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm (B' (-t) (i (w t))) (v t),
    hadj, neg_neg, real_inner_comm (B t (v t)) (i (w t))]
  ring

end FarTopology.InstantonClosed

end
