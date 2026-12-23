/-
Tests for the holomorphic theta functions of a torus group.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Torus.Holomorphic
import Canon.CategoryTheory.Monoidal.Braided.TwistedSkyscraper.Sanity
import Canon.Lemmas.ComplementaryLemmas.ThetaSections.Holomorphic
import Canon.Lemmas.ComplementaryLemmas.TorusTheta.Comparison
import Canon.Lemmas.ComplementaryLemmas.TorusTheta.Infinite

/-!
# Tests for the holomorphic theta functions of a torus group

* `finrank_circle`: for the circle group at the level of the form `2 x y`, a surface of genus one
  has a space of dimension two, whatever the complex structure; `quarterTurn_circle` is one.
* `finrank_sphere`: a sphere has a space of dimension one.
* `exists_quarterTurn`, `not_exists_neg`: which of the two quarter turns of the periods is positive;
  the opposite of a positive complex structure is not.
* `cos_mul_notMem`: holomorphy is asked.
* `one_notMem`: the constant functions are no sections of the theta line bundle.
-/

noncomputable section

universe w

namespace ComplementaryLemmas.ChernSimons.Sanity

open _root_.ChernSimons TwistedSkyscraper MeasureTheory

section Torus

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Submodule ℤ V}
  {τ : Twisting L} {g : ℕ}

/-- The opposite of a positive complex structure makes the theta line bundle negative. -/
theorem not_exists_neg [Nontrivial V] (hg : 0 < g) (J : PositiveComplexStructure τ g) :
    ¬∃ J' : PositiveComplexStructure τ g, J'.toEnd = -J.toEnd := by
  rintro ⟨J', h⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hv : (fun _ => x : Fin g × Fin 2 → V) ≠ 0 := fun h => hx (congrFun h (⟨0, hg⟩, 0))
  have h1 := J.form_pos _ hv
  have h2 := J'.form_pos _ hv
  have h3 : periodForm τ (fun _ => x) ((-J.toEnd) fun _ => x) =
      -periodForm τ (fun _ => x) (J.toEnd fun _ => x) := by simp [periodForm, neg_add_eq_sub]
  rw [h, h3] at h2
  linarith

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [DiscreteTopology L]
  [IsZLattice ℝ L]

/-- A sphere has a space of dimension one. -/
theorem finrank_sphere (J : PositiveComplexStructure τ 0) :
    Module.finrank ℂ (holomorphicSections J) = 1 := by
  have h : holomorphicSections J = ⊤ := eq_top_iff.2 fun f _ => by
    refine ⟨fun l _ v => ?_, differentiable_of_subsingleton, fun v w => ?_⟩
    · rw [Subsingleton.elim (v + l) v]
      simp [thetaMultiplier]
    · rw [Subsingleton.elim w 0]
      simp [covariantDeriv, periodForm]
  rw [h, finrank_top, (LinearEquiv.funUnique (Fin 0 × Fin 2 → V) ℂ ℂ).finrank_eq,
    Module.finrank_self]

end Torus

section Circle

/-- Holomorphy is asked: the product of a holomorphic section with the cosine of the first period is
a differentiable section of the theta line bundle that is not holomorphic. -/
theorem cos_mul_notMem {L : Submodule ℤ ℝ} [DiscreteTopology L] [IsZLattice ℝ L] {τ : Twisting L}
    (J : PositiveComplexStructure τ 1) {f : (Fin 1 × Fin 2 → ℝ) → ℂ}
    (hf : f ∈ holomorphicSections J) (h0 : f ≠ 0) :
    (fun v => (Real.cos (2 * Real.pi * v (0, 0)) : ℂ) * f v) ∉ holomorphicSections J := by
  intro h
  let e : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) 1
  have key : ∀ v, f v ≠ 0 → Real.sin (2 * Real.pi * v (0, 0)) = 0 := fun v hv => by
    let p : (Fin 1 × Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0, 0)
    have hc : HasFDerivAt (fun v => (Real.cos (2 * Real.pi * v (0, 0)) : ℂ))
        (Complex.ofRealCLM.comp ((-Real.sin (2 * Real.pi * v (0, 0))) • (2 * Real.pi) • p)) v :=
      Complex.ofRealCLM.hasFDerivAt.comp v ((p.hasFDerivAt.const_mul (2 * Real.pi)).cos)
    have hd : ∀ w, covariantDeriv τ
        (fun v => (Real.cos (2 * Real.pi * v (0, 0)) : ℂ) * f v) v w =
          Real.cos (2 * Real.pi * v (0, 0)) * covariantDeriv τ f v w +
            (-Real.sin (2 * Real.pi * v (0, 0)) * (2 * Real.pi * w (0, 0)) : ℝ) * f v := fun w => by
      rw [covariantDeriv, (hc.fun_mul (hf.2.1 v).hasFDerivAt).fderiv, covariantDeriv]
      simp [p]
      ring
    have h1 := h.2.2 v e
    rw [hd, hd, hf.2.2] at h1
    have h2 := mul_right_cancel₀ hv (b := f v) (show
      ((-Real.sin (2 * Real.pi * v (0, 0)) * (2 * Real.pi * J.toEnd e (0, 0)) : ℝ) : ℂ) * f v =
        (Complex.I * (-Real.sin (2 * Real.pi * v (0, 0)) * (2 * Real.pi * e (0, 0)) : ℝ)) * f v by
      linear_combination h1)
    have h3 := congrArg Complex.im h2
    rw [Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re] at h3
    simpa [e, Real.pi_ne_zero] using h3
  obtain ⟨v, hv⟩ := Function.ne_iff.1 h0
  have hcont : Continuous fun t : ℝ => f (v + t • e) :=
    hf.2.1.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa using hv))
  have ht : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have h1 := key _ (hball (y := min (ε / 2) (1 / 4)) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)))
  have h2 := key v hv
  have h3 : Real.sin (2 * Real.pi * min (ε / 2) (1 / 4)) = 0 := by
    rw [show 2 * Real.pi * (v + min (ε / 2) (1 / 4) • e) (0, 0) =
      2 * Real.pi * v (0, 0) + 2 * Real.pi * min (ε / 2) (1 / 4) by simp [e, mul_add],
      Real.sin_add, h2, zero_mul, zero_add] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h4 => ?_
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * v (0, 0))
    rw [h2, h4] at this
    norm_num at this
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne' h3
  have := min_le_right (ε / 2) (1 / 4 : ℝ)
  nlinarith [Real.pi_pos]

/-- The sign: the quarter turn from the first period to the second makes the theta line bundle
positive. -/
theorem exists_quarterTurn {L : Submodule ℤ ℝ} {τ : Twisting L} {k : ℕ} (hτ : τ.form 1 1 = k)
    (hk : 0 < k) : ∃ J : PositiveComplexStructure τ 1,
      ∀ v, J.toEnd v (0, 0) = -v (0, 1) ∧ J.toEnd v (0, 1) = v (0, 0) :=
  ⟨quarterTurn hτ hk, fun _ => by simp [quarterTurn]⟩

/-- For the circle group a surface of genus one has a space of the dimension of the level, whatever
the complex structure. -/
theorem finrank_level {L : Submodule ℤ ℝ} [DiscreteTopology L] [IsZLattice ℝ L] {τ : Twisting L}
    {k : ℕ} (hL : ∀ x, x ∈ L ↔ ∃ n : ℤ, x = n) (hτ : τ.form 1 1 = k) (hk : k ≠ 0)
    (J : PositiveComplexStructure τ 1) : Module.finrank ℂ (holomorphicSections J) = k :=
  finrank_holomorphicSections hL hτ hk J

/-- The form of the level at `1`. -/
theorem circleTwisting_form : circleTwisting.form 1 1 = (2 : ℕ) := by simp [circleTwisting]

/-- A complex structure: the quarter turn of the two periods. -/
def quarterTurn_circle : PositiveComplexStructure circleTwisting 1 :=
  quarterTurn circleTwisting_form two_pos

variable (J : PositiveComplexStructure circleTwisting 1)

/-- For the circle group at the level of the form `2 x y` a surface of genus one has a space of
dimension two. -/
theorem finrank_circle : Module.finrank ℂ (holomorphicSections J) = 2 :=
  finrank_level mem_circleLattice_iff circleTwisting_form two_ne_zero J

/-- The constant functions are no sections of the theta line bundle. -/
theorem one_notMem : (fun _ => 1) ∉ holomorphicSections J := fun h => by
  have h1 := h.1 (fun i => if i.2 = 0 then 1 else 0)
    (fun i => (mem_circleLattice_iff _).2 ⟨if i.2 = 0 then 1 else 0, by split_ifs <;> simp⟩)
    fun _ => 1 / 2
  simp only [mul_one] at h1
  rw [thetaMultiplier, show (Real.pi * ∑ i : Fin 1, _ : ℝ) = Real.pi by
    simp [circleTwisting], Circle.coe_exp, Complex.exp_pi_mul_I] at h1
  norm_num at h1

end Circle

end ComplementaryLemmas.ChernSimons.Sanity

end
