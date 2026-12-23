/-
One symplectic form for a convergent sequence of almost complex structures.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Convergence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.TamingForm
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence

/-!
# Uniform taming

For a tamed almost complex structure the two-form `ds ∧ α + K dα` is positive on all complex lines
if `K` is large.  The same constant may be taken for a convergent sequence of structures.

## Main definitions

* `EmbeddedContact.coeffForm K q w`: the form on complex lines in terms of its coefficients `q`.
* `EmbeddedContact.chartCoeff α X x₀`: the coefficients in a chart.

## Main results

* `EmbeddedContact.IsTamedStructure.eventually_tamingForm_pos`: the form is positive for large `K`.
* `EmbeddedContact.exists_forall_tamingForm_le`: one constant for a convergent sequence.
-/

open scoped Manifold ContDiff Topology
open Filter Metric Set FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

/-- The coefficients of a one-form, a two-form and an endomorphism. -/
abbrev TamingCoeff : Type := (Space [⋀^Fin 1]→L[ℝ] ℝ) × (Space [⋀^Fin 2]→L[ℝ] ℝ) ×
  (ℝ × Space →L[ℝ] ℝ × Space)

/-- The form `ds ∧ α + K dα` on a vector and its image, from the coefficients of `α`, `dα` and the
almost complex structure. -/
def coeffForm (K : ℝ) (q : TamingCoeff) (w : ℝ × Space) : ℝ :=
  w.1 * q.1 (fun _ => (q.2.2 w).2) - (q.2.2 w).1 * q.1 (fun _ => w.2) +
    K * q.2.1 ![w.2, (q.2.2 w).2]

theorem continuous_coeffForm (K : ℝ) : Continuous (Function.uncurry (coeffForm K)) := by
  unfold coeffForm Function.uncurry
  fun_prop

theorem coeffForm_smul (K : ℝ) (q : TamingCoeff) (c : ℝ) (w : ℝ × Space) :
    coeffForm K q (c • w) = c ^ 2 * coeffForm K q w := by
  have h1 (v : Space) : q.1 (fun _ => c • v) = c * q.1 fun _ => v := by
    simpa using q.1.map_smul_univ (fun _ => c) fun _ => v
  have h2 (u v : Space) : q.2.1 ![c • u, c • v] = c ^ 2 * q.2.1 ![u, v] := by
    have h3 : ![c • u, c • v] = fun i => c • ![u, v] i := by
      ext1 i
      fin_cases i <;> rfl
    rw [h3, q.2.1.map_smul_univ (fun _ => c), Fin.prod_univ_two, sq, smul_eq_mul]
  simp only [coeffForm, map_smul, Prod.smul_fst, Prod.smul_snd, h1, h2, smul_eq_mul]
  ring

/-- Small changes of the coefficients change a positive form by at most a factor. -/
theorem eventually_coeffForm_le {K : ℝ} {q : TamingCoeff} (h : ∀ w, w ≠ 0 → 0 < coeffForm K q w) :
    ∀ᶠ p in 𝓝 (q, q), ∀ w, coeffForm K p.1 w ≤ 2 * coeffForm K p.2 w := by
  have h1 : ∀ᶠ p in 𝓝 (q, q), ∀ w ∈ sphere (0 : ℝ × Space) 1,
      0 < 2 * coeffForm K p.2 w - coeffForm K p.1 w := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun w hw => ?_
    have h2 : Continuous fun p : (TamingCoeff × TamingCoeff) × (ℝ × Space) =>
        2 * coeffForm K p.1.2 p.2 - coeffForm K p.1.1 p.2 :=
      (continuous_const.mul ((continuous_coeffForm K).comp (by fun_prop : Continuous fun p :
        (TamingCoeff × TamingCoeff) × (ℝ × Space) => (p.1.2, p.2)))).sub
          ((continuous_coeffForm K).comp (by fun_prop : Continuous fun p :
            (TamingCoeff × TamingCoeff) × (ℝ × Space) => (p.1.1, p.2)))
    refine h2.continuousAt.eventually_const_lt ?_
    have := h w (ne_zero_of_mem_unit_sphere ⟨w, hw⟩)
    linarith
  filter_upwards [h1] with p hp w
  obtain rfl | hw := eq_or_ne w 0
  · have (q : TamingCoeff) : coeffForm K q 0 = 0 := by simpa using coeffForm_smul K q 0 0
    rw [this, this, mul_zero]
  · have h2 := hp (‖w‖⁻¹ • w) (by simp [norm_smul, hw])
    rw [coeffForm_smul, coeffForm_smul] at h2
    have h3 : 0 < ‖w‖⁻¹ ^ 2 := by positivity
    nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- The coefficients in the chart at the point `x₀`. -/
def chartCoeff (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (X : M → ℝ × Space →L[ℝ] ℝ × Space) (x₀ : M) (z : Space) : TamingCoeff :=
  (Manifold.formInChartB (𝓡 3) x₀ α z,
    Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) α) z, chartStructure X x₀ z)

theorem tamingForm_eq (K : ℝ) (x : M) (w : ℝ × Space) : tamingForm α 1 K x w (X x w) =
    coeffForm K (α x, Manifold.extDeriv (𝓡 3) α x, X x) w :=
  congrArg (· + _) (one_mul _)

/-- The form in the chart at the point `x₀`. -/
theorem tamingForm_lineChange (K : ℝ) {x₀ : M} {z : Space} (hz : z ∈ (extChartAt (𝓡 3) x₀).target)
    (w : ℝ × Space) : let x := (extChartAt (𝓡 3) x₀).symm z
    tamingForm α 1 K x (lineChange x₀ x x w) (X x (lineChange x₀ x x w)) =
      coeffForm K (chartCoeff α X x₀ z) w := by
  intro x
  have h1 : lineChange x₀ x x (chartStructure X x₀ z w) = X x (lineChange x₀ x x w) :=
    congrArg (fun L => L (X x (lineChange x₀ x x w))) (lineChange_comp (mem_extChartAt_source x)
      ((extChartAt (𝓡 3) x₀).map_target hz))
  rw [← h1]
  refine congrArg₂ (· + ·) (one_mul _) (congrArg (K * Manifold.extDeriv (𝓡 3) α x ·) ?_)
  ext1 i
  fin_cases i <;> rfl

/-- At each point `ds ∧ α + K dα` is positive on complex lines if `K` is large. -/
theorem IsTamedStructure.exists_tamingForm_pos (hX : IsTamedStructure α X) (x : M) :
    ∃ K > 0, ∀ w, w ≠ 0 → 0 < tamingForm α 1 K x w (X x w) := by
  have h1 (w : ℝ × Space) (hw : w ≠ 0) : ∃ n : ℕ, 0 < tamingForm α 1 n x w (X x w) := by
    by_cases h : ∃ c : ℝ, w.2 = c • (X x (1, 0)).2
    · obtain ⟨c, hc⟩ := h
      obtain ⟨h1, h2, h3⟩ := hX.apply_height x
      have h4 : X x w = (-c, w.1 • (X x (1, 0)).2) := by
        have h4 : X x (0, (X x (1, 0)).2) = -(1, 0) := by
          rw [← hX.apply_apply]
          exact congrArg (X x) (Prod.ext h1.symm rfl)
        have h5 : w = w.1 • (1, 0) + c • (0, (X x (1, 0)).2) := by
          ext1
          · simp
          · simpa using hc
        rw [h5, map_add, map_smul, map_smul, h4]
        ext1
        · simp [h1]
        · simp
      have h5 (a : ℝ) : α x (fun _ => a • (X x (1, 0)).2) = a :=
        ((α x).map_smul_univ (fun _ => a) fun _ => (X x (1, 0)).2).trans (by simp [h2])
      have h6 : w.1 ≠ 0 ∨ c ≠ 0 := by
        by_contra! h
        exact hw (Prod.ext h.1 (by simp [hc, h.2]))
      refine ⟨0, ?_⟩
      rw [h4, tamingForm, hc, h5, h5, Nat.cast_zero]
      obtain h | h := h6 <;> nlinarith [sq_nonneg w.1, sq_nonneg c, sq_pos_of_ne_zero h]
    · have h1 := hX.extDeriv_pos x w (not_exists.1 h)
      obtain ⟨n, hn⟩ := exists_nat_gt (-(w.1 * α x (fun _ => (X x w).2) - (X x w).1 *
        α x fun _ => w.2) / Manifold.extDeriv (𝓡 3) α x ![w.2, (X x w).2])
      rw [div_lt_iff₀ h1] at hn
      refine ⟨n, ?_⟩
      rw [tamingForm]
      linarith
  have h2 : Monotone fun n : ℕ => {w | 0 < tamingForm α 1 n x w (X x w)} := fun m n hmn w hw =>
    hw.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn)
      (hX.extDeriv_nonneg x w)) _)
  obtain ⟨n, hn⟩ := (isCompact_sphere (0 : ℝ × Space) 1).elim_directed_cover _ (fun n => by
      simp only [tamingForm_eq]
      exact isOpen_lt continuous_const ((continuous_coeffForm n).comp (Continuous.prodMk_right _)))
    (fun w hw => mem_iUnion.2 (h1 w (ne_zero_of_mem_unit_sphere ⟨w, hw⟩))) h2.directed_le
  refine ⟨n + 1, by positivity, fun w hw => ?_⟩
  have h3 : 0 < tamingForm α 1 n x (‖w‖⁻¹ • w) (X x (‖w‖⁻¹ • w)) := hn (by simp [norm_smul, hw])
  rw [tamingForm_eq, coeffForm_smul, ← tamingForm_eq] at h3
  have h4 : w ∈ {w | 0 < tamingForm α 1 (n + 1 : ℕ) x w (X x w)} :=
    h2 n.le_succ (pos_of_mul_pos_right h3 (by positivity))
  simpa using h4

/-- The coefficients in a chart are continuous. -/
theorem continuousOn_chartCoeff (hα : Manifold.IsSmoothForm (𝓡 3) α) (hX : IsInvariantStructure X)
    (x₀ : M) : ContinuousOn (chartCoeff α X x₀) (extChartAt (𝓡 3) x₀).target :=
  (hα x₀).continuousOn.prodMk ((hα.extDeriv x₀).continuousOn.prodMk (hX.contDiffOn x₀).continuousOn)

theorem coeffForm_chartCoeff_pos {K : ℝ} {x₀ : M}
    (h : ∀ w, w ≠ 0 → 0 < tamingForm α 1 K x₀ w (X x₀ w)) (w : ℝ × Space) (hw : w ≠ 0) :
    0 < coeffForm K (chartCoeff α X x₀ (extChartAt (𝓡 3) x₀ x₀)) w := by
  have h1 := tamingForm_lineChange (α := α) (X := X) K (mem_extChartAt_target (I := 𝓡 3) x₀) w
  have h2 : lineChange x₀ x₀ x₀ w = w :=
    Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source x₀))
  rw [← h1, extChartAt_to_inv (I := 𝓡 3) x₀, h2]
  exact h w hw

variable [CompactSpace M]

/-- A property of all tangent vectors may be checked in charts. -/
theorem eventually_forall_of_chart {ι : Type*} {l : Filter ι} {P : ι → M → ℝ × Space → Prop}
    (h : ∀ x₀, ∀ᶠ p in l ×ˢ 𝓝 (extChartAt (𝓡 3) x₀ x₀), ∀ w,
      let x := (extChartAt (𝓡 3) x₀).symm p.2
      P p.1 x (lineChange x₀ x x w)) : ∀ᶠ i in l, ∀ x w, P i x w := by
  have h1 : ∀ x₀ ∈ (univ : Set M), {p : ι × M | ∀ w, P p.1 p.2 w} ∈ l ×ˢ 𝓝 x₀ := fun x₀ _ => by
    filter_upwards [(tendsto_id.prodMap (continuousAt_extChartAt (I := 𝓡 3) x₀)).eventually (h x₀),
      tendsto_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡 3) x₀)] with p hp hx w
    have h1 := hp (lineChange p.2 x₀ p.2 w)
    simp only [Prod.map_snd, (extChartAt (𝓡 3) x₀).left_inv hx, Prod.map_fst, id] at h1
    have h2 : lineChange x₀ p.2 p.2 (lineChange p.2 x₀ p.2 w) = w :=
      congrArg (fun L => L w) (lineChange_comp (mem_extChartAt_source p.2) hx)
    rwa [h2] at h1
  exact (Eventually.curry (isCompact_univ.mem_prod_nhdsSet_of_forall h1)).mono fun i h x =>
    h.self_of_nhdsSet x (mem_univ x)

/-- For all large `K` the form `ds ∧ α + K dα` is positive on complex lines. -/
theorem IsTamedStructure.eventually_tamingForm_pos (hX : IsTamedStructure α X)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) :
    ∀ᶠ K in atTop, ∀ x w, w ≠ 0 → 0 < tamingForm α 1 K x w (X x w) := by
  refine eventually_forall_of_chart fun x₀ => ?_
  obtain ⟨K, hK, h⟩ := hX.exists_tamingForm_pos x₀
  have h1 := ((isOpen_extChartAt_target (I := 𝓡 3) x₀).mem_nhds (mem_extChartAt_target x₀))
  have h2 := (continuousOn_chartCoeff hα hX.toIsInvariantStructure x₀).continuousAt h1
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (h2.tendsto.comp tendsto_snd)).eventually
    (eventually_coeffForm_le (coeffForm_chartCoeff_pos h)), tendsto_fst.eventually
      (eventually_ge_atTop K), tendsto_snd.eventually h1] with p h3 hp hz w x hw
  refine lt_of_lt_of_le ?_ (add_le_add_right (mul_le_mul_of_nonneg_right hp
    (hX.extDeriv_nonneg _ _)) _)
  refine lt_of_lt_of_eq ?_ (tamingForm_lineChange K hz w).symm
  exact pos_of_mul_pos_right ((coeffForm_chartCoeff_pos h w fun h0 =>
    hw (by rw [h0, map_zero])).trans_le (h3 w)) zero_le_two

/-- **Uniform taming**: `ds ∧ α + K dα` is positive on complex lines, for all large `n`. -/
theorem exists_forall_tamingForm_le {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hX : IsTamedStructure α X) (hlim : TendstoStructure α X α' X') : ∃ K, 0 < K ∧
    (∀ x w, w ≠ 0 → 0 < tamingForm α 1 K x w (X x w)) ∧ ∀ᶠ n in atTop, ∀ x w,
      tamingForm α 1 K x w (X x w) ≤ 2 * tamingForm (α' n) 1 K x w (X' n x w) := by
  obtain ⟨K, hK0, hK⟩ := ((eventually_gt_atTop 0).and (hX.eventually_tamingForm_pos hα)).exists
  refine ⟨K, hK0, hK, eventually_forall_of_chart fun x₀ => ?_⟩
  have h1 := ((isOpen_extChartAt_target (I := 𝓡 3) x₀).mem_nhds (mem_extChartAt_target x₀))
  have h2 := ((continuousOn_chartCoeff hα hX.toIsInvariantStructure x₀).continuousAt
    h1).tendsto.comp (tendsto_snd (f := atTop (α := ℕ)))
  have h3 {E : Type} [NormedAddCommGroup E] {F : ℕ → Space → E} {f : Space → E}
      (hF : TendstoLocallyUniformlyOn F f atTop (extChartAt (𝓡 3) x₀).target)
      (hf : ContinuousOn f (extChartAt (𝓡 3) x₀).target) : Tendsto (fun p : ℕ × Space => F p.1 p.2)
        (atTop ×ˢ 𝓝 (extChartAt (𝓡 3) x₀ x₀)) (𝓝 (f (extChartAt (𝓡 3) x₀ x₀))) := by
    refine ((hf.continuousAt h1).tendsto.comp tendsto_snd).congr_uniformity ?_
    have := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hF _ (mem_extChartAt_target x₀)
    rwa [(isOpen_extChartAt_target x₀).nhdsWithin_eq (mem_extChartAt_target x₀)] at this
  have h3 : Tendsto (fun p : ℕ × Space => chartCoeff (α' p.1) (X' p.1) x₀ p.2)
      (atTop ×ˢ 𝓝 (extChartAt (𝓡 3) x₀ x₀)) (𝓝 (chartCoeff α X x₀ (extChartAt (𝓡 3) x₀ x₀))) :=
    (h3 (hlim.tendsto_form x₀) (hα x₀).continuousOn).prodMk_nhds
      ((h3 (hlim.tendsto_extDeriv x₀) (hα.extDeriv x₀).continuousOn).prodMk_nhds
        (h3 (hlim.tendsto_structure x₀) (hX.contDiffOn x₀).continuousOn))
  filter_upwards [(h2.prodMk_nhds h3).eventually (eventually_coeffForm_le
    (coeffForm_chartCoeff_pos (hK x₀))), tendsto_snd.eventually h1] with p h4 hz w
  exact ((tamingForm_lineChange K hz w).trans_le (h4 w)).trans_eq
    (congrArg (2 * ·) (tamingForm_lineChange K hz w).symm)

end EmbeddedContact
