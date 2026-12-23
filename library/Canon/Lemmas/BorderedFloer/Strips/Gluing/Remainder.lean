/-
Increments with small values are absorbed by the linearisation.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# Absorption of increments with small values

The equation of a strip in a chart has first derivatives only linearly, so an increment whose
parameter and values are small moves it by its derivative up to a small multiple of the norm of
the increment, also when that norm is not small.  This is the hypothesis under which the zero of
the glued equation is unique, so every nearby curve is the glued one as soon as it is near in the
supremum.

## Main results

* `BorderedFloer.Strips.Gluing.exists_absorb_stripMap`: the estimate, with the derivative at the
  centre, for all points near the centre.
-/

open scoped ENNReal ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Metric Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [Fact (1 ≤ p)] in
/-- The Taylor remainder of the split expression at one point: the family of the derivatives
carries them linearly. -/
theorem norm_jetExpr_remainder_le {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} {ρ k : ℝ}
    (hk : k ≠ 0) {c₀ : P} {x : ℝ × ℝ}
    {a₁ : P × (Fin d → ℂ) → (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b₁ : P × (Fin d → ℂ) → (Fin d → ℂ)}
    (hpt : ∀ (w : P) (ju : TR.Jet d), (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
      TR.jetExpr a b x (c₀ + k • w, ju) = ju.2.1 + a₁ (w, ju.1) (TR.leadSlot ju) + b₁ (w, ju.1))
    {c e : P} {u v : TR.Jet d} {q h : P × (Fin d → ℂ)} (hq : (k⁻¹ • (c - c₀), u.1) = q)
    (hh : (k⁻¹ • e, v.1) = h) (hqρ : q ∈ ball (0 : P × (Fin d → ℂ)) ρ)
    (hqh : q + h ∈ ball (0 : P × (Fin d → ℂ)) ρ) (ha : DifferentiableAt ℝ a₁ q)
    (hb : DifferentiableAt ℝ b₁ q) {ε₁ ε₂ ε₃ : ℝ}
    (hA : ‖a₁ (q + h) - a₁ q - fderiv ℝ a₁ q h‖ ≤ ε₁) (hA' : ‖a₁ (q + h) - a₁ q‖ ≤ ε₂)
    (hB : ‖b₁ (q + h) - b₁ q - fderiv ℝ b₁ q h‖ ≤ ε₃) :
    ‖TR.jetExpr a b x (c + e, u + v) - TR.jetExpr a b x (c, u) -
        fderiv ℝ (TR.jetExpr a b x) (c, u) (e, v)‖ ≤ ε₁ * ‖u‖ + ε₂ * ‖v‖ + ε₃ := by
  subst hq hh
  have e₁ : k⁻¹ • (c + e - c₀) = k⁻¹ • (c - c₀) + k⁻¹ • e := by rw [← smul_add]; congr 1; abel
  have hu := hpt _ u hqρ
  have hv := hpt (k⁻¹ • (c + e - c₀)) (u + v) (by rw [e₁]; exact hqh)
  rw [smul_inv_smul₀ hk, add_sub_cancel] at hu hv
  rw [hu, hv, TR.fderiv_jetExpr_split hk hpt hqρ ha hb, e₁]
  set A := a₁ (k⁻¹ • (c - c₀), u.1)
  set A' := a₁ (k⁻¹ • (c - c₀) + k⁻¹ • e, (u + v).1)
  set B' := b₁ (k⁻¹ • (c - c₀) + k⁻¹ • e, (u + v).1)
  set DA := fderiv ℝ a₁ (k⁻¹ • (c - c₀), u.1) (k⁻¹ • e, v.1)
  set DB := fderiv ℝ b₁ (k⁻¹ • (c - c₀), u.1) (k⁻¹ • e, v.1)
  set B := b₁ (k⁻¹ • (c - c₀), u.1)
  rw [show (u + v).2.1 + A' (TR.leadSlot (u + v)) + B' - (u.2.1 + A (TR.leadSlot u) + B) -
      (v.2.1 + A (TR.leadSlot v) + DA (TR.leadSlot u) + DB) =
      (A' - A - DA) (TR.leadSlot u) + (A' - A) (TR.leadSlot v) + (B' - B - DB) by
    simp only [Prod.snd_add, Prod.fst_add, map_add, sub_apply]
    abel]
  refine norm_add₃_le.trans (add_le_add (add_le_add
    (ContinuousLinearMap.le_of_opNorm_le_of_le _ hA ?_)
    (ContinuousLinearMap.le_of_opNorm_le_of_le _ hA' ?_)) hB)
  · exact max_le ((norm_snd_le _).trans (norm_snd_le _)) (norm_fst_le _)
  · exact max_le ((norm_snd_le _).trans (norm_snd_le _)) (norm_fst_le _)

/-- An element of `L^p` dominated by three others. -/
theorem norm_le_of_ae_le_add₃ {α E E₁ E₂ E₃ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {f : Lp E p μ} {g₁ : Lp E₁ p μ} {g₂ : Lp E₂ p μ} {g₃ : Lp E₃ p μ} {c₁ c₂ c₃ : ℝ}
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖ + c₃ * ‖g₃ x‖) :
    ‖f‖ ≤ c₁ * ‖g₁‖ + c₂ * ‖g₂‖ + c₃ * ‖g₃‖ := by
  have hle := GLUB.Lp_norm_le_sum_of_ae_le (f := f) (c := ![c₁, c₂, c₃])
    (g := ![(Lp.memLp g₁).norm.toLp _, (Lp.memLp g₂).norm.toLp _, (Lp.memLp g₃).norm.toLp _])
    (fun i => by fin_cases i <;> simp [h₁, h₂, h₃]) (by
      filter_upwards [h, (Lp.memLp g₁).norm.coeFn_toLp, (Lp.memLp g₂).norm.coeFn_toLp,
        (Lp.memLp g₃).norm.coeFn_toLp] with x hx e₁ e₂ e₃
      simpa [Fin.sum_univ_three, e₁, e₂, e₃] using hx)
  simpa [Fin.sum_univ_three, Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def] using hle

/-- The rescaling is affine. -/
theorem rescale_add (c₀ : P) (k : ℝ) (z e : P × TR.StripSections d p) :
    TR.rescale c₀ k (z + e) = TR.rescale c₀ k z + TR.rescaleDeriv k e := by
  refine Prod.ext ?_ rfl
  show k⁻¹ • (z.1 + e.1 - c₀) = k⁻¹ • (z.1 - c₀) + k⁻¹ • e.1
  rw [← smul_add, add_sub_right_comm]

/-- One bound for two linear maps. -/
theorem exists_bound_pair {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (L₁ : E →L[ℝ] F) (L₂ : E →L[ℝ] G) :
    ∃ C ≥ 0, ∀ e, ‖L₁ e‖ ≤ C * ‖e‖ ∧ ‖L₂ e‖ ≤ C * ‖e‖ :=
  ⟨max ‖L₁‖ ‖L₂‖, le_max_of_le_left (norm_nonneg L₁), fun e =>
    ⟨L₁.le_of_opNorm_le (le_max_left _ _) e, L₂.le_of_opNorm_le (le_max_right _ _) e⟩⟩

variable [FiniteDimensional ℝ P]

/-- The remainder of the equation, pointwise on jets. -/
theorem coeFn_stripMap_sub_sub (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ R : ℝ}
    {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} (hab : TR.IsSmoothStripCoeff U ρ R a b)
    {z e : P × TR.StripSections d p} (hz : z ∈ TR.stripDomain U ρ)
    (hze : z + e ∈ TR.stripDomain U ρ) :
    ⇑(TR.stripMap a b (z + e) - TR.stripMap a b z - fderiv ℝ (TR.stripMap a b) z e)
      =ᵐ[volume.restrict strip] fun x => TR.jetExpr a b x ((z + e).1, CR.jet (z + e).2 x) -
        TR.jetExpr a b x (z.1, CR.jet z.2 x) -
        fderiv ℝ (TR.jetExpr a b x) (z.1, CR.jet z.2 x) (e.1, CR.jet e.2 x) :=
  (Lp.coeFn_sub _ _).trans (((Lp.coeFn_sub _ _).trans ((hab.stripMap_ae hp hp' hze).sub
    (hab.stripMap_ae hp hp' hz))).sub (hab.fderiv_stripMap_ae hp hp' hz e))

omit [FiniteDimensional ℝ P] in
/-- Points whose rescaled parameter and values are in the ball lie in the domain. -/
theorem mem_stripDomain_of_rescale (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ k : ℝ} (hk : k ≠ 0)
    (hρ : 0 < ρ) {c₀ : P}
    (hin : ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
      (c₀ + k • w.1, w.2) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ)
    {y : P × TR.StripSections d p} (hy : ‖TR.paramEval hp hp' (TR.rescale c₀ k y)‖ < ρ) :
    y ∈ TR.stripDomain U ρ := by
  have hx : ∀ x, ‖k⁻¹ • (y.1 - c₀)‖ ≤ ‖TR.paramEval hp hp' (TR.rescale c₀ k y)‖ ∧
      ‖CR.rep y.2 (TR.stripClamp x)‖ ≤ ‖TR.paramEval hp hp' (TR.rescale c₀ k y)‖ := fun x => by
    have h := (TR.paramEval hp hp' (TR.rescale c₀ k y)).norm_coe_le_norm x
    rw [TR.paramEval_apply] at h
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  refine (TR.mem_stripDomain_iff hp hp').2 ⟨?_, lt_of_le_of_lt
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => (hx x).2) hy⟩
  have h := (hin (k⁻¹ • (y.1 - c₀), 0) (by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]
    exact max_lt ((hx 0).1.trans_lt hy) hρ)).1
  simpa [smul_inv_smul₀ hk] using h

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The parameter and the section at the centre of the rescaling. -/
theorem norm_paramEval_rescale_self [NormedSpace ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤) (k : ℝ)
    (z₀ : P × TR.StripSections d p) :
    ‖TR.paramEval hp hp' (TR.rescale z₀.1 k z₀)‖ ≤ ‖TR.stripEval hp hp' z₀.2‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_
  rw [TR.paramEval_apply]
  refine max_le ?_ (TR.norm_rep_le_stripEval hp hp' _ _)
  simp [TR.rescale]

/-- The remainder of the equation through coefficients that split, for an increment whose values
are at most `m`. -/
theorem norm_remainder_le_of_split (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ R r k T m ε M : ℝ}
    {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}
      (hab : TR.IsSmoothStripCoeff U ρ R a b) (hk : k ≠ 0)
    (hrρ : r < ρ) (hε : 0 ≤ ε) (hM : 0 ≤ M) {c₀ : P}
    {a₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ)}
    (ha : IsSmoothFibreFamily a₁ ρ) (hb : IsSmoothFibreFamily b₁ ρ)
    (hfar : ∀ x ∈ strip, x ∉ TR.timeBox T → ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0)
    (hpt : ∀ x ∈ strip, ∀ (w : P) (ju : TR.Jet d), (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
      TR.jetExpr a b x (c₀ + k • w, ju) =
        ju.2.1 + a₁ x (w, ju.1) (TR.leadSlot ju) + b₁ x (w, ju.1))
    (hbd : ∀ x, ∀ q h : P × (Fin d → ℂ), q ∈ closedBall 0 r → q + h ∈ closedBall 0 r → ‖h‖ ≤ m →
      ‖a₁ x (q + h) - a₁ x q‖ ≤ M * ‖h‖ ∧
      ‖a₁ x (q + h) - a₁ x q - fderiv ℝ (a₁ x) q h‖ ≤ ε * ‖h‖ ∧
      ‖b₁ x (q + h) - b₁ x q - fderiv ℝ (b₁ x) q h‖ ≤ ε * ‖h‖)
    {ℓ : P × TR.StripSections d p →L[ℝ] Lp (P × (Fin d → ℂ)) p (volume.restrict strip)}
    (hℓ : ∀ z, ℓ z =ᵐ[volume.restrict strip]
      fun x => ((TR.timeBox T).indicator (fun _ => z.1) x, CR.rep z.2 x))
    {z e : P × TR.StripSections d p} (hz : z ∈ TR.stripDomain U ρ)
    (hze : z + e ∈ TR.stripDomain U ρ) (hzr : ‖TR.paramEval hp hp' (TR.rescale c₀ k z)‖ ≤ r)
    (hzer : ‖TR.paramEval hp hp' (TR.rescale c₀ k (z + e))‖ ≤ r)
    (hem : ‖TR.paramEval hp hp' (TR.rescaleDeriv k e)‖ ≤ m) :
    ‖TR.stripMap a b (z + e) - TR.stripMap a b z - fderiv ℝ (TR.stripMap a b) z e‖ ≤
      ε * ‖TR.paramEval hp hp' (TR.rescaleDeriv k e)‖ * ‖z.2‖ + M * m * ‖e.2‖ +
        ε * ‖ℓ (TR.rescaleDeriv k e)‖ := by
  have hm : 0 ≤ m := (norm_nonneg _).trans hem
  refine norm_le_of_ae_le_add₃ (g₁ := CR.jet z.2) (g₂ := CR.jet e.2)
    (g₃ := ℓ (TR.rescaleDeriv k e)) (by positivity) (by positivity) hε ?_
  filter_upwards [coeFn_stripMap_sub_sub hp hp' hab hz hze,
    TR.ae_jet_mem_ball hp hp' (hzr.trans_lt hrρ), hℓ (TR.rescaleDeriv k e), CR.rep_ae_eq e.2,
    Lp.coeFn_add (CR.jet z.2) (CR.jet e.2)] with x hTx hx hl hre hadd
  have hje : CR.jet (z + e).2 x = CR.jet z.2 x + CR.jet e.2 x := hadd
  obtain ⟨q, hq⟩ : ∃ q : P × (Fin d → ℂ), (k⁻¹ • (z.1 - c₀), (CR.jet z.2 x).1) = q := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : P × (Fin d → ℂ), (k⁻¹ • e.1, (CR.jet e.2 x).1) = h := ⟨_, rfl⟩
  have hqev : TR.paramEval hp hp' (TR.rescale c₀ k z) x = q := hx.2.1.trans hq
  have hevh : TR.paramEval hp hp' (TR.rescaleDeriv k e) x = h := by
    rw [TR.paramEval_apply, TR.stripClamp_of_mem hx.1]
    rw [← hhdef]
    exact Prod.ext rfl hre.symm
  have hqe : TR.paramEval hp hp' (TR.rescale c₀ k (z + e)) x = q + h := by
    rw [← hqev, ← hevh, ← BoundedContinuousFunction.add_apply, ← map_add, rescale_add]
  have hq₁ : q ∈ closedBall (0 : P × (Fin d → ℂ)) r := mem_closedBall_zero_iff.2
    (hqev ▸ (BoundedContinuousFunction.norm_coe_le_norm _ x).trans hzr)
  have hq₂ : q + h ∈ closedBall (0 : P × (Fin d → ℂ)) r := mem_closedBall_zero_iff.2
    (hqe ▸ (BoundedContinuousFunction.norm_coe_le_norm _ x).trans hzer)
  have hh : ‖h‖ ≤ ‖TR.paramEval hp hp' (TR.rescaleDeriv k e)‖ :=
    hevh ▸ BoundedContinuousFunction.norm_coe_le_norm _ x
  have hqball : q ∈ ball (0 : P × (Fin d → ℂ)) ρ := closedBall_subset_ball hrρ hq₁
  have hqeball : q + h ∈ ball (0 : P × (Fin d → ℂ)) ρ := closedBall_subset_ball hrρ hq₂
  obtain ⟨hA', hA, hB⟩ := hbd x q h hq₁ hq₂ (hh.trans hem)
  -- the remainder of the part of order zero is seen by the cut off parameter
  have hB' : ‖b₁ x (q + h) - b₁ x q - fderiv ℝ (b₁ x) q h‖ ≤
      ε * ‖ℓ (TR.rescaleDeriv k e) x‖ := by
    by_cases hxb : x ∈ TR.timeBox T
    · rw [hl, indicator_of_mem hxb, show ((TR.rescaleDeriv k e).1,
        CR.rep (TR.rescaleDeriv k e).2 x) = h from
          hhdef ▸ Prod.ext rfl hre.symm]
      exact hB
    · have hev : b₁ x =ᶠ[𝓝 q] fun _ => 0 :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hqball) (hfar x hx.1 hxb)
      rw [hfar x hx.1 hxb _ hqball, hfar x hx.1 hxb _ hqeball, hev.fderiv_eq]
      simp only [sub_self, fderiv_fun_const, Pi.zero_apply, zero_apply, norm_zero]
      positivity
  rw [hje] at hTx
  exact (congrArg norm hTx).trans_le (norm_jetExpr_remainder_le hk (hpt x hx.1) hq hhdef hqball
    hqeball (ha.hasFDerivAt x hqball).differentiableAt (hb.hasFDerivAt x hqball).differentiableAt
    (hA.trans (mul_le_mul_of_nonneg_left hh hε))
    (hA'.trans (mul_le_mul_of_nonneg_left (hh.trans hem) hM)) hB')

omit [FiniteDimensional ℝ P] in
/-- The points near the centre keep their rescaled values below a bound. -/
theorem eventually_norm_rescale_lt (hp : 2 < p) (hp' : p ≠ ⊤) {k r C : ℝ} (hC : 0 ≤ C)
    {z₀ : P × TR.StripSections d p}
    (hCe : ∀ e : P × TR.StripSections d p,
      ‖TR.paramEval hp hp' (TR.rescaleDeriv k e)‖ ≤ C * ‖e‖)
    (h₀ : ‖TR.paramEval hp hp' (TR.rescale z₀.1 k z₀)‖ < r) :
    ∀ᶠ z in 𝓝 z₀, ‖TR.paramEval hp hp' (TR.rescale z₀.1 k z)‖ < r := by
  have hC1 : 0 < C + 1 := by linarith
  refine eventually_of_mem (ball_mem_nhds z₀ (div_pos (sub_pos.2 h₀) hC1)) fun z hz => ?_
  rw [show z = z₀ + (z - z₀) by rw [add_sub_cancel], rescale_add, map_add]
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ hC1] at hz
  refine (norm_add_le _ _).trans_lt ?_
  linarith [hCe (z - z₀), mul_add ‖z - z₀‖ C 1, mul_comm C ‖z - z₀‖, norm_nonneg (z - z₀)]

omit [FiniteDimensional ℝ P] in
/-- An increment with small parameter and values has small rescaled values. -/
theorem norm_paramEval_rescaleDeriv_le (hp : 2 < p) (hp' : p ≠ ⊤) {k m : ℝ} (hk : 0 < k)
    (hm : 0 ≤ m) {e : P × TR.StripSections d p} (he₁ : ‖e.1‖ ≤ min 1 k * m)
    (he₂ : ∀ x, ‖CR.rep e.2 x‖ ≤ min 1 k * m) :
    ‖TR.paramEval hp hp' (TR.rescaleDeriv k e)‖ ≤ m := by
  refine (BoundedContinuousFunction.norm_le hm).2 fun x => ?_
  rw [TR.paramEval_apply]
  refine max_le ?_ ((he₂ _).trans (mul_le_of_le_one_left hm (min_le_left _ _)))
  show ‖k⁻¹ • e.1‖ ≤ m
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hk, inv_mul_le_iff₀ hk]
  exact he₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The arithmetic of the remainder. -/
theorem bound_combine {ε C M m κ A B v w n z : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hn : 0 ≤ n) (h₁ : A ≤ C * n) (h₂ : B ≤ C * n) (hz₂ : v ≤ z + 1)
    (hz₃ : w ≤ n) (hMm : M * m ≤ κ / 2) (hεC : ε * (C * (z + 2)) ≤ κ / 2) :
    ε * A * v + M * m * w + ε * B ≤ κ * n :=
  calc ε * A * v + M * m * w + ε * B ≤ ε * (C * n) * (z + 1) + κ / 2 * n + ε * (C * n) :=
        add_le_add (add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hε) hz₂ hv (mul_nonneg hε (mul_nonneg hC hn)))
          (mul_le_mul hMm hz₃ hw (by linarith))) (mul_le_mul_of_nonneg_left h₂ hε)
    _ = ε * (C * (z + 2)) * n + κ / 2 * n := by ring
    _ ≤ κ / 2 * n + κ / 2 * n := add_le_add_left (mul_le_mul_of_nonneg_right hεC hn) _
    _ = κ * n := by ring

/-- The Taylor remainder at the points near one point, for increments with small values. -/
theorem exists_remainder_stripMap (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ R : ℝ}
    {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} (hab : TR.IsSmoothStripCoeff U ρ R a b)
    {z₀ : P × TR.StripSections d p} (hz₀ : z₀ ∈ TR.stripDomain U ρ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ m > 0, ∀ᶠ z in 𝓝 z₀, ∀ e : P × TR.StripSections d p, ‖e.1‖ ≤ m →
      (∀ x, ‖CR.rep e.2 x‖ ≤ m) →
      ‖TR.stripMap a b (z + e) - TR.stripMap a b z - fderiv ℝ (TR.stripMap a b) z e‖ ≤
        κ * ‖e‖ := by
  obtain ⟨hc₀, hξ₀⟩ := (TR.mem_stripDomain_iff hp hp').1 hz₀
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hab.isOpen z₀.1 hc₀
  have hρ := hab.radius_pos
  obtain ⟨k, hk, hkρ⟩ : ∃ k, 0 < k ∧ k * ρ = δ :=
    ⟨δ / ρ, div_pos hδ hρ, div_mul_cancel₀ δ hρ.ne'⟩
  have hin : ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
      (z₀.1 + k • w.1, w.2) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ := by
    intro w hw
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw
    refine ⟨hδU ?_, mem_ball_zero_iff.2 hw.2⟩
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk, ← hkρ]
    exact mul_lt_mul_of_pos_left hw.1 hk
  obtain ⟨a₁, b₁, ha, hb, hfar, hpt⟩ := TR.exists_split_families hab hin
  obtain ⟨ℓ, hℓ⟩ := TR.exists_paramLift (P := P) (d := d) (p := p) |R|
  obtain ⟨r, hrξ, hrρ⟩ := exists_between hξ₀
  have hr'ρ : (r + ρ) / 2 < ρ := by linarith
  obtain ⟨M, hM, hMa⟩ := ha.norm_sub_le hr'ρ
  obtain ⟨C, hC, hCe⟩ := exists_bound_pair
    ((TR.paramEval (P := P) (d := d) (p := p) hp hp').comp (TR.rescaleDeriv k))
    (ℓ.comp (TR.rescaleDeriv k))
  set ε := κ / (2 * (C * (‖z₀‖ + 2) + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨δa, hδa, hra⟩ := ha.norm_remainder_le hr'ρ hε
  obtain ⟨δb, hδb, hrb⟩ := hb.norm_remainder_le hr'ρ hε
  set m := min (min δa δb / 2) (min ((ρ - r) / 2) (κ / (2 * (M + 1))))
  have hm : 0 < m := lt_min (half_pos (lt_min hδa hδb)) (lt_min (by linarith) (by positivity))
  refine ⟨min 1 k * m, mul_pos (lt_min one_pos hk) hm, ?_⟩
  have hmem : ∀ᶠ z in 𝓝 z₀, ‖TR.paramEval hp hp' (TR.rescale z₀.1 k z)‖ < r := by
    exact eventually_norm_rescale_lt hp hp' hC (fun e => (hCe e).1)
      ((norm_paramEval_rescale_self hp hp' k z₀).trans_lt hrξ)
  filter_upwards [hmem, continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖z₀‖))]
    with z hz hzn e he₁ he₂
  have hem := norm_paramEval_rescaleDeriv_le hp hp' hk hm.le he₁ he₂
  have hze : ‖TR.paramEval hp hp' (TR.rescale z₀.1 k (z + e))‖ ≤ (r + ρ) / 2 := by
    rw [rescale_add, map_add]
    refine (norm_add_le _ _).trans ?_
    linarith [show m ≤ (ρ - r) / 2 from (min_le_right _ _).trans (min_le_left _ _)]
  have hmδ : m < min δa δb :=
    (min_le_left _ _).trans_lt (half_lt_self (lt_min hδa hδb))
  refine (norm_remainder_le_of_split hp hp' hab hk.ne' hr'ρ hε.le hM ha hb hfar hpt
    (fun x q h hq hqh hh => ⟨hMa x q h h hq hqh fun _ _ => rfl,
      hra x q h h hq hqh ((hh.trans_lt hmδ).trans_le (min_le_left _ _)) fun _ _ => rfl,
      hrb x q h h hq hqh ((hh.trans_lt hmδ).trans_le (min_le_right _ _)) fun _ _ => rfl⟩) hℓ
    (mem_stripDomain_of_rescale hp hp' hk.ne' hρ hin (hz.trans hrρ))
    (mem_stripDomain_of_rescale hp hp' hk.ne' hρ hin (hze.trans_lt hr'ρ))
    (hz.le.trans (by linarith)) hze hem).trans ?_
  have hMm : M * m ≤ κ / 2 := by
    calc M * m ≤ (M + 1) * (κ / (2 * (M + 1))) :=
          mul_le_mul (by linarith) ((min_le_right _ _).trans (min_le_right _ _)) hm.le
            (by linarith)
      _ = κ / 2 := by field_simp
  have hεC : ε * (C * (‖z₀‖ + 2)) ≤ κ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hκ.le (mul_nonneg hC (add_nonneg (norm_nonneg z₀) zero_le_two))]
  have hz₂ : ‖z.2‖ ≤ ‖z₀‖ + 1 := (norm_snd_le z).trans (le_of_lt hzn)
  obtain ⟨h₁, h₂⟩ := hCe e
  exact bound_combine hε.le hC hκ.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h₁ h₂ hz₂
    (norm_snd_le e) hMm hεC

set_option maxSynthPendingDepth 3 in
/-- **Absorption.**  Near a point of the domain, an increment with small parameter and values
changes the equation of a strip by the derivative at that point up to a small multiple of its
norm. -/
theorem exists_absorb_stripMap (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ R : ℝ}
    {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} (hab : TR.IsSmoothStripCoeff U ρ R a b)
    {z₀ : P × TR.StripSections d p} (hz₀ : z₀ ∈ TR.stripDomain U ρ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ m > 0, ∀ᶠ z in 𝓝 z₀, ∀ e : P × TR.StripSections d p, ‖e.1‖ ≤ m →
      (∀ x, ‖CR.rep e.2 x‖ ≤ m) →
      ‖TR.stripMap a b (z + e) - TR.stripMap a b z - fderiv ℝ (TR.stripMap a b) z₀ e‖ ≤
        κ * ‖e‖ := by
  obtain ⟨m, hm, h⟩ := exists_remainder_stripMap hp hp' hab hz₀ (half_pos hκ)
  have ho := TR.isOpen_stripDomain (d := d) hp hp' hab.isOpen ρ
  have hcont := ((hab.contDiffOn_stripMap hp hp').continuousOn_fderiv_of_isOpen ho
    (by simp)).continuousAt (ho.mem_nhds hz₀)
  refine ⟨m, hm, ?_⟩
  have hfd : ∀ᶠ z in 𝓝 z₀,
      ‖fderiv ℝ (TR.stripMap a b) z - fderiv ℝ (TR.stripMap a b) z₀‖ ≤ κ / 2 :=
    (hcont.sub continuousAt_const).norm.eventually (ge_mem_nhds
      (show ‖fderiv ℝ (TR.stripMap a b) z₀ - fderiv ℝ (TR.stripMap a b) z₀‖ < κ / 2 by
      rw [sub_self, norm_zero]; exact half_pos hκ))
  filter_upwards [h, hfd]
    with z hz hfd e he₁ he₂
  calc ‖TR.stripMap a b (z + e) - TR.stripMap a b z - fderiv ℝ (TR.stripMap a b) z₀ e‖ =
        ‖(TR.stripMap a b (z + e) - TR.stripMap a b z - fderiv ℝ (TR.stripMap a b) z e) +
          (fderiv ℝ (TR.stripMap a b) z - fderiv ℝ (TR.stripMap a b) z₀) e‖ := by
        rw [sub_apply, sub_add_sub_cancel]
    _ ≤ κ / 2 * ‖e‖ + κ / 2 * ‖e‖ := (norm_add_le _ _).trans
        (add_le_add (hz e he₁ he₂) (ContinuousLinearMap.le_of_opNorm_le _ hfd _))
    _ = κ * ‖e‖ := by ring

end BorderedFloer.Strips.Gluing
