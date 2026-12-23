/-
The map of a quasilinear first order expression between Banach spaces, and its Taylor estimates.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearRemainder
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Quasilinear maps from a space of one-jets to `L^p`

A normed space `W` with three continuous linear maps `val`, `ds`, `dt` to `L^p`, the first of
which is also bounded almost everywhere by a multiple of the norm, stands for a Sobolev space
continuously embedded in the bounded functions.  For coefficients `a`, `b` the map
`w ↦ ds w + a(·, w) dt w + b(·, w)` is studied on the functions with values in a ball: it is
approximated by its linearisation with an error that is small times the increment, and, for one
increment, an increment small in the supremum suffices.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace FloerAnalysis.GLUB

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ V] in
/-- An element of `L^p` bounded almost everywhere by a combination of the norms of elements of
`L^p` has norm at most the combination of their norms. -/
theorem Lp_norm_le_sum_of_ae_le {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    {f : Lp E p μ} {c : ι → ℝ} {g : ι → Lp V p μ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ ∑ i, c i * ‖g i ω‖) : ‖f‖ ≤ ∑ i, c i * ‖g i‖ := by
  set G : ι → Lp ℝ p μ := fun i => c i • (Lp.memLp (g i)).norm.toLp _
  have hG : ∀ᵐ ω ∂μ, ∀ i, G i ω = c i * ‖g i ω‖ := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [Lp.coeFn_smul (c i) ((Lp.memLp (g i)).norm.toLp _),
      (Lp.memLp (g i)).norm.coeFn_toLp] with ω h₁ h₂
    simp only [G, h₁, Pi.smul_apply, h₂, smul_eq_mul]
  have hn : ∀ i, ‖G i‖ = c i * ‖g i‖ := fun i => by
    simp only [G, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc i), Lp.norm_toLp, eLpNorm_norm]
    rfl
  calc ‖f‖ ≤ ‖∑ i, G i‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [h, hG, Lp.coeFn_finsetSum Finset.univ G] with ω h₁ h₂ h₃
        rw [h₃, Finset.sum_apply]
        exact h₁.trans ((Finset.sum_congr rfl fun i _ => (h₂ i).symm).trans_le (le_abs_self _))
    _ ≤ ∑ i, ‖G i‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun i _ => hn i

/-- Operators applied to vectors, both depending measurably on a parameter. -/
theorem aestronglyMeasurable_operator_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Ω → V →L[ℝ] G} {g : Ω → V} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (fun ω => f ω (g ω)) μ :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hf.prodMk hg)

variable (μ p V W) in
/-- Three continuous linear maps of `W` to `L^p`, for the value and the two first derivatives,
the value being bounded almost everywhere by a multiple of the norm. -/
structure Jets where
  /-- The value. -/
  val : W →L[ℝ] Lp V p μ
  /-- The derivative in the first variable. -/
  ds : W →L[ℝ] Lp V p μ
  /-- The derivative in the second variable. -/
  dt : W →L[ℝ] Lp V p μ
  /-- The constant of the embedding into the bounded functions. -/
  supConst : ℝ
  supConst_nonneg : 0 ≤ supConst
  ae_norm_val_le : ∀ w, ∀ᵐ ω ∂μ, ‖val w ω‖ ≤ supConst * ‖w‖

variable (μ p V) in
/-- Coefficients of a quasilinear expression with the bounds that its estimates use, on the
closed ball of radius `radius`. -/
structure Coefficients where
  /-- The coefficient of the derivative in the second variable. -/
  a : Ω → V → V →L[ℝ] V
  /-- The term of order zero. -/
  b : Ω → V → V
  /-- The derivative of `a` in the value. -/
  Da : Ω → V → V →L[ℝ] V →L[ℝ] V
  /-- The derivative of `b` in the value. -/
  Db : Ω → V → V →L[ℝ] V
  /-- The radius of the ball on which the bounds hold. -/
  radius : ℝ
  /-- The bound. -/
  bound : ℝ
  radius_pos : 0 < radius
  bound_nonneg : 0 ≤ bound
  ae_hasFDeriv_a : ∀ᵐ ω ∂μ, ∀ z ∈ closedBall (0 : V) radius,
    HasFDerivWithinAt (a ω) (Da ω z) (closedBall 0 radius) z
  ae_hasFDeriv_b : ∀ᵐ ω ∂μ, ∀ z ∈ closedBall (0 : V) radius,
    HasFDerivWithinAt (b ω) (Db ω z) (closedBall 0 radius) z
  ae_bound : ∀ᵐ ω ∂μ, ∀ z ∈ closedBall (0 : V) radius,
    ‖a ω z‖ ≤ bound ∧ ‖Da ω z‖ ≤ bound ∧ ‖Db ω z‖ ≤ bound
  ae_lipschitz : ∀ᵐ ω ∂μ, ∀ z ∈ closedBall (0 : V) radius, ∀ z' ∈ closedBall (0 : V) radius,
    ‖Da ω z - Da ω z'‖ ≤ bound * ‖z - z'‖ ∧ ‖Db ω z - Db ω z'‖ ≤ bound * ‖z - z'‖
  aestronglyMeasurable_comp : ∀ x : Ω → V, AEStronglyMeasurable x μ →
    (∀ᵐ ω ∂μ, x ω ∈ closedBall (0 : V) radius) →
    AEStronglyMeasurable (fun ω => a ω (x ω)) μ ∧ AEStronglyMeasurable (fun ω => b ω (x ω)) μ ∧
      AEStronglyMeasurable (fun ω => Da ω (x ω)) μ ∧
        AEStronglyMeasurable (fun ω => Db ω (x ω)) μ
  memLp_b_zero : MemLp (fun ω => b ω 0) p μ

namespace Coefficients

variable (c : Coefficients μ p V) (J : Jets μ p V W)

/-- The values of `w` lie in the ball of the coefficients. -/
def InBall (w : W) : Prop :=
  ∀ᵐ ω ∂μ, J.val w ω ∈ closedBall (0 : V) c.radius

/-- The function `ds w + a(·, w) dt w + b(·, w)`. -/
noncomputable def opFun (w : W) (ω : Ω) : V :=
  quasilinear (c.a ω) (c.b ω) (J.val w ω) (J.ds w ω) (J.dt w ω)

/-- The linearisation at `w` of the quasilinear expression, applied to `δ`, as a function. -/
noncomputable def derivFun (w δ : W) (ω : Ω) : V :=
  quasilinearDeriv (c.a ω) (c.Da ω) (c.Db ω) (J.val w ω) (J.dt w ω)
    (J.val δ ω) (J.ds δ ω) (J.dt δ ω)

theorem memLp_opFun {w : W} (hw : c.InBall J w) : MemLp (c.opFun J w) p μ := by
  obtain ⟨ha, hb, -, -⟩ := c.aestronglyMeasurable_comp _ (Lp.aestronglyMeasurable _) hw
  refine (((Lp.memLp (J.ds w)).norm.add ((Lp.memLp (J.dt w)).norm.const_mul c.bound)).add
    ((Lp.memLp (J.val w)).norm.const_mul c.bound)).add c.memLp_b_zero.norm |>.mono'
      (((Lp.aestronglyMeasurable _).add
        (aestronglyMeasurable_operator_apply ha (Lp.aestronglyMeasurable _))).add hb) ?_
  filter_upwards [hw, c.ae_hasFDeriv_b, c.ae_bound] with ω hω hB hbd
  exact norm_quasilinear_le (convex_closedBall _ _) (fun z hz => (hbd z hz).1) hB
    (fun z hz => (hbd z hz).2.2) (mem_closedBall_self c.radius_pos.le) hω _ _

/-- The linearisation is bounded by the value and derivatives of its argument. -/
theorem ae_norm_derivFun_le {w : W} (hw : c.InBall J w) (δ : W) :
    ∀ᵐ ω ∂μ, ‖c.derivFun J w δ ω‖ ≤ ‖J.ds δ ω‖ + c.bound * ‖J.dt δ ω‖ +
      c.bound * (J.supConst * ‖δ‖) * ‖J.dt w ω‖ + c.bound * ‖J.val δ ω‖ := by
  filter_upwards [hw, c.ae_bound, J.ae_norm_val_le δ] with ω hω hbd hδ
  have hb := hbd _ hω
  refine norm_add₄_le.trans ?_
  gcongr
  · exact ContinuousLinearMap.le_of_opNorm_le _ hb.1 _
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hb.2.1 hδ (norm_nonneg _) c.bound_nonneg)) (norm_nonneg _))
  · exact ContinuousLinearMap.le_of_opNorm_le _ hb.2.2 _

theorem memLp_derivFun {w : W} (hw : c.InBall J w) (δ : W) : MemLp (c.derivFun J w δ) p μ := by
  obtain ⟨ha, -, hda, hdb⟩ := c.aestronglyMeasurable_comp _ (Lp.aestronglyMeasurable _) hw
  refine ((((Lp.memLp (J.ds δ)).norm.add ((Lp.memLp (J.dt δ)).norm.const_mul c.bound)).add
    ((Lp.memLp (J.dt w)).norm.const_mul (c.bound * (J.supConst * ‖δ‖)))).add
      ((Lp.memLp (J.val δ)).norm.const_mul c.bound)).mono' ?_ (c.ae_norm_derivFun_le J hw δ)
  exact (((Lp.aestronglyMeasurable _).add (aestronglyMeasurable_operator_apply ha (Lp.aestronglyMeasurable _))).add
    (aestronglyMeasurable_operator_apply
      (aestronglyMeasurable_operator_apply hda (Lp.aestronglyMeasurable _))
      (Lp.aestronglyMeasurable _))).add
      (aestronglyMeasurable_operator_apply hdb (Lp.aestronglyMeasurable _))

open Classical in
/-- The quasilinear map from `W` to `L^p`, zero where it is not defined. -/
noncomputable def op (w : W) : Lp V p μ :=
  if h : MemLp (c.opFun J w) p μ then h.toLp _ else 0

theorem coeFn_op {w : W} (hw : c.InBall J w) : c.op J w =ᵐ[μ] c.opFun J w := by
  rw [op, dif_pos (c.memLp_opFun J hw)]
  exact MemLp.coeFn_toLp _

/-- The linearisation at `w` as a continuous linear map of `W` to `L^p`. -/
noncomputable def deriv {w : W} (hw : c.InBall J w) : W →L[ℝ] Lp V p μ :=
  LinearMap.mkContinuous
    { toFun := fun δ => (c.memLp_derivFun J hw δ).toLp _
      map_add' := fun δ δ' => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add (J.val δ) (J.val δ'), Lp.coeFn_add (J.ds δ) (J.ds δ'),
          Lp.coeFn_add (J.dt δ) (J.dt δ')] with ω h₁ h₂ h₃
        simp only [derivFun, quasilinearDeriv, map_add, h₁, h₂, h₃, Pi.add_apply, add_apply]
        abel
      map_smul' := fun r δ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul r (J.val δ), Lp.coeFn_smul r (J.ds δ),
          Lp.coeFn_smul r (J.dt δ)] with ω h₁ h₂ h₃
        simp only [derivFun, quasilinearDeriv, map_smul, h₁, h₂, h₃, Pi.smul_apply, smul_apply,
          smul_add] }
    (‖J.ds‖ + c.bound * ‖J.dt‖ + c.bound * J.supConst * ‖J.dt w‖ + c.bound * ‖J.val‖)
    fun δ => by
      refine (Lp_norm_le_sum_of_ae_le
        (c := ![1, c.bound, c.bound * (J.supConst * ‖δ‖), c.bound])
        (g := ![J.ds δ, J.dt δ, J.dt w, J.val δ]) ?_ ?_).trans ?_
      · have := c.bound_nonneg
        have := J.supConst_nonneg
        intro i
        fin_cases i <;> simp <;> positivity
      · filter_upwards [c.ae_norm_derivFun_le J hw δ,
          MemLp.coeFn_toLp (c.memLp_derivFun J hw δ)] with ω h h'
        simpa [h', Fin.sum_univ_four] using h
      · have := c.bound_nonneg
        simp only [Fin.sum_univ_four, Matrix.cons_val, add_mul, one_mul]
        gcongr ?_ + ?_ + ?_ + ?_
        · exact J.ds.le_opNorm δ
        · rw [mul_assoc]; gcongr; exact J.dt.le_opNorm δ
        · exact le_of_eq (by ring)
        · rw [mul_assoc]; gcongr; exact J.val.le_opNorm δ

theorem coeFn_deriv {w : W} (hw : c.InBall J w) (δ : W) :
    c.deriv J hw δ =ᵐ[μ] c.derivFun J w δ :=
  MemLp.coeFn_toLp (c.memLp_derivFun J hw δ)

/-- Two increments with values at most `m`: the map minus its linearisation has a Lipschitz
constant that is small with `m` and with the derivative of the second increment. -/
theorem norm_op_sub_sub_deriv_le {ξ e e' : W} {m : ℝ} (hm : 0 ≤ m) (hξ : c.InBall J ξ)
    (he : c.InBall J (ξ + e)) (he' : c.InBall J (ξ + e'))
    (hem : ∀ᵐ ω ∂μ, ‖J.val e ω‖ ≤ m) (hem' : ∀ᵐ ω ∂μ, ‖J.val e' ω‖ ≤ m) :
    ‖c.op J (ξ + e) - c.op J (ξ + e') - c.deriv J hξ (e - e')‖ ≤
      c.bound * (m * ‖J.dt‖ + m * (J.supConst * ‖J.dt ξ‖ + ‖J.val‖) +
        J.supConst * ‖J.dt e'‖) * ‖e - e'‖ := by
  have hC := c.bound_nonneg
  have hK := J.supConst_nonneg
  refine (Lp_norm_le_sum_of_ae_le
    (c := ![c.bound * m, c.bound * m * (J.supConst * ‖e - e'‖), c.bound * m,
      c.bound * (J.supConst * ‖e - e'‖)])
    (g := ![J.dt (e - e'), J.dt ξ, J.val (e - e'), J.dt e']) ?_ ?_).trans ?_
  · intro i
    fin_cases i <;> simp <;> positivity
  · filter_upwards [Lp.coeFn_sub (c.op J (ξ + e) - c.op J (ξ + e')) (c.deriv J hξ (e - e')),
      Lp.coeFn_sub (c.op J (ξ + e)) (c.op J (ξ + e')), c.coeFn_op J he, c.coeFn_op J he',
      c.coeFn_deriv J hξ (e - e'), hξ, he, he', hem, hem', J.ae_norm_val_le (e - e'),
      c.ae_hasFDeriv_a, c.ae_hasFDeriv_b, c.ae_bound, c.ae_lipschitz,
      (J.val.map_add ξ e) ▸ Lp.coeFn_add (J.val ξ) (J.val e),
      (J.val.map_add ξ e') ▸ Lp.coeFn_add (J.val ξ) (J.val e'),
      (J.ds.map_add ξ e) ▸ Lp.coeFn_add (J.ds ξ) (J.ds e),
      (J.ds.map_add ξ e') ▸ Lp.coeFn_add (J.ds ξ) (J.ds e'),
      (J.dt.map_add ξ e) ▸ Lp.coeFn_add (J.dt ξ) (J.dt e),
      (J.dt.map_add ξ e') ▸ Lp.coeFn_add (J.dt ξ) (J.dt e'),
      (J.val.map_sub e e') ▸ Lp.coeFn_sub (J.val e) (J.val e'),
      (J.ds.map_sub e e') ▸ Lp.coeFn_sub (J.ds e) (J.ds e'),
      (J.dt.map_sub e e') ▸ Lp.coeFn_sub (J.dt e) (J.dt e')] with ω h₁ h₂ h₃ h₄ h₅ hx hxe hxe'
        hm₁ hm₂ hδ hA hB hbd hLip v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉
    rw [v₁] at hxe
    rw [v₂] at hxe'
    have key := norm_quasilinear_sub_sub_deriv_le (convex_closedBall _ _) hC hA
      (fun z hz => (hbd z hz).2.1) (fun z hz z' hz' => (hLip z hz z' hz').1) hB
      (fun z hz z' hz' => (hLip z hz z' hz').2) hx hxe hxe' hm₁ hm₂
      (J.ds ξ ω) (J.ds e ω) (J.ds e' ω) (J.dt ξ ω) (J.dt e ω) (J.dt e' ω)
    simp only [h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, opFun, derivFun, v₁, v₂, v₃, v₄, v₅, v₆,
      v₇, v₈, v₉, Pi.add_apply, Fin.sum_univ_four, Matrix.cons_val]
    rw [v₇, Pi.sub_apply] at hδ
    refine key.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hδ (mul_nonneg (mul_nonneg hC hm) (norm_nonneg
      (J.dt ξ ω)))
    have h₂ := mul_le_mul_of_nonneg_left hδ (mul_nonneg hC (norm_nonneg (J.dt e' ω)))
    linear_combination h₁ + h₂
  · simp only [Fin.sum_univ_four, Matrix.cons_val]
    have h₁ := mul_le_mul_of_nonneg_left (J.dt.le_opNorm (e - e')) (mul_nonneg hC hm)
    have h₂ := mul_le_mul_of_nonneg_left (J.val.le_opNorm (e - e')) (mul_nonneg hC hm)
    linear_combination h₁ + h₂

/-- One increment with values at most `m`: the Taylor remainder is at most a multiple of `m`
times the norm of the increment, however large that norm is. -/
theorem norm_op_add_sub_deriv_le {ξ e : W} {m : ℝ} (hm : 0 ≤ m) (hξ : c.InBall J ξ)
    (he : c.InBall J (ξ + e)) (hem : ∀ᵐ ω ∂μ, ‖J.val e ω‖ ≤ m) :
    ‖c.op J (ξ + e) - c.op J ξ - c.deriv J hξ e‖ ≤
      c.bound * (m * ‖J.dt‖ + m * (J.supConst * ‖J.dt ξ‖ + ‖J.val‖)) * ‖e‖ := by
  have h0 : ∀ᵐ ω ∂μ, ‖J.val (0 : W) ω‖ ≤ m := by
    filter_upwards [J.ae_norm_val_le 0] with ω hω
    simpa using hω.trans (by simpa using hm)
  simpa using c.norm_op_sub_sub_deriv_le J hm hξ he (by simpa using hξ) hem h0

end Coefficients

end FloerAnalysis.GLUB
