/-
Cut-offs under linearised quasilinear operators on two measure spaces.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.CutCommutator
import Canon.Lemmas.FloerAnalysis.TRI.Substitution

/-!
# Moving a linearisation between two measure spaces

Punctured strips glued at a neck have their own cylindrical measures.  A weighted move carries
jets from one to another: on a set `A` a change of variable `τ` changes the measure by a bounded
factor, values are composed with `τ` and derivatives are in addition multiplied by the bounded
ratio `ρ` of the two scales.  Cutting off and moving commutes with the linearisation up to the
slope of the cut-off and the distance of the two sections.  This follows from the estimate on one
measure space, applied to the pairs of sections read on the target.

## Main definitions

* `FloerAnalysis.IsWeightedMove`: the data of a weighted move.
* `FloerAnalysis.IsWeightedMove.pullJets`: the jets of the source read on the target.

## Main results

* `FloerAnalysis.IsWeightedMove.norm_deriv_sub_le`: the commutator with the linearisation.
-/

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis

open GLUB (Jets quasilinearDeriv)

variable {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {μ : Measure Ω}
  {μ₀ : Measure Ω₀} {A : Set Ω} {τ : Ω → Ω₀} {ρ : Ω → ℝ} {K : ℝ≥0} {p : ℝ≥0∞}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The constants of the commutator, combined. -/
private theorem combine_le {b η ε e δ k L B nv nt S D : ℝ} (hb : 0 ≤ b) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (he : 0 ≤ e) (hδ : 0 ≤ δ) (hk : 1 ≤ k) (hL : 0 ≤ L) (hB : 0 ≤ B) (hD₀ : 0 ≤ D)
    (hD : D ≤ B) (hv : nv ≤ 2 * k * L) (ht : nt ≤ 2 * k * L) (hS : S ≤ 2 * L) :
    b * (η * nv + (ε * nt + ε * S * D + ε * nv + S * e)) * δ +
        2 * k * (1 + L) * (1 + B) * ε * δ ≤
      (1 + b) * (8 * k * (1 + L) * (1 + B)) * (η + ε + e) * δ := by
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  set P := k * (1 + L) * (1 + B) with hP
  have hP₀ : 0 ≤ P := by positivity
  have q₁ : k * L ≤ P := by
    rw [hP, mul_assoc]
    gcongr
    nlinarith
  have q₂ : L * B ≤ P := by
    rw [hP, mul_assoc]
    exact le_trans (le_mul_of_one_le_left (by positivity) hk) (by gcongr <;> linarith)
  have q₃ : L ≤ P := (le_mul_of_one_le_left hL hk).trans q₁
  have h1 : η * nv + (ε * nt + ε * S * D + ε * nv + S * e) ≤
      η * (2 * P) + (ε * (2 * P) + ε * (2 * P) + ε * (2 * P) + 2 * P * e) := by
    have hSD : S * D ≤ 2 * P :=
      (mul_le_mul hS hD hD₀ (by positivity)).trans (by linarith)
    refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) hη) (add_le_add (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (by linarith) hε) ?_)
      (mul_le_mul_of_nonneg_left (by linarith) hε)) (mul_le_mul_of_nonneg_right (by linarith) he))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hSD hε
  have h2 : b * (η * nv + (ε * nt + ε * S * D + ε * nv + S * e)) ≤ b * (6 * P * (η + ε + e)) :=
    mul_le_mul_of_nonneg_left (h1.trans (by nlinarith [mul_nonneg hP₀ hη, mul_nonneg hP₀ he])) hb
  calc _ ≤ b * (6 * P * (η + ε + e)) * δ + 2 * P * ε * δ :=
        add_le_add (mul_le_mul_of_nonneg_right h2 hδ) (le_of_eq (by rw [hP]; ring))
    _ ≤ (1 + b) * (8 * k * (1 + L) * (1 + B)) * (η + ε + e) * δ := by
      rw [← add_mul, show 8 * k * (1 + L) * (1 + B) = 8 * P by rw [hP]; ring]
      refine mul_le_mul_of_nonneg_right ?_ hδ
      have s₁ : P * ε ≤ P * (η + ε + e) := mul_le_mul_of_nonneg_left (by linarith) hP₀
      have s₂ : 0 ≤ b * (P * (η + ε + e)) := by positivity
      have s₃ : 0 ≤ P * (η + ε + e) := by positivity
      linarith

/-- On the set `A` the map `τ` pushes `μ` to at most `K` times `μ₀`, and `ρ` is bounded by `K`. -/
structure IsWeightedMove (μ : Measure Ω) (μ₀ : Measure Ω₀) (A : Set Ω) (τ : Ω → Ω₀) (ρ : Ω → ℝ)
    (K : ℝ≥0) : Prop where
  measurableSet : MeasurableSet A
  measurable : Measurable τ
  map_le : Measure.map τ (μ.restrict A) ≤ (K : ℝ≥0∞) • μ₀
  measurable_ratio : Measurable ρ
  ae_abs_ratio_le : ∀ᵐ x ∂μ.restrict A, |ρ x| ≤ K

namespace IsWeightedMove

variable (h : IsWeightedMove μ μ₀ A τ ρ K)
include h

/-- What holds almost everywhere on the source holds almost everywhere at the moved points. -/
theorem ae_comp {P : Ω₀ → Prop} (hP : ∀ᵐ y ∂μ₀, P y) : ∀ᵐ x ∂μ, x ∈ A → P (τ x) :=
  (ae_restrict_iff' h.measurableSet).1 <| ae_of_ae_map h.measurable.aemeasurable
    ((Measure.absolutelyContinuous_of_le_smul h.map_le).ae_le hP)

/-- The constant of a move may be enlarged. -/
theorem mono {K' : ℝ≥0} (hK : K ≤ K') : IsWeightedMove μ μ₀ A τ ρ K' :=
  ⟨h.measurableSet, h.measurable, h.map_le.trans (Measure.le_iff.2 fun s _ => by
      simpa only [Measure.smul_apply, smul_eq_mul] using
        mul_le_mul' (ENNReal.coe_le_coe.2 hK) le_rfl),
    h.measurable_ratio, h.ae_abs_ratio_le.mono fun x hx => hx.trans (NNReal.coe_le_coe.2 hK)⟩

/-- Values move by composition. -/
theorem isSubstitution_val :
    IsSubstitution μ μ₀ A τ (fun _ => ContinuousLinearMap.id ℝ V) K 1 where
  measurableSet := h.measurableSet
  aemeasurable := h.measurable.aemeasurable
  map_le := h.map_le
  aestronglyMeasurable := aestronglyMeasurable_const
  ae_bound := .of_forall fun _ => ContinuousLinearMap.norm_id_le

/-- Derivatives are in addition multiplied by the ratio. -/
theorem isSubstitution_slope :
    IsSubstitution μ μ₀ A τ (fun x => ρ x • ContinuousLinearMap.id ℝ V) K K where
  measurableSet := h.measurableSet
  aemeasurable := h.measurable.aemeasurable
  map_le := h.map_le
  aestronglyMeasurable :=
    (h.measurable_ratio.stronglyMeasurable.smul_const _).aestronglyMeasurable
  ae_bound := h.ae_abs_ratio_le.mono fun x hx => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans hx

variable [Fact (1 ≤ p)] {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  (J₀ : Jets μ₀ p V W₀)

/-- The jets of the source read on the target, zero off the set of the move. -/
def pullJets : Jets μ p V W₀ where
  val := (substitution h.isSubstitution_val).comp J₀.val
  ds := (substitution h.isSubstitution_slope).comp J₀.ds
  dt := (substitution h.isSubstitution_slope).comp J₀.dt
  supConst := J₀.supConst
  supConst_nonneg := J₀.supConst_nonneg
  ae_norm_val_le w := by
    filter_upwards [coeFn_substitution (h.isSubstitution_val (V := V)) (J₀.val w),
      h.ae_comp (J₀.ae_norm_val_le w)] with x hx hb
    rw [ContinuousLinearMap.comp_apply, hx]
    by_cases hA : x ∈ A
    · simpa [substitutionFun, hA] using hb hA
    · simpa [substitutionFun, hA] using mul_nonneg J₀.supConst_nonneg (norm_nonneg w)

/-- The values of the moved jets. -/
theorem coeFn_pullJets (w : W₀) : ∀ᵐ x ∂μ,
    (h.pullJets J₀).val w x = A.indicator (fun x => J₀.val w (τ x)) x ∧
      (h.pullJets J₀).ds w x = A.indicator (fun x => ρ x • J₀.ds w (τ x)) x ∧
      (h.pullJets J₀).dt w x = A.indicator (fun x => ρ x • J₀.dt w (τ x)) x := by
  filter_upwards [coeFn_substitution (h.isSubstitution_val (V := V)) (J₀.val w),
    coeFn_substitution (h.isSubstitution_slope (V := V)) (J₀.ds w),
    coeFn_substitution (h.isSubstitution_slope (V := V)) (J₀.dt w)] with x h₁ h₂ h₃
  simp only [pullJets, ContinuousLinearMap.comp_apply, h₁, h₂, h₃, substitutionFun]
  exact ⟨rfl, rfl, rfl⟩

omit h in
/-- A substitution with factor `K` and field bounded by `1 + K` has norm at most `(1 + K) ^ 2`. -/
theorem norm_substitution_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Ω → E →L[ℝ] F} {C : ℝ≥0}
    (hM : IsSubstitution μ μ₀ A τ M K C) (hC : C ≤ 1 + K) :
    ‖(substitution hM : Lp E p μ₀ →L[ℝ] Lp F p μ)‖ ≤ (1 + K) ^ 2 := by
  have hexp : (K : ℝ) ^ (1 / p).toReal ≤ 1 + K := by
    have h1 : (1 / p).toReal ≤ 1 := by
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      simpa using ENNReal.inv_le_one.2 (Fact.out : 1 ≤ p)
    rcases le_total (K : ℝ) 1 with hK | hK
    · exact (Real.rpow_le_one K.coe_nonneg hK ENNReal.toReal_nonneg).trans
        (le_add_of_nonneg_right K.coe_nonneg)
    · exact (Real.rpow_le_rpow_of_exponent_le hK h1).trans (by rw [Real.rpow_one]; linarith)
  refine (LinearMap.mkContinuous_norm_le _ (by positivity) _).trans ?_
  rw [sq]
  exact mul_le_mul (by exact_mod_cast hC) hexp (Real.rpow_nonneg K.coe_nonneg _) (by positivity)

/-- The moved values and derivatives are bounded by a multiple of those of the source. -/
theorem norm_pullJets_le {L : ℝ} (hv : ‖J₀.val‖ ≤ L) (ht : ‖J₀.dt‖ ≤ L) :
    ‖(h.pullJets J₀).val‖ ≤ (1 + K) ^ 2 * L ∧ ‖(h.pullJets J₀).dt‖ ≤ (1 + K) ^ 2 * L := by
  refine ⟨(ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_substitution_le h.isSubstitution_val (by simp)) hv (norm_nonneg _) (by positivity)),
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_substitution_le h.isSubstitution_slope (by simp)) ht (norm_nonneg _) (by positivity))⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The values and derivatives of a section of the target plus those of a moved one. -/
def pairJets (J : Jets μ p V W) : Jets μ p V (W × W₀) where
  val := J.val.coprod (h.pullJets J₀).val
  ds := J.ds.coprod (h.pullJets J₀).ds
  dt := J.dt.coprod (h.pullJets J₀).dt
  supConst := J.supConst + J₀.supConst
  supConst_nonneg := add_nonneg J.supConst_nonneg J₀.supConst_nonneg
  ae_norm_val_le w := by
    filter_upwards [J.ae_norm_val_le w.1, (h.pullJets J₀).ae_norm_val_le w.2,
      Lp.coeFn_add (J.val w.1) ((h.pullJets J₀).val w.2)] with x h₁ h₂ h₃
    rw [ContinuousLinearMap.coprod_apply, h₃, Pi.add_apply, add_mul]
    exact norm_add_le_of_le
      (h₁.trans (mul_le_mul_of_nonneg_left (norm_fst_le w) J.supConst_nonneg))
      (h₂.trans (mul_le_mul_of_nonneg_left (norm_snd_le w) J₀.supConst_nonneg))

/-- Near coefficients have near linearisations, read on the target and cut off. -/
theorem norm_smul_deriv_sub_le (c : GLUB.Coefficients μ p V) (c₀ : GLUB.Coefficients μ₀ p V)
    {ξ₀ : W₀} (hξ₀ : c₀.InBall J₀ ξ₀) {χ : Ω → ℝ}
    (hχ : ∀ᵐ x ∂μ, |χ x| ≤ 1 ∧ (x ∉ A → χ x = 0)) {ε : ℝ} (hε : 0 ≤ ε)
    (hnear : ∀ᵐ x ∂μ, χ x ≠ 0 → ∀ z ∈ closedBall (0 : V) c₀.radius,
      ‖c.a x z - c₀.a (τ x) z‖ ≤ ε ∧ ‖c.Da x z - c₀.Da (τ x) z‖ ≤ ε ∧
        ‖c.Db x z - ρ x • c₀.Db (τ x) z‖ ≤ ε)
    {δ : W₀} {f g : Lp V p μ}
    (hf : f =ᵐ[μ] fun x => χ x • quasilinearDeriv (c.a x) (c.Da x) (c.Db x) (J₀.val ξ₀ (τ x))
      (ρ x • J₀.dt ξ₀ (τ x)) (J₀.val δ (τ x)) (ρ x • J₀.ds δ (τ x)) (ρ x • J₀.dt δ (τ x)))
    (hg : g =ᵐ[μ] fun x => χ x • ρ x • c₀.derivFun J₀ ξ₀ δ (τ x))
    {L B : ℝ} (hJ₀ : ‖J₀.val‖ ≤ L ∧ ‖J₀.dt‖ ≤ L ∧ J₀.supConst ≤ L) (hB : ‖J₀.dt ξ₀‖ ≤ B) :
    ‖f - g‖ ≤ 2 * (1 + K) ^ 2 * (1 + L) * (1 + B) * ε * ‖δ‖ := by
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans hJ₀.1
  have hB' : 0 ≤ B := (norm_nonneg _).trans hB
  obtain ⟨n₁, n₂⟩ := h.norm_pullJets_le J₀ hJ₀.1 hJ₀.2.1
  have n₃ : ‖(h.pullJets J₀).dt ξ₀‖ ≤ (1 + K) ^ 2 * B := by
    rw [pullJets, ContinuousLinearMap.comp_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hB (norm_nonneg _) (sq_nonneg _))
    exact norm_substitution_le _ (le_add_of_nonneg_left zero_le_one)
  refine (GLUB.Lp_norm_le_sum_of_ae_le (c := ![ε, ε * (L * ‖δ‖), ε])
    (g := ![(h.pullJets J₀).dt δ, (h.pullJets J₀).dt ξ₀, (h.pullJets J₀).val δ])
    (fun i => by fin_cases i <;> simp <;> positivity) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub f g, hf, hg, hnear, hχ, h.coeFn_pullJets J₀ ξ₀,
      h.coeFn_pullJets J₀ δ, h.ae_comp hξ₀, h.ae_comp (J₀.ae_norm_val_le δ)]
      with x e₁ e₂ e₃ hn hc hp hq hz hv
    simp only [Fin.sum_univ_three, Matrix.cons_val, e₁, Pi.sub_apply, e₂, e₃]
    rcases eq_or_ne (χ x) 0 with h0 | h0
    · simp only [h0, zero_smul, sub_zero, norm_zero]
      positivity
    have hA : x ∈ A := not_not.1 fun hA => h0 (hc.2 hA)
    obtain ⟨da, dDa, dDb⟩ := hn h0 _ (hz hA)
    have hv' : ‖J₀.val δ (τ x)‖ ≤ L * ‖δ‖ :=
      (hv hA).trans (mul_le_mul_of_nonneg_right hJ₀.2.2 (norm_nonneg δ))
    rw [hp.2.2, hq.1, hq.2.2, indicator_of_mem hA, indicator_of_mem hA, indicator_of_mem hA,
      GLUB.Coefficients.derivFun, quasilinearDeriv, quasilinearDeriv, ← smul_sub, norm_smul,
      Real.norm_eq_abs]
    set z := J₀.val ξ₀ (τ x)
    set v := J₀.val δ (τ x)
    have split : ρ x • J₀.ds δ (τ x) + c.a x z (ρ x • J₀.dt δ (τ x)) +
          c.Da x z v (ρ x • J₀.dt ξ₀ (τ x)) + c.Db x z v -
        ρ x • (J₀.ds δ (τ x) + c₀.a (τ x) z (J₀.dt δ (τ x)) +
          c₀.Da (τ x) z v (J₀.dt ξ₀ (τ x)) + c₀.Db (τ x) z v) =
        (c.a x z - c₀.a (τ x) z) (ρ x • J₀.dt δ (τ x)) +
          (c.Da x z - c₀.Da (τ x) z) v (ρ x • J₀.dt ξ₀ (τ x)) +
          (c.Db x z - ρ x • c₀.Db (τ x) z) v := by
      simp only [sub_apply, smul_apply, map_smul, smul_add, smul_sub]
      abel
    rw [split]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc.1).trans (norm_add₃_le.trans ?_)
    refine add_le_add (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ da _) ?_)
      (ContinuousLinearMap.le_of_opNorm_le _ dDb _)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul dDa hv' (norm_nonneg _) hε))
      (norm_nonneg _))
  · simp only [Fin.sum_univ_three, Matrix.cons_val]
    calc _ ≤ ε * ((1 + K) ^ 2 * L * ‖δ‖) + ε * (L * ‖δ‖) * ((1 + K) ^ 2 * B) +
          ε * ((1 + K) ^ 2 * L * ‖δ‖) := by
          gcongr
          · exact ((h.pullJets J₀).dt.le_of_opNorm_le n₂ _)
          · exact ((h.pullJets J₀).val.le_of_opNorm_le n₁ _)
      _ = (1 + K) ^ 2 * (2 * L + L * B) * ε * ‖δ‖ := by ring
      _ ≤ (1 + K) ^ 2 * (2 * (1 + L) * (1 + B)) * ε * ‖δ‖ := by
          gcongr
          nlinarith [mul_nonneg hL₀ hB']
      _ = _ := by ring

/-- **Cutting off and moving under a linearisation.**  Where the cut-off does not vanish the
coefficients and the section `ξ` are near the moved ones; then the linearisation at `ξ` of the cut
off and moved increment is near the cut off and moved linearisation at `ξ₀`. -/
theorem norm_deriv_sub_le (J : Jets μ p V W) (c : GLUB.Coefficients μ p V)
    (c₀ : GLUB.Coefficients μ₀ p V) {ξ : W} {ξ₀ : W₀} (hξ : c.InBall J ξ)
    (hξ₀ : c₀.InBall J₀ ξ₀) (hr : c₀.radius ≤ c.radius) {χ χ' : Ω → ℝ}
    (hχm : AEStronglyMeasurable χ μ) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hχ : ∀ᵐ x ∂μ, |χ x| ≤ 1 ∧ |χ' x| ≤ η ∧ (x ∉ A → χ x = 0 ∧ χ' x = 0))
    {δ : W₀} {δ' : W}
    (hcut : ∀ᵐ x ∂μ, J.val δ' x = χ x • J₀.val δ (τ x) ∧
      J.ds δ' x = χ x • ρ x • J₀.ds δ (τ x) ∧
      J.dt δ' x = χ x • ρ x • J₀.dt δ (τ x) + χ' x • J₀.val δ (τ x))
    (hagree : ∀ᵐ x ∂μ, χ x ≠ 0 → (∀ z ∈ closedBall (0 : V) c₀.radius,
      ‖c.a x z - c₀.a (τ x) z‖ ≤ ε ∧ ‖c.Da x z - c₀.Da (τ x) z‖ ≤ ε ∧
        ‖c.Db x z - ρ x • c₀.Db (τ x) z‖ ≤ ε) ∧ ‖J.val ξ x - J₀.val ξ₀ (τ x)‖ ≤ ε)
    {e : Lp V p μ} (he : ∀ᵐ x ∂μ, χ x ≠ 0 → ‖J.dt ξ x - ρ x • J₀.dt ξ₀ (τ x)‖ ≤ ‖e x‖)
    {g : Lp V p μ} (hg : g =ᵐ[μ] fun x => χ x • ρ x • c₀.derivFun J₀ ξ₀ δ (τ x))
    {L B : ℝ} (hJ : ‖J.val‖ ≤ L ∧ ‖J.dt‖ ≤ L ∧ J.supConst ≤ L)
    (hJ₀ : ‖J₀.val‖ ≤ L ∧ ‖J₀.dt‖ ≤ L ∧ J₀.supConst ≤ L) (hB : ‖J.dt ξ‖ ≤ B)
    (hB₀ : ‖J₀.dt ξ₀‖ ≤ B) :
    ‖c.deriv J hξ δ' - g‖ ≤
      (1 + c.bound) * (8 * (1 + K) ^ 2 * (1 + L) * (1 + B)) * (η + ε + ‖e‖) * ‖δ‖ := by
  set J' := h.pairJets J₀ J
  have hfst : ∀ w : W, J'.val (w, 0) = J.val w ∧ J'.ds (w, 0) = J.ds w ∧
      J'.dt (w, 0) = J.dt w := fun w => by simp [J', pairJets]
  have hsnd : ∀ w : W₀, J'.val (0, w) = (h.pullJets J₀).val w ∧
      J'.ds (0, w) = (h.pullJets J₀).ds w ∧ J'.dt (0, w) = (h.pullJets J₀).dt w := fun w => by
    simp [J', pairJets]
  have hw : c.InBall J' (ξ, 0) := by rw [GLUB.Coefficients.InBall, (hfst ξ).1]; exact hξ
  have hw₀ : c.InBall J' (0, ξ₀) := by
    rw [GLUB.Coefficients.InBall, (hsnd ξ₀).1]
    filter_upwards [h.coeFn_pullJets J₀ ξ₀, h.ae_comp hξ₀] with x hx hb
    rw [hx.1]
    by_cases hA : x ∈ A
    · simpa [hA] using closedBall_subset_closedBall hr (hb hA)
    · simpa [hA] using c.radius_pos.le
  have hd : c.deriv J' hw (δ', 0) = c.deriv J hξ δ' := by
    refine Lp.ext ((c.coeFn_deriv J' hw (δ', 0)).trans (EventuallyEq.trans ?_
      (c.coeFn_deriv J hξ δ').symm))
    refine .of_forall fun x => ?_
    simp only [GLUB.Coefficients.derivFun, (hfst ξ).1, (hfst ξ).2.2, (hfst δ').1, (hfst δ').2.1,
      (hfst δ').2.2]
  have hm : MemLp (fun x => χ x • c.derivFun J' (0, ξ₀) ((0 : W), δ) x) p μ :=
    (c.memLp_derivFun J' hw₀ _).of_le (hχm.smul (c.memLp_derivFun J' hw₀ _).1)
      (hχ.mono fun x hx => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hx.1)
  have hgg : ‖hm.toLp _ - g‖ ≤ 2 * (1 + K) ^ 2 * (1 + L) * (1 + B) * ε * ‖δ‖ := by
    refine h.norm_smul_deriv_sub_le J₀ c c₀ hξ₀ (hχ.mono fun x hx => ⟨hx.1, fun hA => (hx.2.2 hA).1⟩)
      hε (hagree.mono fun x hx h0 => (hx h0).1) ?_ hg hJ₀ hB₀
    filter_upwards [hm.coeFn_toLp, hχ, h.coeFn_pullJets J₀ ξ₀, h.coeFn_pullJets J₀ δ]
      with x e₂ hc hp hq
    rw [e₂]
    rcases eq_or_ne (χ x) 0 with h0 | h0
    · simp [h0]
    have hA : x ∈ A := not_not.1 fun hA => h0 (hc.2.2 hA).1
    simp only [GLUB.Coefficients.derivFun, (hsnd ξ₀).1, (hsnd ξ₀).2.2, (hsnd δ).1, (hsnd δ).2.1,
      (hsnd δ).2.2, hp.1, hp.2.2, hq.1, hq.2.1, hq.2.2, indicator_of_mem hA]
  have key := GLUA.norm_deriv_cut_sub_le J' c c hw hw₀ le_rfl (δ := ((0 : W), δ))
    (δ' := (δ', (0 : W₀))) hχm hη hε (hχ.mono fun x hx => ⟨hx.1, hx.2.1⟩) ?_ ?_ (e := e) ?_
    (g := hm.toLp _) hm.coeFn_toLp
  · rw [hd, (hfst ξ).2.2] at key
    refine (norm_sub_le_norm_sub_add_norm_sub _ (hm.toLp _) _).trans
      ((add_le_add key hgg).trans ?_)
    have hK : (1 : ℝ) ≤ (1 + K) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right K.coe_nonneg)
    obtain ⟨n₁, n₂⟩ := h.norm_pullJets_le J₀ hJ₀.1 hJ₀.2.1
    have hL₀ : 0 ≤ L := (norm_nonneg _).trans hJ.1
    have hN : ∀ {f : W →L[ℝ] Lp V p μ} {f' : W₀ →L[ℝ] Lp V p μ}, ‖f‖ ≤ L →
        ‖f'‖ ≤ (1 + K) ^ 2 * L → ‖f.coprod f'‖ ≤ 2 * (1 + K) ^ 2 * L := fun {f f'} hf hf' => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      rw [ContinuousLinearMap.coprod_apply]
      calc _ ≤ (1 + K) ^ 2 * L * ‖w‖ + (1 + K) ^ 2 * L * ‖w‖ := norm_add_le_of_le
            ((f.le_of_opNorm_le (hf.trans (le_mul_of_one_le_left hL₀ hK)) _).trans
              (mul_le_mul_of_nonneg_left (norm_fst_le w) (by positivity)))
            ((f'.le_of_opNorm_le hf' _).trans
              (mul_le_mul_of_nonneg_left (norm_snd_le w) (by positivity)))
        _ = _ := by ring
    have m₁ : ‖J'.val‖ ≤ 2 * (1 + K) ^ 2 * L := hN hJ.1 n₁
    have m₂ : ‖J'.dt‖ ≤ 2 * (1 + K) ^ 2 * L := hN hJ.2.1 n₂
    have m₃ : J'.supConst ≤ 2 * L := by
      show J.supConst + J₀.supConst ≤ _
      linarith [hJ.2.2, hJ₀.2.2]
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans hB
    have hδ : ‖((0 : W), δ)‖ = ‖δ‖ := by simp [Prod.norm_mk]
    rw [hδ]
    exact combine_le c.bound_nonneg hη hε (norm_nonneg e) (norm_nonneg δ) hK hL₀ hB₀
      (norm_nonneg _) hB m₁ m₂ m₃
  · rw [(hfst δ').1, (hfst δ').2.1, (hfst δ').2.2, (hsnd δ).1, (hsnd δ).2.1, (hsnd δ).2.2]
    filter_upwards [hcut, hχ, h.coeFn_pullJets J₀ δ] with x hx hc hp
    rw [hx.1, hx.2.1, hx.2.2, hp.1, hp.2.1, hp.2.2]
    by_cases hA : x ∈ A
    · simp [hA]
    · simp [hA, hc.2.2 hA]
  · rw [(hfst ξ).1, (hsnd ξ₀).1]
    filter_upwards [hagree, hχ, h.coeFn_pullJets J₀ ξ₀] with x hx hc hp h0
    have hA : x ∈ A := not_not.1 fun hA => h0 (hc.2.2 hA).1
    exact ⟨rfl, rfl, rfl, by rw [hp.1]; simpa [hA] using (hx h0).2⟩
  · rw [(hfst ξ).2.2, (hsnd ξ₀).2.2]
    filter_upwards [he, hχ, h.coeFn_pullJets J₀ ξ₀] with x hx hc hp h0
    have hA : x ∈ A := not_not.1 fun hA => h0 (hc.2.2 hA).1
    rw [hp.2.2]
    simpa [hA] using hx h0

end IsWeightedMove

end FloerAnalysis
