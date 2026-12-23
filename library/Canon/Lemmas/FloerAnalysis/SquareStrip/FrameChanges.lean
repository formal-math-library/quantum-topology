/-
Changes of frame on the strip, between square integrable paths.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FramePotentials
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.LimitPaths
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripIndex

/-!
# Changes of frame between square integrable paths

A frame of the trivial bundle over the strip, which is real over the edges and has limits at the
ends, carries a Cauchy-Riemann operator to another one. Between square integrable paths the two
operators differ by invertible operators, which depend continuously on the frame.

## Main results

* `FloerAnalysis.Orientation.exists_continuous_isSliceTerm`: terms of families of potentials.
* `FloerAnalysis.Orientation.IsFramePath.exists_changes`: **operators in other frames.**
-/

open scoped BoundedContinuousFunction ContDiff Topology
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- **The embedded sections are dense.** -/
theorem denseRange_squareEmb (d : ℕ) : DenseRange (squareEmb d) := by
  have h1 := realises_greenOperator (d := d) (S := squarePotential d) (B := 0)
    isGeneric_intervalMass isGeneric_intervalMass (isPotential_diagI _) fun t f g _ => by
      refine (Lp.coeFn_zero _ _ _).trans (.of_forall fun s => ?_)
      simp [squarePotential]
  have h2 : greenOperator (timeGreen (intervalInverse 0 1)) 0 =
      .id ℝ (SquarePaths (IntervalFunctions d 0 1)) := by
    rw [greenOperator, map_zero, ContinuousLinearMap.zero_comp, add_zero]
  refine (squareRealisation d).denseRange_tgt.mono ?_
  rintro _ ⟨f, rfl⟩
  exact h1.regular _ f (by rw [h2]; rfl)

/-- Operators which agree on sections are equal. -/
theorem ext_squareEmb {K K' : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] SquarePaths
    (IntervalFunctions d 0 1)} (h : ∀ u, K (squareEmb d u) = K' (squareEmb d u)) : K = K' :=
  ContinuousLinearMap.coeFn_injective ((denseRange_squareEmb d).equalizer K.continuous
    K'.continuous (funext h))

variable {T : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Continuous families of terms.** -/
theorem exists_continuous_isSliceTerm (hc : IsSupContinuous T (Icc 0 1))
    (hT : ∀ σ ∈ Icc (0 : ℝ) 1, ContinuousOn (T σ) strip)
    (hb : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ C, ∀ p ∈ strip, ‖T σ p‖ ≤ C) :
    ∃ B : unitInterval → ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1,
      Continuous B ∧ ∀ (z : unitInterval) t, IsSliceTerm (fun s => T z (s, t)) (B z t) := by
  choose B hB using fun z : unitInterval => exists_isSliceTerm (hT z z.2) (hb z z.2).choose_spec
  refine ⟨B, continuous_iff_continuousAt.2 fun z => Metric.tendsto_nhds.2 fun ε hε => ?_, hB⟩
  set K := ‖(hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d))‖ *
    ‖((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ))‖ with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 := hc z z.2 (ε / (2 * (K + 1))) (by positivity)
  rw [nhdsWithin_eq_map_subtype_coe z.2, eventually_map] at h1
  filter_upwards [h1] with z' h2
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (C := ε / 2) (by positivity)).2
    fun t => ?_) (half_lt_self hε)
  rw [dist_eq_norm]
  refine (IsSliceTerm.norm_sub_le (hB z' t) (hB z t) (by positivity)
    fun s hs => h2 (s, t) ⟨hs, mem_univ t⟩).trans ?_
  rw [mul_left_comm, ← hK, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

variable {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Multiplication** of square integrable paths by a continuous family of fields. -/
theorem exists_targetMul (hc : IsSupContinuous W (Icc 0 1))
    (hW : ∀ σ ∈ Icc (0 : ℝ) 1, ContinuousOn (W σ) strip)
    (hb : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ C, ∀ p ∈ strip, ‖W σ p‖ ≤ C)
    (hI : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, Commute (W σ p) (Gauge.mulI d)) :
    ∃ M : unitInterval → SquarePaths (IntervalFunctions d 0 1) →L[ℝ] SquarePaths _,
      Continuous M ∧ ∀ (z : unitInterval) (f g : targetSubmodule d),
        (∀ p ∈ strip, (g : ℝ × ℝ → Fin d → ℂ) p = W z p ((f : ℝ × ℝ → Fin d → ℂ) p)) →
          M z (squareTarget d f) = squareTarget d g := by
  have h1 : IsSupContinuous (fun σ p => Gauge.mulI d * W σ p + squarePotential d 0) (Icc 0 1) :=
    ((isSupContinuous_const fun _ => Gauge.mulI d).mul hc (fun _ _ => ⟨_, fun _ _ => le_rfl⟩)
      hb).add (isSupContinuous_const fun _ => squarePotential d 0)
  obtain ⟨B, hB, h2⟩ := exists_continuous_isSliceTerm h1
    (fun σ hσ => (continuousOn_const.mul (hW σ hσ)).add continuousOn_const) fun σ hσ => by
      obtain ⟨C, hC⟩ := hb σ hσ
      refine ⟨‖Gauge.mulI d‖ * C + ‖squarePotential d 0‖, fun p hp => (norm_add_le _ _).trans
        (add_le_add_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg _))) _)⟩
  refine ⟨fun z => fibreMul volume 2 (B z), (fibreMul volume 2).continuous.comp hB,
    fun z f g hg => ?_⟩
  let i : targetSubmodule d →ₗ[ℝ] targetSubmodule d :=
    targetMul (hasBoundedDeriv_const (-Gauge.mulI d))
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (B z) (squareTarget d f), coeFn_stripPath (i f),
    coeFn_stripPath (i g)] with t h3 h4 h5
  rw [h3]
  refine (congrArg (B z t) h4).trans (Eq.trans (Lp.ext ?_) h5.symm)
  filter_upwards [h2 z t (coeFn_stripSlice (i f) t), coeFn_stripSlice (i g) t,
    ae_restrict_mem measurableSet_Icc] with s h6 h7 hs
  rw [h6, h7]
  refine congrArg (hermitian d) ?_
  have h8 := DFunLike.congr_fun (hI z z.2 (s, t) ⟨hs, mem_univ t⟩) ((f : ℝ × ℝ → Fin d → ℂ) (s, t))
  change -(Complex.I • (Complex.I • W z (s, t) (-(Complex.I • (f : ℝ × ℝ → Fin d → ℂ) (s, t))) +
    squarePotential d 0 _ - squarePotential d 0 _)) = -(Complex.I • (g : ℝ × ℝ → Fin d → ℂ) (s, t))
  rw [hg (s, t) ⟨hs, mem_univ t⟩, add_sub_cancel_right, smul_smul, Complex.I_mul_I, neg_one_smul,
    neg_neg, map_neg]
  exact congrArg Neg.neg h8

namespace IsFramePath

variable {l m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The inverse of one change as a constant path. -/
theorem inverse (h : IsFramePath W l m) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsFramePath (fun _ p => Ring.inverse (W σ p)) (fun _ s => Ring.inverse (l σ s))
      fun _ s => Ring.inverse (m σ s) where
  isSupContinuousC1 := isSupContinuousC1_const _
  contDiffOn _ _ := contDiffOn_inverse (h.contDiffOn σ hσ) (h.isUnit σ hσ)
  isUnit _ _ p hp := (h.isUnit σ hσ p hp).ringInverse
  commute _ _ p hp := commute_inverse (h.commute σ hσ p hp) (h.isUnit σ hσ p hp)
  mem_realVectors _ _ p hp he v hv := by
    rw [Ring.inverse_inverse (h.isUnit σ hσ p hp)]
    exact (h.mem_realVectors σ hσ p hp he v hv).symm
  left _ _ := (h.left σ hσ).inverse fun s hs => (h.isUnit_end σ hσ s hs).1
  right _ _ := (h.right σ hσ).inverse fun s hs => (h.isUnit_end σ hσ s hs).2
  isUnit_end _ _ s hs := ⟨(h.isUnit_end σ hσ s hs).1.ringInverse,
    (h.isUnit_end σ hσ s hs).2.ringInverse⟩

/-- **Multiplication by the changes** and by their inverses. -/
theorem exists_targetMul (h : IsFramePath W l m) :
    ∃ M M' : unitInterval → SquarePaths (IntervalFunctions d 0 1) →L[ℝ] SquarePaths _,
      Continuous M ∧ Continuous M' ∧ (∀ z x, M z (M' z x) = x ∧ M' z (M z x) = x) ∧
      ∀ (z : unitInterval) (f g : targetSubmodule d),
        (∀ p ∈ strip, (g : ℝ × ℝ → Fin d → ℂ) p = W z p ((f : ℝ × ℝ → Fin d → ℂ) p)) →
          M z (squareTarget d f) = squareTarget d g := by
  have hb {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hf : HasBoundedDeriv f strip) :
      ∃ C, ∀ p ∈ strip, ‖f p‖ ≤ C := by
    obtain ⟨C, hC⟩ := hf.2 0
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  obtain ⟨M, hM, h1⟩ := Orientation.exists_targetMul h.isSupContinuousC1.1
    (fun σ hσ => (h.contDiffOn σ hσ).continuousOn) (fun σ hσ => hb (h.hasBoundedDeriv hσ)) h.commute
  obtain ⟨M', hM', h2⟩ := Orientation.exists_targetMul (h.isSupContinuousC1.1.inverse h.isUnit
    fun σ hσ => hb (h.hasBoundedDeriv_inverse hσ)) (fun σ hσ => (h.hasBoundedDeriv_inverse
      hσ).1.continuousOn) (fun σ hσ => hb (h.hasBoundedDeriv_inverse hσ))
    fun σ hσ => (h.inverse hσ).commute σ hσ
  refine ⟨M, M', hM, hM', fun z x => ?_, h1⟩
  have h3 (f : targetSubmodule d) : M z (M' z (squareTarget d f)) = squareTarget d f ∧
      M' z (M z (squareTarget d f)) = squareTarget d f := by
    constructor
    · rw [h2 z f (targetMul (h.hasBoundedDeriv_inverse z.2) f) fun _ _ => rfl]
      exact h1 z _ f fun p hp => (DFunLike.congr_fun (Ring.mul_inverse_cancel _
        (h.isUnit z z.2 p hp)) ((f : ℝ × ℝ → Fin d → ℂ) p)).symm
    · rw [h1 z f (targetMul (h.hasBoundedDeriv z.2) f) fun _ _ => rfl]
      exact h2 z _ f fun p hp => (DFunLike.congr_fun (Ring.inverse_mul_cancel _
        (h.isUnit z z.2 p hp)) ((f : ℝ × ℝ → Fin d → ℂ) p)).symm
  exact ⟨congrFun ((squareRealisation d).denseRange_tgt.equalizer ((M z).continuous.comp
    (M' z).continuous) continuous_id (funext fun f => (h3 f).1)) x,
    congrFun ((squareRealisation d).denseRange_tgt.equalizer ((M' z).continuous.comp
      (M z).continuous) continuous_id (funext fun f => (h3 f).2)) x⟩

/-- The values of operators in other frames. -/
theorem exists_modelOperator_eq (h : IsFramePath W l m) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    {S T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hT : Intertwines T S (W σ))
    {u v : sectionSubmodule d} (hv : ∀ p ∈ strip, (v : ℝ × ℝ → Fin d → ℂ) p =
      W σ p ((u : ℝ × ℝ → Fin d → ℂ) p)) {g : targetSubmodule d} (hg : modelOperator S v = g) :
    ∃ f : targetSubmodule d, modelOperator T u = f ∧
      ∀ p ∈ strip, (g : ℝ × ℝ → Fin d → ℂ) p = W σ p ((f : ℝ × ℝ → Fin d → ℂ) p) := by
  have h1 : (v : ℝ × ℝ → Fin d → ℂ) = fieldMul (W σ) u := funext fun p => by
    by_cases hp : p ∈ strip
    · exact hv p hp
    · rw [fieldMul_apply, u.2.1.1 p hp, v.2.1.1 p hp, map_zero]
  rw [h1, hT.operator_comp (u.2.1.2.1.differentiableOn (by simp))] at hg
  have h2 (p : ℝ × ℝ) : (g : ℝ × ℝ → Fin d → ℂ) p = W σ p (modelOperator T u p) :=
    (congrFun hg p).symm
  refine ⟨targetMul (h.hasBoundedDeriv_inverse hσ) g, funext fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : p ∈ strip
    · change _ = Ring.inverse (W σ p) ((g : ℝ × ℝ → Fin d → ℂ) p)
      rw [h2 p]
      exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit σ hσ p hp)) _).symm
    · rw [modelOperator, fieldOperator_of_notMem _ _ _ hp]
      exact ((targetMul (h.hasBoundedDeriv_inverse hσ) g).2.1 p hp).symm
  · exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit σ hσ p hp)) _).symm

/-- A potential in the frames of the path. -/
theorem exists_intertwines (h : IsFramePath W l m)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ∃ T : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ∀ σ ∈ Icc (0 : ℝ) 1,
      Intertwines (T σ) S (W σ) :=
  ⟨fun σ q => Ring.inverse (W σ q) * (dbarField (W σ) q + S q * W σ q), fun σ hσ =>
    ⟨h.contDiffOn σ hσ, h.commute σ hσ, fun q hq =>
      (Ring.mul_inverse_cancel_left _ _ (h.isUnit σ hσ q hq)).symm⟩⟩

/-- **Terms of potentials** in the frames of the path. -/
theorem exists_continuous_isSliceTerm (h : IsFramePath W l m) {a b : Fin d → ℝ}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S)
    (hT : ∀ σ ∈ Icc (0 : ℝ) 1, Intertwines (T σ) S (W σ)) :
    ∃ B : unitInterval → ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1,
      Continuous B ∧ ∀ (z : unitInterval) t, IsSliceTerm (fun s => T z (s, t)) (B z t) := by
  have h1 (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (T σ) strip :=
    (hT σ hσ).contDiffOn_potential (h.isUnit σ hσ) hS.contDiffOn
  refine Orientation.exists_continuous_isSliceTerm (h.isSupContinuous_potential hS hT)
    (fun σ hσ => (h1 σ hσ).continuousOn) fun σ hσ => ?_
  obtain ⟨h2, h3⟩ := h.endLimit_potential hS hσ (hT σ hσ)
  obtain ⟨C, hC⟩ := (hasBoundedDeriv_of_endLimits (h1 σ hσ) h3 h2).2 0
  exact ⟨C, fun p hp => by simpa using hC p hp⟩

/-- Sections in the frames of the path. -/
theorem exists_section (h : IsFramePath W l m) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (u : sectionSubmodule d) : ∃ v : sectionSubmodule d, ∀ p ∈ strip,
      (v : ℝ × ℝ → Fin d → ℂ) p = W σ p ((u : ℝ × ℝ → Fin d → ℂ) p) :=
  ⟨⟨fun p => W σ p ((u : ℝ × ℝ → Fin d → ℂ) p),
    clm_apply_mem_stripTargets (h.hasBoundedDeriv hσ) u.2.1, fun t =>
      ⟨(h.mem_realVectors σ hσ _ ⟨left_mem_Icc.2 zero_le_one, mem_univ t⟩ (.inl rfl) _
        (u.2.2 t).1).1, (h.mem_realVectors σ hσ _ ⟨right_mem_Icc.2 zero_le_one, mem_univ t⟩
          (.inr rfl) _ (u.2.2 t).2).1⟩⟩, fun _ _ => rfl⟩

/-- Changes of sections, between square integrable paths. -/
private theorem exists_sectionMul' (h : IsFramePath W l m) :
    ∃ Φ : unitInterval → SquarePaths (IntervalFunctions d 0 1) →L[ℝ] SquarePaths _, Continuous Φ ∧
      ∀ (z : unitInterval) (u v : sectionSubmodule d), (∀ p ∈ strip,
        (v : ℝ × ℝ → Fin d → ℂ) p = W z p ((u : ℝ × ℝ → Fin d → ℂ) p)) →
          Φ z (squareEmb d u) = squareEmb d v := by
  obtain ⟨M, -, hM, -, -, h1⟩ := h.exists_targetMul
  obtain ⟨T, hT⟩ := h.exists_intertwines (squarePotential d)
  obtain ⟨B, hB, h2⟩ := h.exists_continuous_isSliceTerm (isPotential_diagI _) hT
  refine ⟨fun z => M z ∘L greenOperator (timeGreen (intervalInverse 0 1)) (B z), hM.clm_comp
    (continuous_const.add (((fibreMul volume 2).continuous.comp hB).clm_comp continuous_const)),
    fun z u v hv => ?_⟩
  obtain ⟨f, hf, h3⟩ := h.exists_modelOperator_eq z.2 (hT z z.2) hv
    (g := ((stripModel d).realises _ _ (squarePotential d) isGeneric_intervalMass
      isGeneric_intervalMass (isPotential_diagI _)).toLinearMap v) rfl
  rw [ContinuousLinearMap.comp_apply, greenOperator_squareEmb (h2 z) hf]
  exact h1 z f _ h3

/-- **Changes of sections**, between square integrable paths. -/
theorem exists_sectionMul (h : IsFramePath W l m) :
    ∃ Φ : unitInterval → SquarePaths (IntervalFunctions d 0 1) →L[ℝ] SquarePaths _, Continuous Φ ∧
      (∀ z, (Φ z).IsInvertible) ∧ ∀ (z : unitInterval) (u v : sectionSubmodule d), (∀ p ∈ strip,
        (v : ℝ × ℝ → Fin d → ℂ) p = W z p ((u : ℝ × ℝ → Fin d → ℂ) p)) →
          Φ z (squareEmb d u) = squareEmb d v := by
  obtain ⟨Φ, hΦ, h1⟩ := h.exists_sectionMul'
  refine ⟨Φ, hΦ, fun z => ?_, h1⟩
  obtain ⟨Φ', -, h2⟩ := (h.inverse z.2).exists_sectionMul'
  refine .of_inverse (g := Φ' 0) ?_ ?_
  · refine ext_squareEmb fun u => ?_
    obtain ⟨v, hv⟩ := (h.inverse z.2).exists_section (left_mem_Icc.2 zero_le_one) u
    refine (congrArg (Φ z) (h2 0 u v hv)).trans (h1 z v u fun p hp => ?_)
    rw [hv p hp]
    exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit z z.2 p hp)) _).symm
  · refine ext_squareEmb fun u => ?_
    obtain ⟨v, hv⟩ := h.exists_section z.2 u
    refine (congrArg (Φ' 0) (h1 z u v hv)).trans (h2 0 v u fun p hp => ?_)
    rw [hv p hp]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit z z.2 p hp)) _).symm

/-- **Operators in the frames of the path** are conjugate. -/
theorem exists_changes (h : IsFramePath W l m) :
    ∃ M Φ : unitInterval → SquarePaths (IntervalFunctions d 0 1) →L[ℝ] SquarePaths _,
      Continuous M ∧ Continuous Φ ∧ (∀ z, (M z).IsInvertible ∧ (Φ z).IsInvertible) ∧
      (∀ (z : unitInterval) (f g : targetSubmodule d), (∀ p ∈ strip, (g : ℝ × ℝ → Fin d → ℂ) p =
        W z p ((f : ℝ × ℝ → Fin d → ℂ) p)) → M z (squareTarget d g) = squareTarget d f) ∧
      (∀ (z : unitInterval) (u v : sectionSubmodule d), (∀ p ∈ strip,
        (v : ℝ × ℝ → Fin d → ℂ) p = W z p ((u : ℝ × ℝ → Fin d → ℂ) p)) →
          Φ z (squareEmb d u) = squareEmb d v) ∧
      ∀ (z : unitInterval) {a b : Fin d → ℝ} {S T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        {B B' : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}, IsGeneric a →
        IsGeneric b → IsPotential a b S → Intertwines T S (W z) →
        (∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) →
        (∀ t, IsSliceTerm (fun s => T (s, t)) (B' t)) →
          greenOperator (timeGreen (intervalInverse 0 1)) B' =
            M z ∘L greenOperator (timeGreen (intervalInverse 0 1)) B ∘L Φ z := by
  obtain ⟨M, M', -, hM', h1, h2⟩ := h.exists_targetMul
  obtain ⟨Φ, hΦ, h3, h4⟩ := h.exists_sectionMul
  have h5 (z : unitInterval) (f g : targetSubmodule d) (hg : ∀ p ∈ strip,
      (g : ℝ × ℝ → Fin d → ℂ) p = W z p ((f : ℝ × ℝ → Fin d → ℂ) p)) :
      M' z (squareTarget d g) = squareTarget d f := by rw [← h2 z f g hg, (h1 z _).2]
  refine ⟨M', Φ, hM', hΦ, fun z => ⟨.of_inverse (g := M z) (ContinuousLinearMap.ext fun x =>
    (h1 z x).2) (ContinuousLinearMap.ext fun x => (h1 z x).1), h3 z⟩, h5, h4, ?_⟩
  intro z a b S T B B' ha hb hS hT hB hB'
  refine ext_squareEmb fun u => ?_
  obtain ⟨v, hv⟩ := h.exists_section z.2 u
  obtain ⟨g, hg⟩ : ∃ g : targetSubmodule d, modelOperator S v = g :=
    ⟨⟨_, ((stripModel d).realises a b S ha hb hS).mapsTo v⟩, rfl⟩
  obtain ⟨f, hf, h6⟩ := h.exists_modelOperator_eq z.2 hT hv hg
  rw [greenOperator_squareEmb hB' hf, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h4 z u v hv, greenOperator_squareEmb hB hg, h5 z f g h6]

end IsFramePath

end FloerAnalysis.Orientation
