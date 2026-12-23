/-
Gradients of paths of perturbations as time dependent data on fields, and their change in the
coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySliceData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ContractionAnnihilator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingFrame

/-!
# Paths of perturbations as data on fields

Along frames that move only in a window the gradients of a bounded continuous path of elements of
a family of perturbations are data on fields, with one constant for all paths below a bound.  The
gradients at two elements differ, at a connection near a first one, by the change of the element at
the first up to the second order: the change of the element times the distance.

* `FarTopology.InstantonClosed.exists_abs_frame_entries_le`: bounded frames.
* `FarTopology.InstantonClosed.exists_isSliceData_of_entries`,
  `FarTopology.InstantonClosed.exists_isSliceData_gradientPath`: the data.
* `FarTopology.InstantonClosed.exists_norm_moverField_sub_le`: the change in the coefficients.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {F : ℝ → OrientedFrame o} {R : ℝ}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (hFe : ∀ t, R ≤ |t| → F t = e)

omit [MeasurableSpace M] [BorelSpace M] in
include hF hFe in
/-- Frames that move only in a window have bounded entries. -/
theorem exists_abs_frame_entries_le : ∃ C, 0 ≤ C ∧ ∀ t x i j,
    |e.transition (F t) x i j| ≤ C ∧ |(F t).transition e x i j| ≤ C ∧
      |cofactorField e (F t) x i j| ≤ C := by
  have hcover : ∀ {f : OrientedFrame o → M → Fin 3 → Fin 3 → ℝ},
      (∀ i j, Continuous fun p : ℝ × M => f (F p.1) p.2 i j) →
      ∃ C, ∀ t x i j, |f (F t) x i j| ≤ C := fun {f} hc => by
    choose C hC using fun i j => ((isCompact_Icc (a := -|R|) (b := |R|)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn (hc i j).continuousOn
    refine ⟨∑ i, ∑ j, |C i j|, fun t x i j => ?_⟩
    have h1 : |f (F t) x i j| ≤ |C i j| := by
      by_cases ht : t ∈ Icc (-|R|) |R|
      · exact (hC i j (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)
      · have hFt : F t = F |R| := by
          rw [hFe t, hFe |R| (by rw [abs_abs]; exact le_abs_self R)]
          rw [mem_Icc, ← abs_le, not_le] at ht
          exact (le_abs_self R).trans ht.le
        rw [hFt]
        exact (hC i j (|R|, x) ⟨⟨by linarith [abs_nonneg R], le_rfl⟩, trivial⟩).trans
          (le_abs_self _)
    exact h1.trans ((Finset.single_le_sum (f := fun l => |C i l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun l => ∑ k, |C l k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨C₁, h₁⟩ := hcover (f := fun g x i j => e.transition g x i j)
    fun i j => (hF i j).continuous
  obtain ⟨C₂, h₂⟩ := hcover (f := fun g x i j => g.transition e x i j)
    fun i j => (contMDiff_transition_path_inv hF i j).continuous
  obtain ⟨C₃, h₃⟩ := hcover (f := fun g x i j => cofactorField e g x i j)
    fun i j => (contMDiff_cofactorField_family e hF i j).continuous
  exact ⟨|C₁| + |C₂| + |C₃|, by positivity, fun t x i j =>
    ⟨(h₁ t x i j).trans (by linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg C₃]),
      (h₂ t x i j).trans (by linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg C₃]),
      (h₃ t x i j).trans (by linarith [le_abs_self C₃, abs_nonneg C₁, abs_nonneg C₂])⟩⟩

/-- The gradient of a path of elements along a line, in the moving frame. -/
theorem hasDerivAt_pathGradient_gradient (σ : ℝ → P.Element) (t : ℝ) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) (a : Fin 3) (x : M) :
    HasDerivAt (fun r : ℝ => pathGradient e F (fun s => P.gradient (σ s)) t (A + r • b) a x)
      (matForm (cofactorField e (F t)) (P.gradientDeriv (σ t) (matForm ((F t).transition e) A)
        (matForm ((F t).transition e) b)) a x) 0 := by
  refine (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ =>
    (hasDerivAt_gradient_zero P (σ t) (isConnection_matForm (F t) e hA)
      (isConnection_matForm (F t) e hb) k x).const_smul
        (cofactorField e (F t) x a k)).congr_of_eventuallyEq (.of_eq (funext fun r => ?_))
  simp only [pathGradient_eq, matForm_add, matForm_smul]
  rfl

/-- The slope of the gradient of a path of elements. -/
theorem pathSlope_gradient (σ : ℝ → P.Element) (t : ℝ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) :
    pathSlope e F (fun s => P.gradient (σ s)) t A b = matForm (cofactorField e (F t))
      (P.gradientDeriv (σ t) (matForm ((F t).transition e) A) (matForm ((F t).transition e) b)) :=
  funext fun a => funext fun x => (hasDerivAt_pathGradient_gradient σ t hA hb a x).deriv

omit [CompactSpace M] in
/-- The gradient is linear and bounded in the element: its derivative along a path of elements. -/
theorem hasDerivAt_gradient_element {c : ℝ → P.Element} {c' : P.Element} {r : ℝ}
    (hc : HasDerivAt c c' r) {A : Form M} (hA : IsConnection A) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => P.gradient (c s) A a x) (P.gradient c' A a x) r := by
  obtain ⟨K, hK⟩ := P.exists_norm_gradient_le
  let T : P.Element →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun q => P.gradient q A a x
      map_add' := fun p q => by simp [gradient_add_element (P := P) p q hA]
      map_smul' := fun s q => by simp [gradient_smul_element (P := P) s q hA] }
  exact (T.mkContinuous K fun q => hK q A hA a x).hasFDerivAt.comp_hasDerivAt r hc

/-- The gradient is continuous along paths of elements and connections. -/
theorem continuous_gradient_paths {σ : ℝ → P.Element} (hσ : Continuous σ) {A : ℝ → Form M}
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) (a : Fin 3) :
    Continuous fun p : ℝ × M => P.gradient (σ p.1) (A p.1) a p.2 := by
  obtain ⟨K₀, hK₀⟩ := P.exists_norm_gradient_le
  obtain ⟨K, hK, hKb⟩ := exists_norm_gradient_sub_le_sup P
  refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun η hη => ?_
  set n := P.norm (σ p.1)
  have hn : 0 ≤ n := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set d := η / 3 / (K * n + 1) with hd
  have hd0 : 0 < d := by positivity
  have h₁ : ∀ᶠ q : ℝ × M in 𝓝 p,
      dist (P.gradient (σ p.1) (A p.1) a q.2) (P.gradient (σ p.1) (A p.1) a p.2) < η / 3 :=
    ((((P.isConnection_gradient (σ p.1) (hA' p.1) a).1.continuous.comp continuous_snd).tendsto
      p).eventually (Metric.ball_mem_nhds _ (by positivity)))
  have h₂ : ∀ᶠ s in 𝓝 p.1, |K₀| * ‖σ s - σ p.1‖ < η / 3 :=
    (((hσ.sub continuous_const).norm.const_mul |K₀|).tendsto p.1).eventually
      (Iio_mem_nhds (by simp; positivity))
  have h₃ : ∀ᶠ s in 𝓝 p.1, ∀ i y, ‖A s i y - A p.1 i y‖ ≤ d := by
    refine eventually_all.2 fun i => ?_
    have hc : Continuous fun q : ℝ × M => ‖A q.1 i q.2 - A p.1 i q.2‖ :=
      ((hA i).continuous.sub ((hA' p.1 i).1.continuous.comp continuous_snd)).norm
    have h := IsCompact.eventually_forall_of_forall_eventually (x₀ := p.1)
      (P := fun s y => ‖A s i y - A p.1 i y‖ ≤ d) (isCompact_univ (X := M)) fun y _ =>
        ((hc.tendsto (p.1, y)).eventually (Iic_mem_nhds (by simpa using hd0)))
    exact h.mono fun s hs y => hs y trivial
  filter_upwards [h₁, (continuous_fst.tendsto p).eventually (h₂.and h₃)] with q hq₁ ⟨hq₂, hq₃⟩
  have e₂ : ‖P.gradient (σ q.1) (A q.1) a q.2 - P.gradient (σ p.1) (A q.1) a q.2‖ ≤
      |K₀| * ‖σ q.1 - σ p.1‖ := by
    have h := gradient_add_element (P := P) (σ q.1 - σ p.1) (σ p.1) (hA' q.1)
    rw [sub_add_cancel] at h
    rw [h, Pi.add_apply, Pi.add_apply, add_sub_cancel_right]
    exact (hK₀ _ _ (hA' q.1) a q.2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K₀) (norm_nonneg (σ q.1 - σ p.1) :))
  have e₃ : ‖P.gradient (σ p.1) (A q.1) a q.2 - P.gradient (σ p.1) (A p.1) a q.2‖ ≤
      K * n * d := by
    have h := hKb (σ p.1) (A p.1) (A q.1 - A p.1) d (hA' p.1)
      (by simpa [sub_eq_add_neg] using (hA' q.1).add ((hA' p.1).smul (-1))) hd0 hq₃ a q.2
    rwa [add_sub_cancel] at h
  have e₄ : K * n * d < η / 3 := by
    rw [hd, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  rw [dist_eq_norm] at hq₁ ⊢
  calc _ ≤ ‖P.gradient (σ q.1) (A q.1) a q.2 - P.gradient (σ p.1) (A q.1) a q.2‖ +
        ‖P.gradient (σ p.1) (A q.1) a q.2 - P.gradient (σ p.1) (A p.1) a q.2‖ +
        ‖P.gradient (σ p.1) (A p.1) a q.2 - P.gradient (σ p.1) (A p.1) a p.2‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
    _ < η := by linarith [e₂, hq₂]

variable [T2Space M]

/-- **Gradients of bounded paths of elements along bounded frames are data on fields**, with a
constant of the bounds alone. -/
theorem exists_isSliceData_of_entries {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) : ∃ K, 0 ≤ K ∧
    ∀ F : ℝ → OrientedFrame o, (∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) →
      (∀ t x i j, |(F t).transition e x i j| ≤ C ∧ |cofactorField e (F t) x i j| ≤ C) →
      ∀ σ : ℝ → P.Element, Continuous σ → (∀ t, P.norm (σ t) ≤ N) →
        IsSliceData e F (fun t => P.gradient (σ t)) K := by
  obtain ⟨K, hK, hKb⟩ := exists_sqMean_gradientRemainder_le P
  refine ⟨6 + 3 * C * (K * N * (3 * C + 1) * (3 * C)), by positivity,
    fun F hF hCb σ hσ hσN => ?_⟩
  have hn : ∀ t, 0 ≤ P.norm (σ t) := fun t =>
    tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  refine ⟨hF, ⟨fun t A b hA hb => ?_, fun t A b c hA hb hc => ?_, fun t A b hA hb r => ?_⟩,
    hasChainRule_of_hasDerivAt fun t => ⟨P.gradientDeriv (σ t), fun B hB hBc s a x =>
      hasDerivAt_gradient_path (P := P) (π := σ t) hB hBc s a x⟩,
    fun g hg t B hB => P.gradient_gaugeTransform (σ t) hg hB,
    fun t B hB => P.isConnection_gradient (σ t) hB, fun t B hB => ?_, fun Z b hZ hZ' hb hb' i => ?_,
    fun t A b hA hb S hS hbS hN' => ?_⟩
  · rw [pathSlope_gradient σ t hA hb]
    exact isConnection_matForm_cofactor e _ (isConnection_gradientDeriv P _
      (isConnection_matForm (F t) e hA) (isConnection_matForm (F t) e hb))
  · rw [pathSlope_gradient σ t hA (hb.add hc), pathSlope_gradient σ t hA hb,
      pathSlope_gradient σ t hA hc, matForm_add, gradientDeriv_add P _
        (isConnection_matForm (F t) e hA) (isConnection_matForm (F t) e hb)
        (isConnection_matForm (F t) e hc), matForm_add]
  · rw [pathSlope_gradient σ t hA (hb.smul r), pathSlope_gradient σ t hA hb, matForm_smul,
      gradientDeriv_smul P _ (isConnection_matForm (F t) e hA) (isConnection_matForm (F t) e hb),
      matForm_smul]
  · simpa using IsGaugeOrthogonal.add_smul hB (isGaugeOrthogonal_starCurvature P hB)
      (isGaugeOrthogonal_gradient P (σ t) hB)
      (fun a => ((isConnection_starCurvature hB) a).1.continuous)
      (fun a => ((P.isConnection_gradient (σ t) hB) a).1.continuous) 1
  · have hU := fun {B : ℝ → Form M} (hB : IsSmoothPath B) =>
      isSmoothPath_matForm (contMDiff_transition_path_inv hF) hB
    refine (continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ =>
      (contMDiff_cofactorField_family e hF i j).continuous.smul
        (continuous_gradientDeriv_paths P hσ (hU hZ)
          (fun t => isConnection_matForm (F t) e (hZ' t)) (hU hb)
          (fun t => isConnection_matForm (F t) e (hb' t)) j)).congr fun p => ?_
    rw [pathSlope_gradient σ p.1 (hZ' p.1) (hb' p.1)]
    rfl
  · have hA₁ := isConnection_matForm (F t) e hA
    have hb₁ := isConnection_matForm (F t) e hb
    refine norm_pathRemainder_le_of_gradient hC (mul_nonneg hK hN) hA hb
      (isConnection_gradientDeriv P _ hA₁ hb₁) (fun B hB => P.isConnection_gradient _ hB)
      (hasDerivAt_pathGradient_gradient σ t hA hb) (fun x i j => (hCb t x i j).1)
      (fun x i j => (hCb t x i j).2) hS hbS (fun hr => ?_) hN'
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [norm_sq_toFormFields, mul_pow _ ‖_‖, norm_sq_toFormFields]
    have hS' : 0 < (3 * C + 1) * S := by positivity
    refine (hKb (σ t) _ _ _ hA₁ hb₁ hS' fun a x =>
      (norm_matForm_apply_le hC (fun x i j => (hCb t x i j).1) hbS a x).trans
        (by nlinarith)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (mul_nonneg (mul_nonneg hK (hn t)) hS'.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσN t) hK) hS'.le) 2) ?_)
    exact (norm_sq_toFormFields hb₁) ▸ sq_nonneg _

include hF hFe in
/-- **Gradients of bounded paths of elements are data on fields**, with one constant. -/
theorem exists_isSliceData_gradientPath {N : ℝ} (hN : 0 ≤ N) : ∃ K, 0 ≤ K ∧
    ∀ σ : ℝ → P.Element, Continuous σ → (∀ t, P.norm (σ t) ≤ N) →
      IsSliceData e F (fun t => P.gradient (σ t)) K := by
  obtain ⟨C, hC, hCb⟩ := exists_abs_frame_entries_le hF hFe
  obtain ⟨K, hK, h⟩ := exists_isSliceData_of_entries (e := e) (P := P) hC hN
  exact ⟨K, hK, h F hF fun t x i j => (hCb t x i j).2⟩

include hF hFe in
/-- **The change in the coefficients**: at a connection within `1` of a first one the gradient at
the element `π + τ` differs from that at `π` by `s` times the gradient at `η` at the first, up to
the distance of `τ` from `s η` and `s` times the distance of the connections. -/
theorem exists_norm_moverField_sub_le : ∃ K, 0 ≤ K ∧
    ∀ {K₁ K₂ : ℝ} {σ σ' : ℝ → P.Element} (hD : IsSliceData e F (fun t => P.gradient (σ t)) K₁)
      (hD' : IsSliceData e F (fun t => P.gradient (σ' t)) K₂) (t s : ℝ) (η : P.Element)
      {A B : Form M} (hA : IsConnection A) (hB : IsConnection B)
      (hv : IsConnection (pathGradient e F (fun _ => P.gradient η) t A)),
      (∀ a x, ‖B a x - A a x‖ ≤ 1) →
      ‖moverField hD' t hB - moverField hD t hB - s • toFormFields e _ hv‖ ≤
        K * (P.norm (σ' t - σ t - s • η) + |s| * P.norm η * ‖diffField e hA hB‖) := by
  obtain ⟨C, hC, hCb⟩ := exists_abs_frame_entries_le hF hFe
  obtain ⟨G₀, hG₀⟩ := P.exists_norm_gradient_le
  obtain ⟨K₁, hK₁, hK₁b⟩ := exists_sqMean_gradientRemainder_le P
  obtain ⟨K₂, hK₂, hK₂b⟩ := exists_sqMean_gradientDeriv_le P
  set S := 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * |G₀|
  set L := (K₁ * (3 * C + 1) + K₂) * (3 * C)
  refine ⟨3 * C * (|S| + L), by positivity,
    fun {_ _ σ σ'} hD hD' t s η {A B} hA hB hv hAB => ?_⟩
  have hn : ∀ q : P.Element, 0 ≤ P.norm q := fun q =>
    tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hsub : ∀ {y z : Form M}, IsConnection y → IsConnection z → IsConnection (y - z) :=
    fun hy hz => by simpa [sub_eq_add_neg] using hy.add (hz.smul (-1))
  have hA₁ := isConnection_matForm (F t) e hA
  have hB₁ := isConnection_matForm (F t) e hB
  set τ := σ' t - σ t - s • η
  -- the two parts in the first frame
  have h₁ := P.isConnection_gradient τ hB₁
  have h₂ := hsub (P.isConnection_gradient η hB₁) (P.isConnection_gradient η hA₁)
  have hcof : ∀ {p : Form M}, IsConnection p → IsConnection (matForm (cofactorField e (F t)) p) :=
    fun hp => isConnection_matForm_cofactor e _ hp
  have hsplit : moverField hD' t hB - moverField hD t hB - s • toFormFields e _ hv =
      toFormFields e _ (hcof h₁) + s • toFormFields e _ (hcof h₂) := formFields_ext <| by
    have hg : P.gradient (σ' t) (matForm ((F t).transition e) B) =
        P.gradient (σ t) (matForm ((F t).transition e) B) +
          (s • P.gradient η (matForm ((F t).transition e) B) +
            P.gradient τ (matForm ((F t).transition e) B)) := by
      rw [← gradient_smul_element (P := P) s η hB₁, ← gradient_add_element (P := P) _ _ hB₁,
        ← gradient_add_element (P := P) _ _ hB₁]
      simp [τ]
    funext a x
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, map_add, map_sub,
      map_smul, moverField, toPair_toFormFields, Prod.snd_add, Prod.snd_sub, Prod.smul_snd,
      moverForm, pathGradient_eq, hg, matForm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum,
      smul_comm s]
    abel
  have e₁ : ‖toFormFields e _ h₁‖ ≤ |S| * P.norm τ := by
    rw [Submodule.coe_norm]
    refine (norm_fields_le _ (C := |G₀| * P.norm τ) (mul_nonneg (abs_nonneg _) (hn τ))
      fun x => ?_).trans ((mul_assoc _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_abs_self S) (hn τ)))
    rw [toPair_toFormFields]
    exact ⟨by simpa using mul_nonneg (abs_nonneg G₀) (hn τ), fun a =>
      (hG₀ τ _ hB₁ a x).trans (mul_le_mul_of_nonneg_right (le_abs_self G₀) (hn τ))⟩
  have hd := hsub hB hA
  have hd₁ := isConnection_matForm (F t) e hd
  have hsum : matForm ((F t).transition e) A + matForm ((F t).transition e) (B - A) =
      matForm ((F t).transition e) B := by rw [← matForm_add, add_sub_cancel]
  have h₃ : IsConnection (gradientRemainder P η (matForm ((F t).transition e) A)
      (matForm ((F t).transition e) (B - A))) := by
    refine hsub ?_ (isConnection_gradientDeriv P η hA₁ hd₁)
    rw [hsum]
    exact h₂
  have h₄ := isConnection_gradientDeriv P η hA₁ hd₁
  have e₂ : ‖toFormFields e _ h₂‖ ≤ L * P.norm η * ‖diffField e hA hB‖ := by
    rw [show toFormFields e _ h₂ = toFormFields e _ h₃ + toFormFields e _ h₄ from
      formFields_ext <| by simp [gradientRemainder, hsum]]
    have hR : ∀ a x, ‖matForm ((F t).transition e) (B - A) a x‖ ≤ 3 * C + 1 := fun a x =>
      (norm_matForm_apply_le hC (fun x i j => (hCb t x i j).2.1) hAB a x).trans (by linarith)
    have hd' : ‖toFormFields e _ hd₁‖ ≤ 3 * C * ‖diffField e hA hB‖ :=
      norm_toFormFields_matForm_le hd₁ hd hC fun x i j => (hCb t x i j).2.1
    have f₁ : ‖toFormFields e _ h₃‖ ≤ K₁ * P.norm η * (3 * C + 1) * ‖toFormFields e _ hd₁‖ := by
      have := hn η
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [norm_sq_toFormFields, mul_pow _ ‖_‖, norm_sq_toFormFields]
      exact hK₁b η _ _ _ hA₁ hd₁ (by positivity) hR
    have f₂ : ‖toFormFields e _ h₄‖ ≤ K₂ * P.norm η * ‖toFormFields e _ hd₁‖ := by
      have := hn η
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [norm_sq_toFormFields, mul_pow _ ‖_‖, norm_sq_toFormFields]
      exact hK₂b η _ _ hA₁ hd₁
    calc _ ≤ (K₁ * P.norm η * (3 * C + 1) + K₂ * P.norm η) * ‖toFormFields e _ hd₁‖ :=
          (norm_add_le _ _).trans ((add_le_add f₁ f₂).trans_eq (add_mul _ _ _).symm)
      _ ≤ (K₁ * P.norm η * (3 * C + 1) + K₂ * P.norm η) * (3 * C * ‖diffField e hA hB‖) :=
          mul_le_mul_of_nonneg_left hd' (by have := hn η; positivity)
      _ = _ := by simp only [L]; ring
  have g₁ := norm_toFormFields_matForm_le (e := e) (hcof h₁) h₁ hC fun x i j => (hCb t x i j).2.2
  have g₂ := norm_toFormFields_matForm_le (e := e) (hcof h₂) h₂ hC fun x i j => (hCb t x i j).2.2
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hL : 0 ≤ L := by positivity
  have := hn η
  have := hn τ
  calc ‖toFormFields e _ (hcof h₁)‖ + |s| * ‖toFormFields e _ (hcof h₂)‖
      ≤ 3 * C * (|S| * P.norm τ) + |s| * (3 * C * (L * P.norm η * ‖diffField e hA hB‖)) :=
        add_le_add (g₁.trans (mul_le_mul_of_nonneg_left e₁ (by positivity)))
          (mul_le_mul_of_nonneg_left (g₂.trans (mul_le_mul_of_nonneg_left e₂ (by positivity)))
            (abs_nonneg s))
    _ ≤ 3 * C * (|S| + L) * (P.norm τ + |s| * P.norm η * ‖diffField e hA hB‖) := by
        have := mul_nonneg (mul_nonneg (mul_nonneg hC hL) (hn τ)) (zero_le_three (α := ℝ))
        have := mul_nonneg (mul_nonneg (mul_nonneg hC (abs_nonneg S))
          (mul_nonneg (mul_nonneg (abs_nonneg s) (hn η)) (norm_nonneg (diffField e hA hB))))
            (zero_le_three (α := ℝ))
        linarith

end FarTopology.InstantonClosed

end
