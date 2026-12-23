/-
Bounds of all derivatives of the solutions of a contraction, uniform in the surfaces of
coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionPieces
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationJets
import Canon.Lemmas.Analysis.JetBoundedForm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.PathUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionCompactness

/-!
# Jet bounds along contractions

For a long enough middle part, data followed by their reverse are smooth in time, so the gradients
of a contraction with smooth extra coefficients and the surface of a sequence are moving
gradients, with bounds of all derivatives in time uniform in compact sets of parameters and
bounded sets of sequences.  So along a fixed path of frames their solutions with bounded velocity
have bounds of all derivatives in a gauge, uniform in both.

* `FarTopology.InstantonClosed.concatGradient_eq_moving`: the composite as a moving gradient.
* `FarTopology.InstantonClosed.exists_twoGradient_contraction`: the two perturbations of a
  contraction.
* `FarTopology.InstantonClosed.hasUniformPathJetBounds_surfaceGradient`: uniform bounds.
* `FarTopology.InstantonClosed.hasUniformPathJetBounds_surfaceGradient_slice`: at one parameter.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- The derivatives in the second variable of a smooth function of two variables that is constant
at large times are bounded, uniformly in compact sets of the first. -/
theorem exists_bound_iteratedDeriv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × ℝ → E} (hΦ : ContDiff ℝ ∞ Φ) {I : Set ℝ} (hI : IsCompact I) {R : ℝ} {c : E}
    (hc : ∀ r t, R < |t| → Φ (r, t) = c) (k : ℕ) :
    ∃ C : ℝ, ∀ r ∈ I, ∀ t, ‖iteratedDeriv k (fun t => Φ (r, t)) t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hI.prod (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
    (hΦ.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  refine ⟨max C ‖c‖, fun r hr t => ?_⟩
  rcases le_or_gt |t| R with h | h
  · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ((JetBoundedForm.norm_iteratedFDeriv_slice_le hΦ r t k).trans
      (hC (r, t) ⟨hr, abs_le.1 h⟩)).trans (le_max_left _ _)
  · have hev : (fun s => Φ (r, s)) =ᶠ[𝓝 t] fun _ => c :=
      mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds h) fun s hs => hc r s hs
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs
    · exact le_max_right _ _
    · rw [norm_zero]
      exact (norm_nonneg c).trans (le_max_right _ _)

/-- The step of the contraction has no velocity where it is constant. -/
theorem hasDerivAt_contractionStep_of_notMem {r : ℝ} (hr : r ∉ Ioo (1 / 4 : ℝ) (3 / 4)) :
    HasDerivAt contractionStep 0 r := by
  have hd : Differentiable ℝ contractionStep := by
    unfold contractionStep
    exact (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)).comp (by fun_prop)
  obtain ⟨S, hS, hrS, hconst⟩ : ∃ S : Set ℝ, UniqueDiffWithinAt ℝ S r ∧ r ∈ S ∧
      ∀ s ∈ S, contractionStep s = contractionStep r := by
    rcases le_or_gt r (1 / 4) with h | h
    · exact ⟨Iic (1 / 4), uniqueDiffOn_Iic _ r h, h, fun s hs => by
        rw [contractionStep_of_le hs, contractionStep_of_le h]⟩
    · have h' : (3 / 4 : ℝ) ≤ r := not_lt.1 fun h' => hr ⟨h, h'⟩
      exact ⟨Ici (3 / 4), uniqueDiffOn_Ici _ r h', h', fun s hs => by
        rw [contractionStep_of_ge hs, contractionStep_of_ge h']⟩
  have := (hd r).hasDerivAt
  rwa [deriv_eq_zero_of_eventuallyEq_const hS hrS
    (eventually_nhdsWithin_of_forall hconst)] at this

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ}

omit [CompactSpace M] in
/-- **Data followed by their reverse are a moving gradient** when the middle part is long
enough. -/
theorem concatGradient_eq_moving (hT : 1 ≤ T) (t : ℝ) {A : Form M} (hA : IsConnection A) :
    concatGradient H K T t A =
      P.gradient ((1 - Real.smoothTransition (t + T)) • π + coeffElement H (t + T) +
        Real.smoothTransition (t - T) • π) A +
      matForm (cofactorField e' e) (P'.gradient
        ((Real.smoothTransition (t + T) - Real.smoothTransition (t - T)) • π' +
          coeffElement K (t - T)) (matForm (e.transition e') A)) := by
  have hA' := isConnection_matForm e e' hA
  by_cases ht : t ≤ 0
  · have hK : coeffElement K (t - T) = 0 :=
      Subtype.ext (K.coeff_support _ fun h => by linarith [h.1])
    rw [concatGradient, if_pos ht, baseGradient_eq_cofactor,
      Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith), hK, zero_smul, add_zero,
      sub_zero, add_zero, gradient_add_element P _ _ hA, gradient_smul_element P _ _ hA,
      gradient_smul_element P' _ _ hA', matForm_smul]
    abel
  · have hH : coeffElement H (t + T) = 0 :=
      Subtype.ext (H.coeff_support _ fun h => by linarith [h.2, not_le.1 ht])
    rw [concatGradient, if_neg ht, baseGradient_eq_cofactor,
      show (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x).transpose) =
        cofactorField e' e from funext fun x => (cofactorField_symm_eq e e' x).symm,
      Real.smoothTransition.one_of_one_le (show 1 ≤ t + T by linarith [not_le.1 ht]), hH, sub_self,
      zero_smul, zero_add, zero_add, gradient_smul_element P _ _ hA,
      gradient_add_element P' _ _ hA', gradient_smul_element P' _ _ hA', matForm_transition_symm]
    simp only [matForm_add, matForm_smul, matForm_cofactorField_symm]
    abel

omit [CompactSpace M] in
/-- Outside `[-(T + 1), T + 1]` the steps of data followed by their reverse agree and their extra
coefficients vanish. -/
theorem concat_coefficients_far (hT : 1 ≤ T) {t : ℝ} (ht : T + 1 < |t|) :
    Real.smoothTransition (t + T) = Real.smoothTransition (t - T) ∧
      coeffElement H (t + T) = 0 ∧ coeffElement K (t - T) = 0 := by
  rcases le_total t 0 with h | h
  · rw [abs_of_nonpos h] at ht
    exact ⟨by simp only [Real.smoothTransition.zero_of_nonpos (show t + T ≤ 0 by linarith),
        Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith)],
      Subtype.ext (H.coeff_support _ fun h' => by linarith [h'.1]),
      Subtype.ext (K.coeff_support _ fun h' => by linarith [h'.1])⟩
  · rw [abs_of_nonneg h] at ht
    exact ⟨by simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ t + T by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ t - T by linarith)],
      Subtype.ext (H.coeff_support _ fun h' => by linarith [h'.2]),
      Subtype.ext (K.coeff_support _ fun h' => by linarith [h'.2])⟩

variable {c₀ : ℝ → ℝ → ℕ → ℝ} {ρ₀ : ℝ → ℝ → P.Element}

omit [CompactSpace M] in
/-- **The two segments of perturbations of a contraction**: smooth in the parameter and in time,
at rest outside the window, and without velocity where the step and the coefficients have none. -/
theorem exists_twoGradient_contraction {c : ℝ → ℝ → ℕ → ℝ} (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element}
    (hρ : ContDiff ℝ ∞ ρ) (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i)
    (hout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0) :
    ∃ (Φ : ℝ × ℝ → P.Element) (Φ' : ℝ × ℝ → P'.Element),
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ' ∧
      (∀ r t B, IsConnection B → contractionGradient H K T c r t B =
        P.gradient (Φ (r, t)) B + matForm (cofactorField e' e)
          (P'.gradient (Φ' (r, t)) (matForm (e.transition e') B))) ∧
      (∀ r t, T + 1 < |t| → Φ (r, t) = π ∧ Φ' (r, t) = 0) ∧
      ∀ r ∉ Ioo (1 / 4 : ℝ) (3 / 4), ∀ t, deriv (fun s => ρ (s, t)) r = 0 →
        HasDerivAt (fun s => Φ (s, t)) 0 r ∧ HasDerivAt (fun s => Φ' (s, t)) 0 r := by
  set η : ℝ → P.Element := fun t => (1 - Real.smoothTransition (t + T)) • π +
    coeffElement H (t + T) + Real.smoothTransition (t - T) • π with hη
  set η' : ℝ → P'.Element := fun t =>
    (Real.smoothTransition (t + T) - Real.smoothTransition (t - T)) • π' +
      coeffElement K (t - T) with hη'
  have hp : ContDiff ℝ ∞ fun t : ℝ => t + T := contDiff_id.add contDiff_const
  have hm : ContDiff ℝ ∞ fun t : ℝ => t - T := contDiff_id.sub contDiff_const
  have hσ := fun {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) => Real.smoothTransition.contDiff.comp hf
  have hηs : ContDiff ℝ ∞ η := (((contDiff_const.sub (hσ hp)).smul contDiff_const).add
    ((Cylinder.contDiff_of_forall_isBddSmooth (Cylinder.isBddSmooth_coeffElement H)).comp hp)).add
      ((hσ hm).smul contDiff_const)
  have hη's : ContDiff ℝ ∞ η' := (((hσ hp).sub (hσ hm)).smul contDiff_const).add
    ((Cylinder.contDiff_of_forall_isBddSmooth (Cylinder.isBddSmooth_coeffElement K)).comp hm)
  have hs : ContDiff ℝ ∞ contractionStep :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun p => (1 - contractionStep p.1) • η p.2 + contractionStep p.1 • π + ρ p,
    fun p => (1 - contractionStep p.1) • η' p.2,
    (((contDiff_const.sub (hs.comp contDiff_fst)).smul (hηs.comp contDiff_snd)).add
      ((hs.comp contDiff_fst).smul contDiff_const)).add hρ,
    (contDiff_const.sub (hs.comp contDiff_fst)).smul (hη's.comp contDiff_snd),
    fun r t B hB => ?_, fun r t ht => ?_, fun r hr t h0 => ?_⟩
  · have hB' := isConnection_matForm e e' hB
    have hsum : (fun a x => ∑' i, c r t i • P.grad i B a x) = P.gradient (ρ (r, t)) B := by
      simp only [hc]
      rfl
    rw [contractionGradient, hsum, concatGradient_eq_moving H K hT t hB]
    simp only [hη, hη', gradient_add_element P _ _ hB, gradient_smul_element P _ _ hB,
      gradient_add_element P' _ _ hB', gradient_smul_element P' _ _ hB', matForm_add,
      matForm_smul, smul_add]
    abel
  · obtain ⟨h1, h2, h3⟩ := concat_coefficients_far H K hT ht
    simp only [hη, hη', hout r t ht.le, h1, h2, h3, sub_self, zero_smul, smul_zero, add_zero]
    exact ⟨by module, trivial⟩
  · have hst := hasDerivAt_contractionStep_of_notMem hr
    have hρd : HasDerivAt (fun s => ρ (s, t)) 0 r :=
      h0 ▸ ((hρ.differentiable (by simp)).comp (by fun_prop) r).hasDerivAt
    refine ⟨?_, ?_⟩
    · exact ((((hst.const_sub (1 : ℝ)).smul_const (η t)).fun_add (hst.smul_const π)).fun_add
        hρd).congr_deriv (by simp)
    · exact ((hst.const_sub (1 : ℝ)).smul_const (η' t)).congr_deriv (by simp)

omit [CompactSpace M] in
/-- **The gradients of a contraction with surfaces are moving gradients**, with bounds uniform in
compact sets of parameters and bounded sets of sequences. -/
theorem exists_isMovingGradient_surfaceGradient (hT : 1 ≤ T)
    (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2) (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1)
    (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0) {I : Set ℝ} (hI : IsCompact I) (δ : ℝ) :
    ∃ N : ℕ → ℝ, ∀ r ∈ I, ∀ a : lp (fun _ : ℕ => P.Element) 1, ‖a‖ ≤ δ →
      IsMovingGradient P P' N (surfaceGradient H K T c₀ (r, a)) := by
  have := P.completeSpace_element
  obtain ⟨hs, hb⟩ := contDiff_coefficientSurface P T
  choose Cs hCs0 hCs using hb
  obtain ⟨Φ, Φ', hΦ, hΦ', heq, hfar, -⟩ := exists_twoGradient_contraction H K hT
    (ρ := fun p => ρ₀ p.1 p.2) hρ₀ (fun r t i => congrFun (hc₀ r t) i) hout
  choose C hC using exists_bound_iteratedDeriv_slice hΦ hI fun r t h => (hfar r t h).1
  choose C' hC' using exists_bound_iteratedDeriv_slice hΦ' hI fun r t h => (hfar r t h).2
  refine ⟨fun k => max (C k + Cs k * δ) (C' k), fun r hr a ha => ?_⟩
  set S := fun t => coefficientSurface P T a (2 * r - 1 / 2, t)
  have hS : ContDiff ℝ ∞ S := (hs a).comp (contDiff_const.prodMk contDiff_id)
  have hη : ContDiff ℝ ∞ fun t => Φ (r, t) := hΦ.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun t => Φ (r, t) + S t, fun t => Φ' (r, t), hη.add hS,
    hΦ'.comp (contDiff_const.prodMk contDiff_id),
    fun k t => ⟨?_, (hC' k r hr t).trans (le_max_right _ _)⟩, fun t A hA => ?_⟩
  · rw [iteratedDeriv_fun_add (hη.contDiffAt.of_le (by exact_mod_cast le_top))
      (hS.contDiffAt.of_le (by exact_mod_cast le_top))]
    refine ((norm_add_le _ _).trans (add_le_add (hC k r hr t) ?_)).trans (le_max_left _ _)
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ((JetBoundedForm.norm_iteratedFDeriv_slice_le (hs a) _ t k).trans (hCs k a _)).trans
      (mul_le_mul_of_nonneg_left ha (hCs0 k))
  · have hsum : (fun i x => ∑' n, (c₀ + surfaceCoeff P T a) r t n • P.grad n A i x) =
        P.gradient (ρ₀ r t + S t) A := by
      simp only [Pi.add_apply, hc₀]
      rfl
    have hbase : (fun i x => ∑' n, c₀ r t n • P.grad n A i x) = P.gradient (ρ₀ r t) A := by
      simp only [hc₀]
      rfl
    have h := heq r t A hA
    rw [contractionGradient, hbase] at h
    show contractionGradient H K T (c₀ + surfaceCoeff P T a) r t A = _
    rw [contractionGradient, hsum, gradient_add_element P _ _ hA, gradient_add_element P _ _ hA,
      ← add_assoc, h]
    abel

variable [T2Space M] [ConnectedSpace M] {F : ℝ → OrientedFrame o}

/-- **Uniform jet bounds along contractions**: on a fixed path of frames, bounds of all
derivatives of the solutions with bounded velocity, uniform in compact sets of parameters and in
balls of sequences. -/
theorem hasUniformPathJetBounds_surfaceGradient (hT : 1 ≤ T)
    (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2) (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1)
    (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0) (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {I : Set ℝ} (hI : IsCompact I) (δ : ℝ) :
    HasUniformPathJetBounds e F fun x : (I ×ˢ Metric.ball (0 : lp (fun _ : ℕ => P.Element) 1) δ :
      Set (ℝ × lp (fun _ : ℕ => P.Element) 1)) => surfaceGradient H K T c₀ x.1 := by
  intro V L d hd
  obtain ⟨N, hN⟩ := exists_isMovingGradient_surfaceGradient H K hT hρ₀ hc₀ hout hI δ
  have hFR : ∀ t, F t = F (max (-(T + 1)) (min (T + 1) t)) := fun t => by
    rcases le_total t (-(T + 1)) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h,
        hFe t (le_abs.2 (Or.inr (by linarith))), hFe (-(T + 1)) (le_abs.2 (Or.inr (by linarith)))]
    rcases le_total t (T + 1) with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right (by linarith), hFe t (le_abs.2 (Or.inl h')),
        hFe (T + 1) (le_abs.2 (Or.inl le_rfl))]
  obtain ⟨B, hB⟩ := exists_components_jet_bound (F := fun _ => F) hF.const_family
    (isCompact_singleton (x := (0 : ℝ))) (by linarith) (fun _ _ => hFR) P P' N V L hd
  exact ⟨B, fun x => hB 0 rfl _ (hN x.1.1 x.2.1 x.1.2 (mem_ball_zero_iff.1 x.2.2).le)⟩

/-- **Uniform jet bounds at one parameter**, in balls of sequences. -/
theorem hasUniformPathJetBounds_surfaceGradient_slice (hT : 1 ≤ T) {r : ℝ}
    (hρ₀ : ContDiff ℝ ∞ (ρ₀ r)) (hc₀ : ∀ t, c₀ r t = (ρ₀ r t).1)
    (hout : ∀ t, T + 1 ≤ |t| → ρ₀ r t = 0) (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) (δ : ℝ) :
    HasUniformPathJetBounds e F fun a : Metric.ball (0 : lp (fun _ : ℕ => P.Element) 1) δ =>
      surfaceGradient H K T c₀ (r, a.1) := fun V L d hd => by
  obtain ⟨B, hB⟩ := hasUniformPathJetBounds_surfaceGradient H K (c₀ := fun _ => c₀ r)
    (ρ₀ := fun _ => ρ₀ r) hT (hρ₀.comp contDiff_snd) (fun _ => hc₀) (fun _ => hout) hF hFe
    (isCompact_singleton (x := r)) δ V L d hd
  exact ⟨B, fun a => hB ⟨(r, a.1), rfl, a.2⟩⟩

end FarTopology.InstantonClosed

end
