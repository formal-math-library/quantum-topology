/-
The estimates of a path of forms in the jet norms and the equations of the velocity of a solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.Bootstrap
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GradientJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.FamilyGrowth
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Canon.Lemmas.InstantonFloer.Closed.HessianCovariance

/-!
# The slices of the velocity

A one-form without a function is a pair on which the extended Hessian of the frame is the
coderivative and the rotation.  So paths of forms obey the interior estimate and the elliptic
estimate in the jet norms.  Where a path solves the flow equation, the velocity is closed for the
coderivative of the connection and moves by its rotation and the derivative of the gradient.

* `FarTopology.InstantonClosed.exists_integral_formJet_le`: the interior estimate for forms.
* `FarTopology.InstantonClosed.exists_formJet_succ_le`: the elliptic estimate for forms.
* `FarTopology.InstantonClosed.covAdjoint_zero_velocity`,
  `FarTopology.InstantonClosed.formVelocity_velocity`: the equations of the velocity.
* `FarTopology.InstantonClosed.formJet_one_conj_le`: the first order of a conjugate.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] in
/-- The jet norms of a form of sums. -/
theorem formJet_add_le (k : ℕ) {b c : Form M} (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a))
    (hc : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c a)) :
    formJet e k (b + c) ≤ formJet e k b + formJet e k c := by
  rw [formJet, formJet, formJet, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => jetNorm_add_le e.isFrame k (hb a) (hc a)

omit [T2Space M] in
/-- The jet norms of a form of differences. -/
theorem formJet_sub_le (k : ℕ) {b c : Form M} (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a))
    (hc : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c a)) :
    formJet e k (b - c) ≤ formJet e k b + formJet e k c := by
  rw [formJet, formJet, formJet, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => jetNorm_sub_le e.isFrame k (hb a) (hc a)

omit [T2Space M] in
/-- The vector of a pair is bounded by its parts. -/
theorem exists_jetNorm_pairVec_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℍ[ℝ]) (b : Form M),
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → (∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) →
      jetNorm e.toFun k (pairVec (f, b)) ≤ C * (jetNorm e.toFun k f + formJet e k b) := by
  refine ⟨∑ l : Fin 4, ‖valueSlot l‖, Finset.sum_nonneg fun l _ => norm_nonneg (valueSlot l),
    fun f b hf hb => (jetNorm_le_sum_components (contMDiff_pairVec hf hb) k).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg (valueSlot l))
  have h0 := formJet_nonneg (e := e) k b
  have h1 := jetNorm_nonneg (e := e.toFun) k f
  have h2 : ∀ a, (fun x => pairVec ((f, b) : Pair M) x a.succ) = b a := fun a => funext fun x => by
    fin_cases a <;> simp [pairVec]
  refine Fin.cases ?_ (fun a => ?_) l
  · rw [show (fun x => pairVec ((f, b) : Pair M) x 0) = f from funext fun x => by simp [pairVec]]
    linarith
  · rw [h2 a]
    linarith [jetNorm_le_formJet (e := e) k b a]

omit [T2Space M] in
/-- A form is bounded by the vector of a pair that contains it. -/
theorem exists_formJet_le_pairVec (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℍ[ℝ]) (b : Form M),
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → (∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) →
      formJet e k b ≤ C * jetNorm e.toFun k (pairVec (f, b)) := by
  refine ⟨∑ a : Fin 3, ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ‖,
    Finset.sum_nonneg fun a _ => ContinuousLinearMap.opNorm_nonneg _, fun f b hf hb => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => le_of_eq_of_le ?_
    (jetNorm_clm_le e.isFrame (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ) k
      (contMDiff_pairVec hf hb))
  congr 1
  funext x
  fin_cases a <;> simp [pairVec]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The system of the frame on a form is its coderivative and its rotation. -/
theorem systemApply_pairVec {w : Form M} (hw : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w a)) :
    systemApply hessianSymbol (zeroOrder e 0) e.toFun (pairVec ((0, w) : Pair M)) =
      pairVec ((covAdjoint e 0 w, starCovCurl e 0 w) : Pair M) := by
  funext x
  rw [systemApply, ← pairVec_extendedHessian_eq e 0 (u := ((0, w) : Pair M)) contMDiff_const hw]
  have h0 : ∀ a, covDeriv e 0 (0 : M → ℍ[ℝ]) a x = 0 := fun a => by
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Pi.zero_def, Ring.lie_def]
  ext l : 1
  fin_cases l <;> simp [pairVec, extendedHessian, h0]

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The vectors of a smooth path of forms are a smooth family. -/
theorem isSmoothFamily_pairVec {w : ℝ → Form M} (hw : IsSmoothPath w) :
    IsSmoothFamily fun t => pairVec ((0, w t) : Pair M) := by
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
    (Fin 4 → ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])).contMDiff.comp ?_
  refine contMDiff_pi_space.2 fun l => ?_
  fin_cases l
  · exact contMDiff_const
  · exact hw 0
  · exact hw 1
  · exact hw 2

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The coderivative and the rotation of a smooth path of forms are smooth. -/
theorem isSmoothFamily_covAdjoint_starCovCurl {w : ℝ → Form M} (hw : IsSmoothPath w) :
    IsSmoothFamily (fun t => covAdjoint e 0 (w t)) ∧
      IsSmoothPath fun t => starCovCurl e 0 (w t) := by
  have h := isSmoothFamily_systemApply e (σ := hessianSymbol)
    (contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const) (isSmoothFamily_pairVec hw)
  simp only [systemApply_pairVec fun a => contMDiff_slice (hw a) _] at h
  exact ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp h, fun a =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ).contMDiff.comp h).congr fun p => by
      fin_cases a <;> simp [pairVec]⟩

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The derivative in time of the vectors of a path of forms. -/
theorem timePartial_pairVec {w : ℝ → Form M} (hw : IsSmoothPath w) (t : ℝ) :
    timePartial (fun t => pairVec ((0, w t) : Pair M)) t =
      pairVec ((0, formVelocity w t) : Pair M) := by
  funext x
  refine HasDerivAt.deriv ?_
  have h : ∀ l : Fin 4, HasDerivAt (fun s => (![(0 : ℍ[ℝ]), w s 0 x, w s 1 x, w s 2 x]) l)
      ((![(0 : ℍ[ℝ]), formVelocity w t 0 x, formVelocity w t 1 x, formVelocity w t 2 x]) l) t :=
    fun l => by
      fin_cases l
      · exact hasDerivAt_const t _
      · exact hasDerivAt_formVelocity hw t 0 x
      · exact hasDerivAt_formVelocity hw t 1 x
      · exact hasDerivAt_formVelocity hw t 2 x
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
    (Fin 4 → ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.2 h)

omit [T2Space M] in
/-- The jet norms along a smooth path of forms are continuous. -/
theorem continuous_formJet {w : ℝ → Form M} (hw : IsSmoothPath w) (k : ℕ) :
    Continuous fun t => formJet e k (w t) :=
  continuous_finsetSum _ fun a _ => continuous_jetNorm e (hw a) k

/-- The system of the frame is symmetric in square mean. -/
theorem integral_inner_systemApply_zeroOrder {f g : M → PairValue}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ g) :
    ∫ x, ⟪systemApply hessianSymbol (zeroOrder e 0) e.toFun f x, g x⟫
        ∂Manifold.frameVolume e.toFun =
      ∫ x, ⟪f x, systemApply hessianSymbol (zeroOrder e 0) e.toFun g x⟫
        ∂Manifold.frameVolume e.toFun := by
  obtain ⟨hf1, hf2⟩ := contMDiff_valuePair hf
  obtain ⟨hg1, hg2⟩ := contMDiff_valuePair hg
  have hs : ∀ {f : M → PairValue}, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ f → ∀ x,
      systemApply hessianSymbol (zeroOrder e 0) e.toFun f x =
        pairVec (extendedHessian e 0 (valuePair f)) x := fun {f} hf x => by
    rw [pairVec_extendedHessian_eq e 0 (contMDiff_valuePair hf).1 (contMDiff_valuePair hf).2,
      pairVec_valuePair]
    rfl
  have h := integral_inner_extendedHessian e 0 (fun _ => ⟨contMDiff_const, fun _ => by simp⟩)
    _ _ hf1 hf2 hg1 hg2
  simp only [← inner_pairVec, pairVec_valuePair] at h
  simp only [hs hf, hs hg]
  exact h

/-- **The elliptic estimate for forms.** -/
theorem exists_formJet_succ_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Form M, IsConnection w →
    formJet e (k + 1) w ≤ C * (jetNorm e.toFun k (covAdjoint e 0 w) +
      formJet e k (starCovCurl e 0 w) + formJet e k w) := by
  obtain ⟨G, hG0, hG⟩ := jetNorm_succ_le_of_diracType e.isFrame inner_hessianSymbol
    hessianSymbol_clifford (contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const) k
  obtain ⟨A, hA0, hA⟩ := exists_jetNorm_pairVec_le (e := e) k
  obtain ⟨B, hB0, hB⟩ := exists_formJet_le_pairVec (e := e) (k + 1)
  refine ⟨B * (G * A), by positivity, fun w hw => ?_⟩
  have hws : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w a) := fun a => (hw a).1
  have hd := isSmoothFamily_covAdjoint_starCovCurl (e := e) (w := fun _ => w)
    fun a => (hws a).comp contMDiff_snd
  refine (hB 0 w contMDiff_const hws).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hG _ (contMDiff_pairVec contMDiff_const hws)).trans ?_) hB0
  rw [systemApply_pairVec hws, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (add_le_add
    (hA _ _ (contMDiff_slice hd.1 0) fun a => contMDiff_slice (hd.2 a) 0)
    (hA 0 w contMDiff_const hws)) ?_) hG0
  have h0 : jetNorm e.toFun k (0 : M → ℍ[ℝ]) ≤ 0 := by
    simpa using jetNorm_sum_le e.isFrame k (∅ : Finset (Fin 3)) (f := fun a => w a) hws
  nlinarith

/-- **The interior estimate for paths of forms.** -/
theorem exists_integral_formJet_le (k : ℕ) {δ L : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : ℝ → Form M, IsSmoothPath w → ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L →
      ∫ t in (a + δ)..(b - δ), (formJet e (k + 1) (w t) ^ 2 + formJet e k (formVelocity w t) ^ 2) ≤
        C * ∫ t in a..b, (jetNorm e.toFun k (covAdjoint e 0 (w t)) ^ 2 +
          formJet e k (formVelocity w t - starCovCurl e 0 (w t)) ^ 2 + formJet e k (w t) ^ 2) := by
  obtain ⟨G, hG0, hG⟩ := exists_integral_jetNorm_le e
    (contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const)
    (fun f g hf hg => integral_inner_systemApply_zeroOrder hf hg) inner_hessianSymbol
    hessianSymbol_clifford k (L := L) hδ
  obtain ⟨A, hA0, hA⟩ := exists_jetNorm_pairVec_le (e := e) k
  obtain ⟨B, hB0, hB⟩ := exists_formJet_le_pairVec (e := e) (k + 1)
  obtain ⟨B', hB0', hB'⟩ := exists_formJet_le_pairVec (e := e) k
  refine ⟨(B ^ 2 + B' ^ 2) * (G * (3 * A ^ 2)), by positivity, fun w hw a b hab hbL => ?_⟩
  have hv := isSmoothPath_formVelocity hw
  obtain ⟨hd, hc⟩ := isSmoothFamily_covAdjoint_starCovCurl (e := e) hw
  have hu := isSmoothFamily_pairVec hw
  have hs : ∀ {c : ℝ → Form M}, IsSmoothPath c → ∀ t a,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c t a) := fun hc t a => contMDiff_slice (hc a) t
  set u := fun t => pairVec ((0, w t) : Pair M) with hu'
  set R := fun t => jetNorm e.toFun k (covAdjoint e 0 (w t)) ^ 2 +
    formJet e k (formVelocity w t - starCovCurl e 0 (w t)) ^ 2 + formJet e k (w t) ^ 2
  have hfs : IsSmoothPath fun t => formVelocity w t - starCovCurl e 0 (w t) := fun a =>
    (hv a).sub (hc a)
  have hR : Continuous R := (((continuous_jetNorm e hd k).pow 2).add
    ((continuous_formJet hfs k).pow 2)).add ((continuous_formJet hw k).pow 2)
  have hf : ∀ t, evolutionDefect e hessianSymbol (zeroOrder e 0) u t =
      pairVec ((-covAdjoint e 0 (w t), formVelocity w t - starCovCurl e 0 (w t)) : Pair M) :=
    fun t => by
      funext x
      rw [evolutionDefect, Pi.sub_apply, timePartial_pairVec hw, hu',
        systemApply_pairVec (hs hw t)]
      ext l : 1
      fin_cases l <;> simp [pairVec]
  have hz : ∀ {s : ℝ}, jetNorm e.toFun k (0 : M → ℍ[ℝ]) ≤ 0 := fun {s} => by
    simpa using jetNorm_sum_le e.isFrame k (∅ : Finset (Fin 3)) (f := fun a => w s a) (hs hw s)
  have hright : ∀ t, jetNorm e.toFun k (evolutionDefect e hessianSymbol (zeroOrder e 0) u t) ^ 2 +
      jetNorm e.toFun k (u t) ^ 2 ≤ 3 * A ^ 2 * R t := fun t => by
    have h1 := hA (-covAdjoint e 0 (w t)) (formVelocity w t - starCovCurl e 0 (w t))
      (contMDiff_slice hd t).neg (hs hfs t)
    rw [← hf] at h1
    have h2 := hA 0 (w t) contMDiff_const (hs hw t)
    have hn : jetNorm e.toFun k (-covAdjoint e 0 (w t)) ≤
        jetNorm e.toFun k (covAdjoint e 0 (w t)) := by
      refine le_trans (jetNorm_clm_le e.isFrame (-ContinuousLinearMap.id ℝ ℍ[ℝ]) k
        (contMDiff_slice hd t)) (mul_le_of_le_one_left (jetNorm_nonneg _ _) ?_)
      rw [norm_neg]
      exact ContinuousLinearMap.norm_id_le
    have h1' := pow_le_pow_left₀ (jetNorm_nonneg _ _)
      (h1.trans (mul_le_mul_of_nonneg_left (add_le_add hn le_rfl) hA0)) 2
    have h2' : jetNorm e.toFun k (u t) ^ 2 ≤ (A * formJet e k (w t)) ^ 2 :=
      pow_le_pow_left₀ (jetNorm_nonneg _ _)
        (h2.trans (mul_le_mul_of_nonneg_left (by linarith [hz (s := t)]) hA0)) 2
    simp only [R]
    nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (jetNorm e.toFun k (covAdjoint e 0 (w t)) -
      formJet e k (formVelocity w t - starCovCurl e 0 (w t)))),
      mul_nonneg (sq_nonneg A) (sq_nonneg (formJet e k (w t)))]
  have hleft : ∀ t, formJet e (k + 1) (w t) ^ 2 + formJet e k (formVelocity w t) ^ 2 ≤
      (B ^ 2 + B' ^ 2) *
        (jetNorm e.toFun (k + 1) (u t) ^ 2 + jetNorm e.toFun k (timePartial u t) ^ 2) := fun t => by
    have h1 := pow_le_pow_left₀ (formJet_nonneg _ _) (hB 0 (w t) contMDiff_const (hs hw t)) 2
    have h2 := pow_le_pow_left₀ (formJet_nonneg _ _)
      (hB' 0 (formVelocity w t) contMDiff_const (hs hv t)) 2
    rw [← timePartial_pairVec hw] at h2
    simp only [hu'] at h1 h2 ⊢
    nlinarith [mul_nonneg (sq_nonneg B')
        (sq_nonneg (jetNorm e.toFun (k + 1) (pairVec ((0, w t) : Pair M)))),
      mul_nonneg (sq_nonneg B) (sq_nonneg (jetNorm e.toFun k
        (timePartial (fun t => pairVec ((0, w t) : Pair M)) t)))]
  have hq : Continuous fun t =>
      jetNorm e.toFun (k + 1) (u t) ^ 2 + jetNorm e.toFun k (timePartial u t) ^ 2 :=
    ((continuous_jetNorm e hu _).pow 2).add
      ((continuous_jetNorm e (contMDiff_timeDeriv hu) k).pow 2)
  calc ∫ t in (a + δ)..(b - δ), (formJet e (k + 1) (w t) ^ 2 + formJet e k (formVelocity w t) ^ 2)
      ≤ ∫ t in (a + δ)..(b - δ), (B ^ 2 + B' ^ 2) *
          (jetNorm e.toFun (k + 1) (u t) ^ 2 + jetNorm e.toFun k (timePartial u t) ^ 2) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((((continuous_formJet hw _).pow 2).add
            ((continuous_formJet hv k).pow 2)).intervalIntegrable _ _)
          ((hq.const_mul _).intervalIntegrable _ _) fun t _ => hleft t
    _ ≤ (B ^ 2 + B' ^ 2) * (G * ∫ t in a..b,
          (jetNorm e.toFun k (evolutionDefect e hessianSymbol (zeroOrder e 0) u t) ^ 2 +
            jetNorm e.toFun k (u t) ^ 2)) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hG u hu a b hab hbL) (by positivity)
    _ ≤ (B ^ 2 + B' ^ 2) * (G * ∫ t in a..b, 3 * A ^ 2 * R t) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on (by linarith) ?_
            ((hR.const_mul _).intervalIntegrable _ _) fun t _ => hright t) hG0) (by positivity)
        have hE : IsSmoothFamily (evolutionDefect e hessianSymbol (zeroOrder e 0) u) :=
          (contMDiff_timeDeriv hu).sub (isSmoothFamily_systemApply e
            (contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const) hu)
        exact (((continuous_jetNorm e hE k).pow 2).add
          ((continuous_jetNorm e hu k).pow 2)).intervalIntegrable _ _
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

/-- **The jet norms of a path of forms at one time** are bounded by those at another and the
velocity. -/
theorem exists_formJet_growth (k : ℕ) (L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ → Form M,
    IsSmoothPath w → ∀ s t : ℝ, |t - s| ≤ L →
      formJet e k (w t) ^ 2 ≤
        C * (formJet e k (w s) ^ 2 + |∫ r in s..t, formJet e k (formVelocity w r) ^ 2|) := by
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_growth (P := ℍ[ℝ]) e k L
  refine ⟨9 * C, by positivity, fun w hw s t hst => ?_⟩
  have hv := isSmoothPath_formVelocity hw
  have hle : ∀ (b : Form M) (a : Fin 3), jetNorm e.toFun k (b a) ^ 2 ≤ formJet e k b ^ 2 :=
    fun b a => pow_le_pow_left₀ (jetNorm_nonneg _ _) (jetNorm_le_formJet k b a) 2
  have h : ∀ a, jetNorm e.toFun k (w t a) ^ 2 ≤
      C * (formJet e k (w s) ^ 2 + |∫ r in s..t, formJet e k (formVelocity w r) ^ 2|) := fun a => by
    refine (hC (fun r => w r a) (hw a) s t hst).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hle _ a) ?_) hC0)
    rw [← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq, ← Real.norm_eq_abs,
      intervalIntegral.norm_intervalIntegral_eq,
      Real.norm_of_nonneg (integral_nonneg fun r => sq_nonneg _),
      Real.norm_of_nonneg (integral_nonneg fun r => sq_nonneg _)]
    exact setIntegral_mono_on
      (((continuous_jetNorm e (hv a) k).pow 2).integrableOn_uIoc)
      (((continuous_formJet hv k).pow 2).integrableOn_uIoc) measurableSet_uIoc
      fun r _ => hle (formVelocity w r) a
  rw [show formJet e k (w t) = jetNorm e.toFun k (w t 0) + jetNorm e.toFun k (w t 1) +
    jetNorm e.toFun k (w t 2) from Fin.sum_univ_three _]
  nlinarith [h 0, h 1, h 2, sq_nonneg (jetNorm e.toFun k (w t 0) - jetNorm e.toFun k (w t 1)),
    sq_nonneg (jetNorm e.toFun k (w t 1) - jetNorm e.toFun k (w t 2)),
    sq_nonneg (jetNorm e.toFun k (w t 0) - jetNorm e.toFun k (w t 2))]

section Solution

variable (P : PerturbationFamily e) (π : P.Element) {B : ℝ → Form M} (hB : IsSmoothPath B)
  (hB' : ∀ t, IsConnection (B t)) {a b : ℝ}
  (hflow : ∀ t ∈ Icc a b, formVelocity B t = vectorField P π (B t))

include hB' hflow

/-- **The velocity of a solution is closed for the coderivative of the connection.** -/
theorem covAdjoint_zero_velocity {t : ℝ} (ht : t ∈ Icc a b) (x : M) :
    covAdjoint e 0 (formVelocity B t) x = ∑ i, ⁅B t i x, formVelocity B t i x⁆ := by
  have h := congrFun (covAdjoint_vectorField P π (hB' t)) x
  rw [← hflow t ht, Pi.zero_apply] at h
  simp only [covAdjoint, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero,
    Fin.sum_univ_three] at h ⊢
  rw [← sub_eq_zero, ← h]
  abel

include hB

omit [T2Space M] in
/-- **The velocity of a solution moves by the rotation and the derivative of the gradient.** -/
theorem formVelocity_velocity (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) (i : Fin 3) (x : M) :
    formVelocity (formVelocity B) t i x - starCovCurl e 0 (formVelocity B t) i x =
      ⁅B t (i + 1) x, formVelocity B t (i + 2) x⁆ - ⁅B t (i + 2) x, formVelocity B t (i + 1) x⁆ +
        P.gradientDeriv π (B t) (formVelocity B t) i x := by
  have h1 := (hasDerivAt_formVelocity (isSmoothPath_formVelocity hB) t i x).hasDerivWithinAt
    (s := Icc a b)
  have h2 := (hasDerivAt_vectorField_path (π := π) hB hB' t i x).hasDerivWithinAt (s := Icc a b)
  have h3 := h1.congr_of_mem (fun s hs => (congrFun (congrFun (hflow s hs) i) x).symm) ht
  rw [(uniqueDiffOn_Icc hab t ht).eq_deriv _ h3 h2]
  simp only [starCovCurl, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero,
    sub_zero]
  abel

variable {k : ℕ} {Q : ℝ} {t : ℝ}

/-- The brackets with the connection bound the coderivative of the velocity. -/
theorem jetNorm_covAdjoint_velocity_le (ht : t ∈ Icc a b)
    (hQ : ∀ i j, jetNorm e.toFun k (fun x => ⁅B t i x, formVelocity B t j x⁆) ≤ Q) :
    jetNorm e.toFun k (covAdjoint e 0 (formVelocity B t)) ≤ 3 * Q := by
  have hs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅B t i x, formVelocity B t i x⁆ :=
    fun i => by
      simp only [← bracketMul_apply]
      exact Manifold.contMDiff_bilin bracketMul (hB' t i).1
        (isConnection_formVelocity hB hB' t i).1
  rw [show covAdjoint e 0 (formVelocity B t) = ∑ i, fun x => ⁅B t i x, formVelocity B t i x⁆ from
    funext fun x => by rw [covAdjoint_zero_velocity P π hB' hflow ht, Finset.sum_apply]]
  refine (jetNorm_sum_le e.isFrame k _ hs).trans ((Finset.sum_le_sum fun i _ => hQ i i).trans_eq ?_)
  simp

omit [T2Space M] in
/-- The brackets with the connection and the derivative of the gradient bound the defect of the
velocity in the evolution by the rotation of the frame. -/
theorem formJet_velocityDefect_le (hab : a < b) (ht : t ∈ Icc a b)
    (hQ : ∀ i j, jetNorm e.toFun k (fun x => ⁅B t i x, formVelocity B t j x⁆) ≤ Q) :
    formJet e k (formVelocity (formVelocity B) t - starCovCurl e 0 (formVelocity B t)) ≤
      6 * Q + formJet e k (P.gradientDeriv π (B t) (formVelocity B t)) := by
  have hv := isSmoothPath_formVelocity hB
  have hp : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅B t i x, formVelocity B t j x⁆ :=
    fun i j => by
      simp only [← bracketMul_apply]
      exact Manifold.contMDiff_bilin bracketMul (hB' t i).1
        (isConnection_formVelocity hB hB' t j).1
  set T : Form M := fun i => (fun x => ⁅B t (i + 1) x, formVelocity B t (i + 2) x⁆) -
    fun x => ⁅B t (i + 2) x, formVelocity B t (i + 1) x⁆
  have hT : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (T i) := fun i => (hp _ _).sub (hp _ _)
  have heq : formVelocity (formVelocity B) t - starCovCurl e 0 (formVelocity B t) =
      T + P.gradientDeriv π (B t) (formVelocity B t) := funext fun i => funext fun x => by
    simp only [Pi.sub_apply, Pi.add_apply, T]
    exact formVelocity_velocity P π hB hB' hflow hab ht i x
  have hg : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      (P.gradientDeriv π (B t) (formVelocity B t) i) := fun i => by
    have h : P.gradientDeriv π (B t) (formVelocity B t) i =
        (formVelocity (formVelocity B) t i - starCovCurl e 0 (formVelocity B t) i) - T i :=
      eq_sub_of_add_eq' (congrFun heq i).symm
    rw [h]
    exact ((contMDiff_slice (isSmoothPath_formVelocity hv i) t).sub (contMDiff_slice
      ((isSmoothFamily_covAdjoint_starCovCurl (e := e) hv).2 i) t)).sub (hT i)
  rw [heq]
  refine (formJet_add_le k hT hg).trans (add_le_add ?_ le_rfl)
  refine (Finset.sum_le_sum (g := fun _ => 2 * Q) fun i _ => ?_).trans_eq
    (by simp; ring)
  exact (jetNorm_sub_le e.isFrame k (hp _ _) (hp _ _)).trans
    (by linarith [hQ (i + 1) (i + 2), hQ (i + 2) (i + 1)])

end Solution

omit [T2Space M] in
/-- A solution on an interval stays one in a fixed gauge. -/
theorem formVelocity_gaugeTransform_of_mem (P : PerturbationFamily e) (π : P.Element)
    {B : ℝ → Form M} (hB : IsSmoothPath B) (hB' : ∀ t, IsConnection (B t)) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {t : ℝ} (h : formVelocity B t = vectorField P π (B t)) :
    formVelocity (fun t => gaugeTransform e g (B t)) t =
      vectorField P π (gaugeTransform e g (B t)) := funext fun i => funext fun x => by
  rw [(isSmoothPath_gaugeTransform (e := e) hB hg).2 t, h]
  simp only [vectorField, Pi.add_apply, starCurvature_gaugeTransform e hg (hB' t),
    P.gradient_gaugeTransform π hg (hB' t), mul_add, add_mul]

omit [T2Space M] in
/-- **The first order of a conjugate** by a gauge transformation: that of the form and the bound of
the form times the connections. -/
theorem formJet_one_conj_le {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) {V : ℝ} (hV : 0 ≤ V) (hbV : ∀ i x, ‖b i x‖ ≤ V) :
    formJet e 1 (fun i x => star (g x) * b i x * g x) ≤
      formJet e 1 b + 6 * V * (formJet e 0 A + formJet e 0 (gaugeTransform e g A)) := by
  have hgA := isConnection_gaugeTransform e hg hA
  have key : ∀ i j, meanNorm e.toFun (Manifold.frameDeriv e.toFun j
      fun x => star (g x) * b i x * g x) ≤ meanNorm e.toFun (Manifold.frameDeriv e.toFun j (b i)) +
        2 * V * (meanNorm e.toFun (A j) + meanNorm e.toFun (gaugeTransform e g A j)) :=
      fun i j => by
    set p := fun x => star (g x) * e.deriv j (b i) x * g x
    set q := fun x => star (g x) * ⁅A j x, b i x⁆ * g x
    set r := fun x => ⁅gaugeTransform e g A j x, star (g x) * b i x * g x⁆
    have hcA := (hA j).1.continuous
    have hcg := hg.1.continuous
    have hcb := (hb i).1.continuous
    have hcd := (e.contMDiff_deriv j (hb i).1).continuous
    have hcgA := (hgA j).1.continuous
    have hp : Continuous p := (hcg.star.mul hcd).mul hcg
    have hq : Continuous q := by
      simp only [q, Ring.lie_def]
      exact (hcg.star.mul ((hcA.mul hcb).sub (hcb.mul hcA))).mul hcg
    have hr : Continuous r := by
      simp only [r, Ring.lie_def]
      exact (hcgA.mul ((hcg.star.mul hcb).mul hcg)).sub (((hcg.star.mul hcb).mul hcg).mul hcgA)
    have he : (Manifold.frameDeriv e.toFun j fun x => star (g x) * b i x * g x) = p + (q - r) :=
      funext fun x => by
        have h := eq_sub_of_add_eq (deriv_conj_add_lie e hg A (hb i).1 j x)
        show e.deriv j (fun y => star (g y) * b i y * g y) x = _
        rw [h]
        simp only [p, q, r, Pi.add_apply, Pi.sub_apply, mul_add, add_mul]
        abel
    have hlie : ∀ u w : ℍ[ℝ], ‖w‖ ≤ V → ‖⁅u, w⁆‖ ≤ 2 * V * ‖u‖ := fun u w hw => by
      rw [Ring.lie_def]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      nlinarith [norm_nonneg u, norm_nonneg w]
    rw [he, mul_add (2 * V)]
    refine (meanNorm_add_le e.isFrame hp (hq.sub hr)).trans (add_le_add ?_ ?_)
    · exact (meanNorm_le_mul e.isFrame hcd zero_le_one fun x => by
        simp [p, norm_star_mul_mul hg]).trans_eq (one_mul _)
    · rw [show q - r = q + -r from sub_eq_add_neg q r]
      refine (meanNorm_add_le e.isFrame hq hr.neg).trans (add_le_add ?_ ?_)
      · exact meanNorm_le_mul e.isFrame hcA (by positivity) fun x => by
          simp only [q, norm_star_mul_mul hg]
          exact hlie _ _ (hbV i x)
      · exact meanNorm_le_mul e.isFrame hcgA (by positivity) fun x => by
          simp only [r, Pi.neg_apply, norm_neg]
          exact hlie _ _ (by rw [norm_star_mul_mul hg]; exact hbV i x)
  have h0 : ∀ i, meanNorm e.toFun (fun x => star (g x) * b i x * g x) ≤ meanNorm e.toFun (b i) :=
    fun i => (meanNorm_le_mul e.isFrame (hb i).1.continuous zero_le_one fun x => by
      simp [norm_star_mul_mul hg]).trans_eq (one_mul _)
  simp only [formJet, jetNorm, Fin.sum_univ_three]
  linarith [key 0 0, key 0 1, key 0 2, key 1 0, key 1 1, key 1 2, key 2 0, key 2 1, key 2 2,
    h0 0, h0 1, h0 2]

end FarTopology.InstantonClosed
