/-
The switch theory of moving gradients at one path of frames, for contractions and composites.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.PathSwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.UniformFramings

/-!
# The switch theory at one path of frames

Let the frames rest at the first outside an interval and let two perturbations, there `π` and
zero, move continuously with a parameter, uniformly in the time.  Along a curve of parameters and
of paths with ends the terms of the operators then move continuously, on one path of frames.  So
framings frame nearby squares continuously and glue beyond one distance, and the data have a switch
theory.  Contractions at one path of frames, with moving coefficients, and composites are
instances.

## Main results

* `FarTopology.InstantonClosed.exists_isContinuousFraming_pathCurve`: stability.
* `FarTopology.InstantonClosed.exists_switchModels_pathCurve`: the models along a curve.
* `FarTopology.InstantonClosed.hasMovingSwitchTheory_fixedFrames`: the switch theory.
* `FarTopology.InstantonClosed.hasMovingSwitchTheory_contraction`: contractions.
* `FarTopology.InstantonClosed.eventually_hasMovingSwitchTheory_composite`: composites.
-/

open Set Filter Module Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A smooth path of frames is a smooth constant family of paths of frames. -/
theorem contMDiff_transition_const {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) (a b : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.2) p.2 a b := by
  have h : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : (ℝ × ℝ) × M => (p.1.2, p.2) :=
    ContMDiff.prodMk (f := fun p : (ℝ × ℝ) × M => p.1.2) (g := Prod.snd)
      (contDiff_snd.comp_contMDiff contMDiff_fst) contMDiff_snd
  have hc := (hF a b).comp h
  simp only [Function.comp_def] at hc
  exact hc

variable {P' : PerturbationFamily e'} {F : ℝ → OrientedFrame o} {G : ℝ → ℝ → Form M → Form M}
  {η : ℝ → ℝ → P.Element} {η' : ℝ → ℝ → P'.Element} {a : ℝ}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ r j, IsBddSmooth j (η r))
  (hη' : ∀ r j, IsBddSmooth j (η' r)) (hπ : ∀ r t, a < |t| → η r t = π)
  (hπ' : ∀ r t, a < |t| → η' r t = 0)
  (hG : ∀ r t B, IsConnection B → G r t B = P.gradient (η r t) B + matForm (cofactorField e' e)
    (P'.gradient (η' r t) (matForm (e.transition e') B)))
  (hηc : ∀ s₀, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ t, ‖η s t - η s₀ t‖ ≤ ε)
  (hη'c : ∀ s₀, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ t, ‖η' s t - η' s₀ t‖ ≤ ε)
  {α β : Form M} {r : ℝ → ℝ} (hr : ContinuousOn r (Icc (0 : ℝ) 1)) {B : ℝ → ℝ → Form M}
  (hB : IsEndCurve e α β B) (hα : IsConnection α) (hβ : IsConnection β)

include hF ha hFe hη hη' hπ hπ' hG hηc hη'c hr hB hα hβ

/-- **Framings stay framings along curves.**  A border which frames a switch square frames
continuously those of the nearby parameters and centres, the late Hessian being injective. -/
theorem exists_isContinuousFraming_pathCurve
    (hinj : Function.Injective (hessianEnd P π hβ)) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (p : ℝ × ℝ) {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (switchOperator (fun t => pathOperatorAt e F (G (r σ)) t (B σ t)) p)
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ V ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (σ, p), IsContinuousFraming
      (fun z : ℝ × ℝ × ℝ => switchOperator
        (fun t => pathOperatorAt e F (G (r z.1)) t (B z.1 t)) z.2)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
  choose Bp C κ hκ hK hm hp _ _ using fun z : Icc (0 : ℝ) 1 => exists_movingPath_of_ends P P' F hF
    (η (r z)) (η' (r z)) ha hFe (hη _) (hη' _) (hπ _) (hπ' _) hα hβ (hB.1 z z.2).1
    (hB.1 z z.2).2.1 (hB.1 z z.2).2.2.1 (hB.1 z z.2).2.2.2
  have hl : ∀ t, t ≤ -a → F t = e := fun t ht => hFe t (by
    rw [abs_of_nonpos (ht.trans (neg_nonpos.2 ha))]; linarith)
  have hR : ∀ t, a ≤ t → F t = e := fun t ht => hFe t (ht.trans (le_abs_self t))
  obtain ⟨X, hX⟩ := exists_movedEnd_extension (e := e) P π hα 1
  obtain ⟨μ, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ hinj (endTerm_coe hβ)
  obtain ⟨g₁, hg₁, hgap⟩ := exists_movingGap_threshold (e := e) P π hα (σ := 1) (.inl rfl)
  have hop : ∀ z : Icc (0 : ℝ) 1, IsMovingOperator e F
      (fun t => movingPathTerm P P' F hF (η (r z)) (η' (r z)) t ((hB.1 z z.2).1 t))
      (pathOperator (fun t => pathOperatorAt e F (G (r z)) t (B z t)) fun _ => 0) := fun z => by
    rw [pathOperator_pathOperatorAt_zero]
    exact isMovingOperator_pathLinearization P P' F hF (η (r z)) (η' (r z)) (hG _) (hB.1 z z.2).1
  obtain ⟨-, -, h⟩ := exists_isFraming_movingSwitch (Z := Icc (0 : ℝ) 1) (B₀ := Bp)
    (L := fun z t => pathOperatorAt e F (G (r z)) t (B z t)) hF (a := a)
    (fun t ht => by rw [hl t ht, hl _ le_rfl]) (fun t ht => by rw [hR t ht, hR _ le_rfl]) hK
    (fun n hn => exists_pathCurveLifts P P' (F := fun _ => F) (contMDiff_transition_const hF)
      (fun _ => hFe) hη hη' hηc hη'c hr hB hα hβ hn)
    (fun z s => (hop z).deformed s) (movedTerm_endTerm_coe P π hα) (movedTerm_endTerm_coe P π hβ)
    (Xm := X) (fun u => by rw [hX, hl _ le_rfl])
    (fun z => ⟨κ z, hκ z, C z, by rw [movedTerm_self (endTerm_coe hα)]; exact hm z,
      by rw [movedTerm_self (endTerm_coe hβ)]; exact hp z⟩)
    (isEndGap_movingHessian e e isConnection_trivial (hR a le_rfl) hgp)
    (hgap g₁ ⟨hg₁, le_rfl⟩ F (-a) (hl _ le_rfl) X hX) ha (⟨σ, hσ⟩, p)
  obtain ⟨V, hV, hgV⟩ := h g hg
  let γ : ℝ × ℝ × ℝ → Icc (0 : ℝ) 1 × ℝ × ℝ := fun z => (projIcc 0 1 zero_le_one z.1, z.2)
  have hγ : Continuous γ :=
    ((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk continuous_snd
  have hγ₀ : γ (σ, p) = (⟨σ, hσ⟩, p) := Prod.ext (projIcc_of_mem zero_le_one hσ) rfl
  refine ⟨γ ⁻¹' V ∩ Icc (0 : ℝ) 1 ×ˢ univ, inter_mem (mem_nhdsWithin_of_mem_nhds
    (hγ.continuousAt.preimage_mem_nhds (hγ₀ ▸ hV))) self_mem_nhdsWithin, ?_⟩
  obtain ⟨h₁, h₂⟩ := hgV.comp (γ := γ) (R := γ ⁻¹' V ∩ Icc (0 : ℝ) 1 ×ˢ univ) hγ.continuousOn
    fun z hz => hz.1
  have heq : ∀ z ∈ γ ⁻¹' V ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      switchOperator (fun t => pathOperatorAt e F (G (r (γ z).1)) t (B (γ z).1 t)) (γ z).2 =
        switchOperator (fun t => pathOperatorAt e F (G (r z.1)) t (B z.1 t)) z.2 := fun z hz => by
    simp only [γ, projIcc_of_mem zero_le_one hz.2.1]
  exact ⟨fun z hz => (congrArg (fun D => g.IsFraming D _ _ _) (heq z hz)).mp (h₁ z hz),
    fun f hf y =>
    ⟨(h₂ f hf y).1.congr fun z hz => by simp only [heq z hz],
      fun q hq => ((h₂ f hf y).2 q hq).congr fun z hz => by simp only [heq z hz]⟩⟩

/-- **The models along a curve.**  For every small weight the switch squares along a curve of
parameters and paths have models with one path of frames and one pair of limits, whose terms are
continuous in the parameter, uniformly in time. -/
theorem exists_switchModels_pathCurve (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ (F' : ℝ → OrientedFrame o) (a' : ℝ)
      (B₀ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Bs : ℝ → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsSwitchModel e n d (fun t => pathOperatorAt e F (G (r σ)) t (B σ t)) (endOperator P π α)
        (endOperator P π β) F' a' B₀ Xm Xp ∧
      (∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ, IsSwitchModel e n d
        (fun t => pathOperatorAt e F (G (r τ)) t (B τ t)) (endOperator P π α) (endOperator P π β)
        F' a' (Bs τ) Xm Xp) ∧
      ∀ j, Tendsto (fun τ => Bs τ j) (𝓝[Icc (0 : ℝ) 1] σ) (𝓝 (B₀ j)) := by
  obtain ⟨Bn, hBn, hBl⟩ := exists_pathCurveLifts P P' (F := fun _ => F)
    (contMDiff_transition_const hF) (fun _ => hFe) hη hη' hηc hη'c hr hB hα hβ hn
  obtain ⟨C, hC, hlip⟩ := exists_norm_deformed_lift_sub_le (e := e) hn
  obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_of_rest P π hα hβ hinjα hinjβ
  have hop : ∀ z : Icc (0 : ℝ) 1, IsMovingOperator e F
      (fun t => movingPathTerm P P' F hF (η (r z)) (η' (r z)) t ((hB.1 z z.2).1 t))
      (pathOperator (fun t => pathOperatorAt e F (G (r z)) t (B z t)) fun _ => 0) := fun z => by
    rw [pathOperator_pathOperatorAt_zero]
    exact isMovingOperator_pathLinearization P P' F hF (η (r z)) (η' (r z)) (hG _) (hB.1 z z.2).1
  choose Bp _ _ _ hK _ _ _ _ using fun z : Icc (0 : ℝ) 1 => exists_movingPath_of_ends P P' F hF
    (η (r z)) (η' (r z)) ha hFe (hη _) (hη' _) (hπ _) (hπ' _) hα hβ (hB.1 z z.2).1
    (hB.1 z z.2).2.1 (hB.1 z z.2).2.2.1 (hB.1 z z.2).2.2.2
  filter_upwards [Ioc_mem_nhdsGT hg] with d hd
  choose Bm Xm Xp hm using fun z : Icc (0 : ℝ) 1 => hmod d hd n hn (B z) (hB.1 z z.2)
    (le_max_right a 1) hF (fun t ht => hFe t ((le_max_left a 1).trans ht))
    (fun t ht v hv => pathOperatorAt_eq_hessian_of_rest hFe (hπ (r z)) (hπ' (r z)) (hG (r z))
      ((le_max_left a 1).trans_lt ht) ((hB.1 z z.2).1 t) hv) (hop z) (hK z)
  have hXm : ∀ z w, Xm z = Xm w := fun z w => funext <| Fin.forall_fin_two.2
    (eq_of_switchTerm_const ((hm z).early.eq (hm w).early))
  have hXp : ∀ z w, Xp z = Xp w := fun z w => funext <| Fin.forall_fin_two.2
    (eq_of_switchTerm_const ((hm z).late.eq (hm w).late))
  refine ⟨F, max a 1, Bm ⟨σ, hσ⟩, fun τ => Bm (projIcc 0 1 zero_le_one τ), Xm ⟨σ, hσ⟩,
    Xp ⟨σ, hσ⟩, hm ⟨σ, hσ⟩, eventually_nhdsWithin_of_forall fun τ hτ => ?_, fun j => ?_⟩
  · simp only [projIcc_of_mem zero_le_one hτ, hXm ⟨σ, hσ⟩ ⟨τ, hτ⟩, hXp ⟨σ, hσ⟩ ⟨τ, hτ⟩]
    exact hm ⟨τ, hτ⟩
  · have hBt : ∀ z : Icc (0 : ℝ) 1, IsMovingDeformedTerm e n d F
        (fun t => movingPathTerm P P' F hF (η (r z)) (η' (r z)) t ((hB.1 z z.2).1 t))
        (fun _ => ((j : ℕ) : ℝ)) (Bm z j) := fun z t u => by
      have h₀ := Cylinder.IsReadOperator.apply_embed (hop z) (hm z).linearised t u
      have h₁ := Cylinder.IsReadOperator.apply_embed (hop z) (hm z).complexLinear t u
      fin_cases j
      · simpa using h₀
      · simpa using h₁
    have hj : ((j : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.1 j.2⟩
    refine (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
      (f := fun z => ‖Bm z j - Bm ⟨σ, hσ⟩ j‖) (fun z => norm_nonneg _) (fun z => ?_)
      (?_ : Tendsto (fun z => C * ‖Bn z - Bn ⟨σ, hσ⟩‖) (𝓝 ⟨σ, hσ⟩) (𝓝 0)))).comp
        (((continuous_projIcc (h := zero_le_one)).tendsto' σ ⟨σ, hσ⟩
          (projIcc_of_mem zero_le_one hσ)).mono_left nhdsWithin_le_nhds)
    · refine (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg _))).2 fun t => ?_
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
      refine (hlip (F t) hj (hBt z t) (hBt ⟨σ, hσ⟩ t) (hBl z t) (hBl ⟨σ, hσ⟩ t)).trans
        (mul_le_mul_of_nonneg_left ?_ hC)
      exact (Bn z - Bn ⟨σ, hσ⟩).norm_coe_le_norm t
    · simpa using ((hBn.tendsto ⟨σ, hσ⟩).sub_const (Bn ⟨σ, hσ⟩)).norm.const_mul C

omit hr hB hα hβ

/-- **The switch theory at one path of frames**, between non-degenerate irreducible critical
points of the data at rest. -/
theorem hasMovingSwitchTheory_fixedFrames
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) :
    HasMovingSwitchTheory P π P π fun r : ℝ => pathOperatorAt e F (G r) := by
  have hinj : ∀ {α fα}, ∀ h : IsEndFraming P π α fα,
      Function.Injective (hessianEnd P π h.1.1) := fun h =>
    injective_hessianEnd_of_isNondegenerate h.1.1 h.2.1 (hnd _ h.1 h.2.1)
  refine hasMovingSwitchTheory_path_of_models (F := fun _ => F) ha (fun _ => hF) (fun _ => hFe)
    hη hη' hπ hπ' hG hnd ?_ ?_
  · intro r α β B fα fβ hc hα hβ hB σ hσ p g hg
    exact exists_isContinuousFraming_pathCurve hF ha hFe hη hη' hπ hπ' hG hηc hη'c hc hB hα.1.1
      hβ.1.1 (hinj hβ) hσ p hg
  intro r α β B fα fβ hc hα hβ hB σ hσ b c hb hcf
  refine exists_uniform_of_models ?_ ?_ (fun n hn => exists_switchModels_pathCurve hF ha hFe hη
    hη' hπ hπ' hG hηc hη'c hc hB hα.1.1 hβ.1.1 (hinj hα) (hinj hβ) hσ hn) hα.2.2 hβ.2.2 hb hcf
  · exact eventually_nhdsWithin_of_forall fun τ hτ => isLocallyFramed_pathOperatorAt hF ha hFe
      (hη _) (hη' _) (hπ _) (hπ' _) (hG _) (hB.1 τ hτ) hα.1.1 hβ.1.1 (hinj hβ)
  · refine eventually_nhdsWithin_of_forall fun τ hτ n hn => ?_
    obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_pathOperatorAt hF ha hFe (hη (r τ)) (hη' (r τ))
      (hπ _) (hπ' _) (hG _) hα.1.1 hβ.1.1 (hinj hα) (hinj hβ)
    exact eventually_small_weight hg fun d hd => ⟨F, max a 1, hmod d hd n hn _ (hB.1 τ hτ)⟩

omit hF ha hFe hη hη' hπ hπ' hG hηc hη'c

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A continuous function of a parameter and the time with values fixed outside an interval of
times moves continuously with the parameter, uniformly in the time. -/
theorem eventually_norm_sub_le_of_rest {X : Type*} [SeminormedAddCommGroup X] {Φ : ℝ × ℝ → X}
    (hΦ : Continuous Φ) {c : X} {R : ℝ} (hout : ∀ s t, R < |t| → Φ (s, t) = c) (s₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ s in 𝓝 s₀, ∀ t, ‖Φ (s, t) - Φ (s₀, t)‖ ≤ ε := by
  have hnear : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Icc (-R) R, ‖Φ (s, t) - Φ (s₀, t)‖ ≤ ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun p : ℝ × ℝ => Φ p - Φ (s₀, p.2) :=
      hΦ.sub (hΦ.comp (continuous_const.prodMk continuous_snd))
    exact (hc.norm.tendsto' (s₀, t) 0 (by simp)).eventually (ge_mem_nhds hε)
  filter_upwards [hnear] with s hs t
  by_cases h : R < |t|
  · simpa [hout s t h, hout s₀ t h] using hε.le
  · exact hs t (abs_le.1 (le_of_not_gt h))

/-- **The switch theory of a contraction at one path of frames** with moving coefficients. -/
theorem hasMovingSwitchTheory_contraction {π' : P'.Element} (H : Homotopy P π P' π')
    (K : Homotopy P' π' P π) {T : ℝ} (hT : 1 ≤ T) {F : ℝ → OrientedFrame o}
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {σ : ℝ × ℝ → P.Element}
    (hσ : ContDiff ℝ ∞ σ) (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) :
    HasMovingSwitchTheory P π P π fun r t A =>
      pathOperatorAt e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) t A := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hout, -⟩ := exists_twoGradient_contraction (H := H) (K := K) hT hσ
    (c := fun r t => (σ (r, t)).1) (fun _ _ _ => rfl) hσout
  have hb : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ψ : ℝ × ℝ → Z} {c : Z},
      ContDiff ℝ ∞ Ψ → (∀ r t, T + 1 < |t| → Ψ (r, t) = c) →
        ∀ r j, IsBddSmooth j fun t => Ψ (r, t) := fun {Z} _ _ {Ψ c} hΨ hc r j => by
    have h := isBddSmooth_add_of_support c (ρ := fun t => Ψ (r, t) - c)
      ((hΨ.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const) (a := T + 2)
      (fun t ht => sub_eq_zero.2 (hc r t (by linarith))) j
    simpa using h
  exact hasMovingSwitchTheory_fixedFrames (η := fun r t => Φ (r, t)) (η' := fun r t => Φ' (r, t))
    (a := T + 1) hF.smooth (by linarith) hFe (hb hΦ fun r t ht => (hout r t ht).1)
    (hb hΦ' fun r t ht => (hout r t ht).2) (fun r t ht => (hout r t ht).1)
    (fun r t ht => (hout r t ht).2) hG
    (fun s₀ _ hε => eventually_norm_sub_le_of_rest hΦ.continuous
      (fun s t ht => (hout s t ht).1) s₀ hε)
    (fun s₀ _ hε => eventually_norm_sub_le_of_rest hΦ'.continuous
      (fun s t ht => (hout s t ht).2) s₀ hε) hnd

/-- **The switch theory of long composites.** -/
theorem eventually_hasMovingSwitchTheory_composite {π' : P'.Element} (H : Homotopy P π P' π')
    (K : Homotopy P' π' P π)
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) :
    ∀ᶠ T in atTop, HasMovingSwitchTheory P π P π fun _ : Unit =>
      pathOperatorAt e (compositeFrame H K T) (concatGradient H K T) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  obtain ⟨h₁, h₂, h₃, h₄⟩ := composite_coefficients H K hT
  exact (hasMovingSwitchTheory_fixedFrames (a := T + 1) (G := fun _ => concatGradient H K T)
    (isSmoothFamily_compositeFrame H K (fun _ hs => if_pos hs)
      (fun _ hs => compositeFrame_of_nonneg H K hT hs) hT) (by linarith)
    (fun t ht => compositeFrame_eq H K (fun _ hs => if_pos hs)
      (fun _ hs => compositeFrame_of_nonneg H K hT hs) ht)
    (fun _ => h₁) (fun _ => h₂) (fun _ => h₃) (fun _ => h₄)
    (fun _ t B hB => concatGradient_eq_twoGradient H K hT t hB)
    (fun _ ε hε => .of_forall fun _ _ => by simpa using hε.le)
    (fun _ ε hε => .of_forall fun _ _ => by simpa using hε.le) hnd).at 0

end FarTopology.InstantonClosed

end
