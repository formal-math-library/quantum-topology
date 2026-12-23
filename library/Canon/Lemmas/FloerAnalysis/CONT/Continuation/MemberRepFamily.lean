/-
Segments of decaying sections and the families of representatives along them.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberJoining

/-!
# Families of representatives along segments

Decaying sections form a convex set, and multiplying by a cut-off keeps them.  Along a segment of
them the representatives for a straight joining vary continuously, uniformly up to the ends: far
out the chart, the family and so the potential do not depend on the time, and the values and the
time derivatives of the sections are uniformly small.

## Main results

* `FloerAnalysis.Continuation.IsDecayingSection.segment`: the segments.
* `FloerAnalysis.Continuation.IsDecayingSection.smul`: cut-offs.
* `FloerAnalysis.Continuation.IsStraightJoining.isContinuousFamily_segment`: the families.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {d : ℕ} {ρ : ℝ} {f g : ℝ × ℝ → Fin d → ℂ}

namespace IsDecayingSection

/-- The combination with weights `a` and `b` of two decaying sections decays. -/
theorem segment (hf : IsDecayingSection ρ f) (hg : IsDecayingSection ρ g) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsDecayingSection ρ fun q => (1 - τ) • f q + τ • g q := by
  have h₁ : 0 ≤ 1 - τ := by linarith [hτ.2]
  have key : ∀ q, ∀ a b : ℝ, ‖f q‖ ≤ a → ‖g q‖ ≤ b →
      ‖(1 - τ) • f q + τ • g q‖ ≤ (1 - τ) * a + τ * b := fun q a b ha hb => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_smul, Real.norm_eq_abs]
    · rw [abs_of_nonneg h₁]
      exact mul_le_mul_of_nonneg_left ha h₁
    · rw [abs_of_nonneg hτ.1]
      exact mul_le_mul_of_nonneg_left hb hτ.1
  refine ⟨⟨fun _ => ((hf.bounds.1 ()).const_smul _).add ((hg.bounds.1 ()).const_smul _),
    fun k hk => ?_⟩, ?_, fun q hq he k => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hf.bounds.2 k hk
    obtain ⟨C', hC'⟩ := hg.bounds.2 k hk
    refine ⟨|C| + |C'|, fun i q hq => ?_⟩
    have hu := TR.uniqueDiffOn_strip
    have hk' : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have hF := (((hf.bounds.1 ()) q hq).of_le hk')
    have hG := (((hg.bounds.1 ()) q hq).of_le hk')
    show ‖iteratedFDerivWithin ℝ k ((fun y => (1 - τ) • f y) + fun y => τ • g y)
      HeegaardFloer.strip q‖ ≤ _
    rw [iteratedFDerivWithin_add_apply (hF.const_smul _) (hG.const_smul _) hu hq,
      show (fun y => (1 - τ) • f y) = (1 - τ) • f from rfl,
      show (fun y => τ • g y) = τ • g from rfl,
      iteratedFDerivWithin_const_smul_apply hF hu hq,
      iteratedFDerivWithin_const_smul_apply hG hu hq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · rw [abs_of_nonneg h₁]
      exact (mul_le_mul (by linarith [hτ.1]) ((hC i q hq).trans (le_abs_self C))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [abs_of_nonneg hτ.1]
      exact (mul_le_mul hτ.2 ((hC' i q hq).trans (le_abs_self C'))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · obtain ⟨r, hr, hr'⟩ := hf.small
    obtain ⟨s, hs, hs'⟩ := hg.small
    refine ⟨max r s, max_lt hr hs, fun q hq => (key q _ _ (hr' q hq) (hs' q hq)).trans ?_⟩
    nlinarith [le_max_left r s, le_max_right r s, hτ.1]
  · have e₁ := hf.edge q hq he k
    have e₂ := hg.edge q hq he k
    simp [Complex.add_im, e₁, e₂]
  · obtain ⟨δ, hδ, C, hC⟩ := hf.decay
    obtain ⟨δ', hδ', C', hC'⟩ := hg.decay
    refine ⟨min δ δ', lt_min hδ hδ', |C| + |C'|, fun q hq => ?_⟩
    have hle : ∀ e c : ℝ, min δ δ' ≤ e →
        c * Real.exp (-e * |q.2|) ≤ |c| * Real.exp (-min δ δ' * |q.2|) := fun e c he =>
      mul_le_mul (le_abs_self c)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg he) (abs_nonneg _)))
        (Real.exp_pos _).le (abs_nonneg c)
    refine (key q _ _ ((hC q hq).trans (hle δ C (min_le_left _ _)))
      ((hC' q hq).trans (hle δ' C' (min_le_right _ _)))).trans ?_
    have := Real.exp_pos (-min δ δ' * |q.2|)
    nlinarith [hτ.1, hτ.2, mul_nonneg (abs_nonneg C) this.le, mul_nonneg (abs_nonneg C') this.le]

/-- A smooth weight between `-1` and `1` with bounded derivatives keeps decaying sections. -/
theorem smul (hf : IsDecayingSection ρ f) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ t, |χ t| ≤ 1) (hb : ∀ k : ℕ, ∃ C, ∀ t, ‖iteratedFDeriv ℝ k χ t‖ ≤ C) :
    IsDecayingSection ρ fun q => χ q.2 • f q := by
  have hle : ∀ q, ‖χ q.2 • f q‖ ≤ ‖f q‖ := fun q => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 _)
  have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ => χ q.2 := hχ.comp contDiff_snd
  refine ⟨⟨fun _ => hsm.contDiffOn.smul (hf.bounds.1 ()), fun k hk => ?_⟩, ?_,
    fun q hq he j => ?_, ?_⟩
  · choose C hC using hb
    choose D hD using fun j => hf.bounds.2 j le_top
    refine ⟨∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * |C i| * |D (k - i)|, fun u q hq => ?_⟩
    have hu := TR.uniqueDiffOn_strip
    refine (norm_iteratedFDerivWithin_smul_le (N := ∞) hsm.contDiffOn (hf.bounds.1 ()) hu hq
      (WithTop.coe_le_coe.2 le_top)).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      ((hD _ () q hq).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu
      (hsm.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hq,
      show (fun q : ℝ × ℝ => χ q.2) = χ ∘ ContinuousLinearMap.snd ℝ ℝ ℝ from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_right _ hχ q (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans ((hC i _).trans (le_abs_self _))
  · obtain ⟨r, hr, hr'⟩ := hf.small
    exact ⟨r, hr, fun q hq => (hle q).trans (hr' q hq)⟩
  · simp [hf.edge q hq he j]
  · obtain ⟨δ, hδ, C, hC⟩ := hf.decay
    exact ⟨δ, hδ, C, fun q hq => (hle q).trans (hC q hq)⟩

end IsDecayingSection

/-- A function continuous at the origin uniformly over a compact interval. -/
theorem exists_norm_sub_le_near {E Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Z]
    {F : ℝ → E → Z} {O : Set E} (hO : O ∈ 𝓝 (0 : E))
    (hF : ContinuousOn (fun a : ℝ × E => F a.1 a.2) (Icc (0 : ℝ) 1 ×ˢ O)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ η → ‖F s v - F s 0‖ ≤ ε := by
  have key : ∀ᶠ v in 𝓝 (0 : E), ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 → ‖F s v - F s 0‖ ≤ ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h0 : (0 : E) ∈ O := mem_of_mem_nhds hO
    obtain ⟨U, hU, hUε⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      ((hF (s, 0) ⟨hs, h0⟩) (Metric.ball_mem_nhds (F s 0) (half_pos hε)))
    have h₂ : ∀ᶠ z : E × ℝ in 𝓝 (0, s), (z.2, z.1) ∈ U ∧ z.1 ∈ O ∧ (z.2, (0 : E)) ∈ U := by
      have c₁ : Continuous fun z : E × ℝ => (z.2, z.1) := continuous_snd.prodMk continuous_fst
      have c₂ : Continuous fun z : E × ℝ => (z.2, (0 : E)) :=
        continuous_snd.prodMk continuous_const
      have e₁ : ∀ᶠ z : E × ℝ in 𝓝 (0, s), (z.2, z.1) ∈ U := c₁.tendsto' (0, s) (s, 0) rfl hU
      have e₂ : ∀ᶠ z : E × ℝ in 𝓝 (0, s), z.1 ∈ O :=
        (continuous_fst (X := E) (Y := ℝ)).tendsto (0, s) hO
      have e₃ : ∀ᶠ z : E × ℝ in 𝓝 (0, s), (z.2, (0 : E)) ∈ U :=
        c₂.tendsto' (0, s) (s, 0) rfl hU
      exact e₁.and (e₂.and e₃)
    filter_upwards [h₂] with z ⟨hz, hzO, hz0⟩ hzs
    have e₁ := mem_ball_iff_norm.1 (hUε ⟨hz, hzs, hzO⟩)
    have e₂ := mem_ball_iff_norm.1 (hUε ⟨hz0, hzs, h0⟩)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F s 0) _).trans
      (by rw [norm_sub_rev (F s 0)]; linarith)
  obtain ⟨η, hη, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 key
  exact ⟨η, hη, fun s hs v hv => h (mem_closedBall_zero_iff.2 hv) s hs hs⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {R : ℝ}

/-- The map and the frame of the representatives are continuous in the point, the value and the
vector. -/
theorem continuousOn_frame_chart (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) :
    ContinuousOn (fun a : ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) =>
      (⟨Φ a.1, GLUB.fibreDeriv Φ a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      ((HeegaardFloer.strip ×ˢ ball 0 ρ) ×ˢ univ) := by
  have hT := hc.contMDiffOn.continuousOn_tangentMapWithin (by simp) hc.isOpen_source.uniqueMDiffOn
  have hin : Continuous fun a : ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))).symm
        (a.1, ((0 : ℝ × ℝ), a.2)) :=
    (Homeomorph.continuous _).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  refine (hT.comp hin.continuousOn fun a ha => hc.subset_source ha.1).congr fun a ha => ?_
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show GLUB.fibreDeriv Φ a.1 a.2 = mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ)
    Φ V a.1 ((0 : ℝ × ℝ), a.2)
  rw [mfderivWithin_of_isOpen hc.isOpen_source (hc.subset_source ha.1)]
  rfl

namespace IsStraightJoining

variable {f₀ f₁ : ℝ × ℝ → Fin d → ℂ}

/-- Where the chart is static the representatives along a segment settle uniformly. -/
theorem hasUniformEnd_segment (hK : IsStraightJoining Tα Tβ K T)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hf₀ : IsDecayingSection ρ f₀)
    (hf₁ : IsDecayingSection ρ f₁) (σ : ℤˣ)
    (hzero : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → R < ((σ : ℤ) : ℝ) * p.2 → Φ (p, 0) = z)
    (hstat : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → R < ((σ : ℤ) : ℝ) * q.1.2 →
      R < ((σ : ℤ) : ℝ) * t → ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)) :
    StripRep.HasUniformEnd (fun τ => memberRep Φ K fun q => (1 - τ) • f₀ q + τ • f₁ q) z σ := by
  set c : ℝ := ((σ : ℤ) : ℝ) with hcdef
  have hcc : c * c = 1 := by
    rcases Int.units_eq_one_or σ with h | h <;> simp [hcdef, h]
  set R' := max (R + 1) T
  set t₀ := c * R' with ht₀
  have ht₀R : R < c * t₀ := by
    rw [ht₀, ← mul_assoc, hcc, one_mul]
    exact lt_of_lt_of_le (lt_add_one R) (le_max_left _ _)
  have hab := hK.isStripCoeff hc
  obtain ⟨hU, hg⟩ := Transverse.contDiffOn_chart_comp hc z
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ with hgdef
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source
  -- a tube about the zero section at one late time
  have h0U : ∀ s ∈ Icc (0 : ℝ) 1, ((s, t₀), (0 : Fin d → ℂ)) ∈ U := fun s hs => by
    have hV : ((s, t₀), (0 : Fin d → ℂ)) ∈ V :=
      hc.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self hc.radius_pos⟩
    refine ⟨hV, ?_⟩
    show Φ ((s, t₀), 0) ∈ (chartAt (Fin d → ℂ) z).source
    rw [hzero (s, t₀) hV ht₀R]
    exact mem_chart_source _ z
  have hUpre : IsOpen ((fun a : ℝ × (Fin d → ℂ) => ((a.1, t₀), a.2)) ⁻¹' U) :=
    hU.preimage (by fun_prop)
  obtain ⟨A, B, -, hBo, hA, hB, hAB⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton (x := (0 : Fin d → ℂ))) hUpre (by
      rintro ⟨s, v⟩ ⟨hs, rfl⟩
      exact h0U s hs)
  set O := B ∩ ball (0 : Fin d → ℂ) ρ
  have hO : O ∈ 𝓝 (0 : Fin d → ℂ) :=
    inter_mem (hBo.mem_nhds (hB rfl)) (ball_mem_nhds 0 hc.radius_pos)
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ O, ((s, t₀), v) ∈ U := fun s hs v hv =>
    hAB (show (s, v) ∈ A ×ˢ B from ⟨hA hs, hv.1⟩)
  -- the three late readings
  let Fm : ℝ → (Fin d → ℂ) → (Fin d → ℂ) := fun s v => g ((s, t₀), v)
  let Ff : ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s v =>
    (fderiv ℝ g ((s, t₀), v)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  let Fp : ℝ → (Fin d → ℂ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s a =>
    potentialField Φ K (((s, t₀), a.1), a.2)
  have hemb : Continuous fun a : ℝ × (Fin d → ℂ) => ((a.1, t₀), a.2) := by fun_prop
  have hmem : MapsTo (fun a : ℝ × (Fin d → ℂ) => ((a.1, t₀), a.2)) (Icc (0 : ℝ) 1 ×ˢ O) U :=
    fun a ha => hin a.1 ha.1 a.2 ha.2
  have hFm : ContinuousOn (fun a : ℝ × (Fin d → ℂ) => Fm a.1 a.2) (Icc (0 : ℝ) 1 ×ˢ O) :=
    hg.continuousOn.comp hemb.continuousOn hmem
  have hFf : ContinuousOn (fun a : ℝ × (Fin d → ℂ) => Ff a.1 a.2) (Icc (0 : ℝ) 1 ×ˢ O) :=
    ((hg.fderiv_of_isOpen (m := ∞) hU le_rfl).continuousOn.comp hemb.continuousOn hmem).clm_comp
      continuousOn_const
  have hFp : ContinuousOn (fun a : ℝ × ((Fin d → ℂ) × (Fin d → ℂ)) => Fp a.1 a.2)
      (Icc (0 : ℝ) 1 ×ˢ (O ×ˢ univ)) :=
    (contDiffOn_potentialField hab).continuousOn.comp
      (f := fun a : ℝ × ((Fin d → ℂ) × (Fin d → ℂ)) => (((a.1, t₀), a.2.1), a.2.2))
      (by fun_prop) fun a ha => ⟨⟨⟨ha.1, mem_univ _⟩, ha.2.1.2⟩, mem_univ _⟩
  refine Orientation.hasUniformEnd_of_near (a := extChartAt 𝓘(ℝ, Fin d → ℂ) z z)
    (l := fun s => Ff s 0) (m := fun s => Fp s 0) fun ε hε => ?_
  obtain ⟨η₁, hη₁, hm⟩ := exists_norm_sub_le_near hO hFm hε
  obtain ⟨η₂, hη₂, hf⟩ := exists_norm_sub_le_near hO hFf hε
  obtain ⟨η₃, hη₃, hp⟩ :=
    exists_norm_sub_le_near (prod_mem_nhds hO (Filter.univ_mem)) hFp hε
  obtain ⟨η₀, hη₀, hη₀O⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hO
  set η := min (min η₀ η₁) (min η₂ η₃)
  have hη : 0 < η := lt_min (lt_min hη₀ hη₁) (lt_min hη₂ hη₃)
  obtain ⟨T₀, hT₀⟩ := hf₀.exists_norm_le hη
  obtain ⟨T₁, hT₁⟩ := hf₁.exists_norm_le hη
  refine ⟨max (max T₀ T₁) R', fun τ hτ q hq hqR => ?_⟩
  simp only [max_le_iff] at hqR
  have hσq : c * q.2 ≤ |q.2| := by
    rcases Int.units_eq_one_or σ with h | h <;> simp [hcdef, h, le_abs_self, neg_le_abs]
  obtain ⟨a₀, b₀⟩ := hT₀ q hq (hqR.1.1.trans hσq)
  obtain ⟨a₁, b₁⟩ := hT₁ q hq (hqR.1.2.trans hσq)
  set v := (1 - τ) • f₀ q + τ • f₁ q with hv
  have hu := TR.uniqueDiffOn_strip q hq
  have hd₀ := (hf₀.contDiffOn.differentiableOn (by simp) q hq)
  have hd₁ := (hf₁.contDiffOn.differentiableOn (by simp) q hq)
  set w := fderivWithin ℝ (fun q => (1 - τ) • f₀ q + τ • f₁ q) HeegaardFloer.strip q (0, 1)
    with hw
  have hwe : w = (1 - τ) • fderivWithin ℝ f₀ HeegaardFloer.strip q (0, 1) +
      τ • fderivWithin ℝ f₁ HeegaardFloer.strip q (0, 1) := by
    have hd₀' : DifferentiableWithinAt ℝ (fun q => (1 - τ) • f₀ q) HeegaardFloer.strip q :=
      hd₀.fun_const_smul (1 - τ)
    have hd₁' : DifferentiableWithinAt ℝ (fun q => τ • f₁ q) HeegaardFloer.strip q :=
      hd₁.fun_const_smul τ
    rw [hw, fderivWithin_fun_add hu hd₀' hd₁',
      fderivWithin_fun_const_smul hu hd₀, fderivWithin_fun_const_smul hu hd₁]
    rfl
  have hcomb : ∀ a b : Fin d → ℂ, ‖a‖ ≤ η → ‖b‖ ≤ η → ‖(1 - τ) • a + τ • b‖ ≤ η :=
    fun a b ha hb => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_nonneg hτ.1]
      nlinarith [hτ.1, hτ.2]
  have hvη : ‖v‖ ≤ η := hcomb _ _ a₀ a₁
  have hwη : ‖w‖ ≤ η := hwe ▸ hcomb _ _ b₀ b₁
  have hvO : v ∈ O := hη₀O (mem_closedBall_zero_iff.2
    (hvη.trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hqV : (q, v) ∈ V := hc.subset_source ⟨hq, hvO.2⟩
  have hqc : R < c * q.2 := lt_of_lt_of_le (lt_add_one R) ((le_max_left _ _).trans hqR.2)
  have hΦ : Φ (q, v) = Φ ((q.1, t₀), v) := (hstat (q, v) t₀ hqV hqc ht₀R).2
  have hsrc : Φ (q, v) ∈ (chartAt (Fin d → ℂ) z).source := hΦ ▸ (hin q.1 hq.1 v hvO).2
  refine ⟨by rw [extChartAt_source]; exact hsrc, ?_, ?_, ?_⟩
  · show ‖g (q, v) - _‖ ≤ ε
    rw [show g (q, v) = Fm q.1 v from congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) hΦ,
      show extChartAt 𝓘(ℝ, Fin d → ℂ) z z = Fm q.1 0 from
        (congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (hzero _ (h0U q.1 hq.1).1 ht₀R)).symm]
    exact hm q.1 hq.1 v (hvη.trans ((min_le_left _ _).trans (min_le_right _ _)))
  · have e : (memberRep Φ K fun q => (1 - τ) • f₀ q + τ • f₁ q).frameInChart z q = Ff q.1 v := by
      rw [Orientation.frameInChart_eq, map_memberRep, frame_memberRep, ← hv,
        show GLUB.fibreDeriv Φ (q, v) = (Transverse.chartRep Φ (K 0) fun _ => v).frame q from
          (Transverse.frame_chartRep Φ (K 0) (fun _ => v) q).symm,
        ← Transverse.map_chartRep Φ (K 0) (fun _ => v) q, ← Orientation.frameInChart_eq,
        Transverse.frameInChart_chartRep hc hqV hsrc]
      have hfib : ∀ a : ℝ × ℝ, (a, v) ∈ U →
          HasFDerivAt (fun u => g (a, u))
            ((fderiv ℝ g (a, v)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) v :=
        fun a ha => (((hg.contDiffAt (hU.mem_nhds ha)).differentiableAt
          (by simp)).hasFDerivAt).comp v (hasFDerivAt_prodMk_right a v)
      refine (hfib q ⟨hqV, hsrc⟩).unique
        ((hfib (q.1, t₀) (hin q.1 hq.1 v hvO)).congr_of_eventuallyEq ?_)
      filter_upwards [(Continuous.prodMk_right q).continuousAt.preimage_mem_nhds
        (hc.isOpen_source.mem_nhds hqV)] with u hu
      exact congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (hstat (q, u) t₀ hu hqc ht₀R).2
    rw [e]
    exact hf q.1 hq.1 v (hvη.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · rw [potential_memberRep]
    have hst : ∀ u ∈ ball (0 : Fin d → ℂ) ρ,
        GLUB.chartA Φ (K q.2) (q, u) = GLUB.chartA Φ (K t₀) ((q.1, t₀), u) ∧
        GLUB.chartB Φ (K q.2) (q, u) = GLUB.chartB Φ (K t₀) ((q.1, t₀), u) := by
      intro u hu
      have hz : ((0 : EuclideanSpace ℝ (Fin 0)), u) ∈
          (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ ball (0 : Fin d → ℂ) ρ := ⟨mem_univ _, hu⟩
      rcases Int.units_eq_one_or σ with h | h
      · have h' : c = 1 := by simp [hcdef, h]
        have hs := hab.static_pos q.1 hq.1 q.2 (by
          have : R' ≤ c * q.2 := hqR.2
          rw [h', one_mul] at this
          exact this) _ hz
        rw [show t₀ = R' by rw [ht₀, h', one_mul]]
        exact hs
      · have h' : c = -1 := by simp [hcdef, h]
        have hs := hab.static_neg q.1 hq.1 q.2 (by
          have : R' ≤ c * q.2 := hqR.2
          rw [h'] at this
          show q.2 ≤ -R'
          linarith) _ hz
        rw [show t₀ = -R' by rw [ht₀, h', neg_one_mul]]
        exact hs
    have e : potentialField Φ K ((q, v), w) = Fp q.1 (v, w) := by
      have hev : ∀ᶠ u in 𝓝 v, u ∈ ball (0 : Fin d → ℂ) ρ := isOpen_ball.mem_nhds hvO.2
      simp only [Fp, potentialField]
      rw [Filter.EventuallyEq.fderiv_eq (hev.mono fun u hu => (hst u hu).1),
        Filter.EventuallyEq.fderiv_eq (hev.mono fun u hu => (hst u hu).2)]
    show ‖potentialField Φ K ((q, v), w) - _‖ ≤ ε
    rw [e]
    have h₃ : η ≤ η₃ := (min_le_right _ _).trans (min_le_right _ _)
    exact hp q.1 hq.1 (v, w) (max_le (hvη.trans h₃) (hwη.trans h₃))

/-- **The representatives along a segment form a continuous family.** -/
theorem isContinuousFamily_segment (hK : IsStraightJoining Tα Tβ K T)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hf₀ : IsDecayingSection ρ f₀)
    (hf₁ : IsDecayingSection ρ f₁) :
    StripRep.IsContinuousFamily (fun τ => memberRep Φ K fun q => (1 - τ) • f₀ q + τ • f₁ q)
      x y := by
  have h₀ := hf₀.contDiffOn
  have h₁ := hf₁.contDiffOn
  have hfst : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => f₀ a.2) (Icc 0 1 ×ˢ HeegaardFloer.strip) :=
    h₀.continuousOn.comp continuousOn_snd fun a ha => ha.2
  have hsnd : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => f₁ a.2) (Icc 0 1 ×ˢ HeegaardFloer.strip) :=
    h₁.continuousOn.comp continuousOn_snd fun a ha => ha.2
  have hv : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (1 - a.1) • f₀ a.2 + a.1 • f₁ a.2)
      (Icc 0 1 ×ˢ HeegaardFloer.strip) :=
    ((continuousOn_const.sub continuousOn_fst).smul hfst).add (continuousOn_fst.smul hsnd)
  have hball : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip,
      (1 - a.1) • f₀ a.2 + a.1 • f₁ a.2 ∈ ball (0 : Fin d → ℂ) ρ := fun a ha =>
    mem_ball_zero_iff.2 ((hf₀.segment hf₁ ha.1).norm_lt ha.2)
  refine ⟨?_, ?_, hK.hasUniformEnd_segment hc hf₀ hf₁ (-1)
      (fun q hq hqR => hc.zero_neg q hq (by simp at hqR; linarith))
      (fun q t hq hqR ht => hc.static_neg q t hq (by simp at hqR; linarith)
        (by simp at ht; linarith)),
    hK.hasUniformEnd_segment hc hf₀ hf₁ 1
      (fun q hq hqR => hc.zero_pos q hq (by simpa using hqR))
      fun q t hq hqR ht => hc.static_pos q t hq (by simpa using hqR) (by simpa using ht)⟩
  · exact (continuousOn_frame_chart hc).comp
      (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) =>
        ((a.2.1, (1 - a.1) • f₀ a.2.1 + a.1 • f₁ a.2.1), a.2.2))
      (((continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _)).prodMk
        (hv.comp
          (continuousOn_fst.prodMk (continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _)))
          fun a ha => ⟨ha.1, ha.2.1⟩)).prodMk
        (continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _)))
      fun a ha => ⟨⟨ha.2.1, hball (a.1, a.2.1) ⟨ha.1, ha.2.1⟩⟩, mem_univ _⟩
  · have hd : ∀ {f : ℝ × ℝ → Fin d → ℂ}, ContDiffOn ℝ ∞ f HeegaardFloer.strip →
        ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderivWithin ℝ f HeegaardFloer.strip a.2 (0, 1))
          (Icc 0 1 ×ˢ HeegaardFloer.strip) := fun hf =>
      ((hf.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)).clm_apply
        continuousOn_const).comp continuousOn_snd fun a ha => ha.2
    refine (((contDiffOn_potentialField (hK.isStripCoeff hc)).continuousOn.comp
      (f := fun a : ℝ × (ℝ × ℝ) => ((a.2, (1 - a.1) • f₀ a.2 + a.1 • f₁ a.2),
        (1 - a.1) • fderivWithin ℝ f₀ HeegaardFloer.strip a.2 (0, 1) +
          a.1 • fderivWithin ℝ f₁ HeegaardFloer.strip a.2 (0, 1)))
      ((continuousOn_snd.prodMk hv).prodMk
        (((continuousOn_const.sub continuousOn_fst).smul (hd h₀)).add
          (continuousOn_fst.smul (hd h₁))))
      fun a ha => ⟨⟨ha.2, hball a ha⟩, mem_univ _⟩)).congr fun a ha => ?_
    have hu := TR.uniqueDiffOn_strip a.2 ha.2
    have e₀ := h₀.differentiableOn (by simp) a.2 ha.2
    have e₁ := h₁.differentiableOn (by simp) a.2 ha.2
    have e₀' : DifferentiableWithinAt ℝ (fun q => (1 - a.1) • f₀ q) HeegaardFloer.strip a.2 :=
      e₀.fun_const_smul (1 - a.1)
    have e₁' : DifferentiableWithinAt ℝ (fun q => a.1 • f₁ q) HeegaardFloer.strip a.2 :=
      e₁.fun_const_smul a.1
    rw [Function.comp_apply, potential_memberRep, fderivWithin_fun_add hu e₀' e₁',
      fderivWithin_fun_const_smul hu e₀, fderivWithin_fun_const_smul hu e₁]
    rfl

end IsStraightJoining

end FloerAnalysis.Continuation
