/-
Facts about maps to the torus, bounded lifts and the strips of discs used by the bounds on long
necks.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.DiagramBounded
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PinchDeriv
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric.Basic

/-!
# Strips of discs and lifts to the plane

The derivative of a smooth map of a compact surface to the torus is bounded for every metric.  A
lift of an angle whose circle value tends to one at both ends of the strip is bounded.  A function
that is imaginary on the edge `s = 0` and real on the edge `s = 1` has Dirichlet integral the
square integral of `∂F/∂s + i ∂F/∂t`, as `i F` has.  The strip of a disc of a path of structures
is smooth up to the edges, has distinct points off finitely many inner times and carries every
lift of `∂/∂s` to one of `∂/∂t` by the structure.

## Main results

* `FloerAnalysis.Stab.exists_norm_sq_torusDeriv_le`: the bound on the derivative.
* `FloerAnalysis.Stab.exists_abs_angle_le`: bounded angles.
* `FloerAnalysis.Stab.dirichlet_eq_of_imag_real`: the Dirichlet integral.
* `FloerAnalysis.Stab.exists_strip_facts`: the strip of a disc.
-/

open MeasureTheory Set Metric Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.Stab

section Torus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

omit [Nonempty S] in
/-- The derivative of a smooth map of a compact surface to the torus is bounded. -/
theorem exists_norm_sq_torusDeriv_le [CompactSpace S]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    {π : S → AngleTorus} (hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : S) (ξ : ℂ), ‖torusDeriv π p ξ‖ ^ 2 ≤ C * g.inner p ξ ξ := by
  have hnorm : ∀ (q : AngleTorus) (η : ℂ), AngleTorus.flatMetric.inner q η η = ‖η‖ ^ 2 :=
    fun q η => by
      change AngleTorus.flatForm η η = _
      rw [AngleTorus.flatForm_apply, Complex.sq_norm, Complex.normSq_apply]
  have hloc : ∀ p₀ : Fin 1 → S, ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ v : Fin 1 → ℂ,
      ‖torusDeriv π (p 0) (v 0)‖ ^ 2 ≤ C * g.inner (p 0) (v 0) (v 0) := by
    intro p₀
    set e := trivializationAt (Fin 1 → ℂ) (TangentSpace (tupleModel 1)) p₀ with he
    have hbase : e.baseSet ∈ 𝓝 p₀ :=
      e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p₀)
    obtain ⟨C, -, hC⟩ := exists_eventually_forall_le_mul (x₀ := p₀) hbase
      (f := fun b => AngleTorus.flatMetric.inner (π (b.1 0))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π (b.1 0) (tupleVector p₀ b.1 b.2 0))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π (b.1 0) (tupleVector p₀ b.1 b.2 0)))
      (h := fun b => g.inner (b.1 0) (tupleVector p₀ b.1 b.2 0) (tupleVector p₀ b.1 b.2 0))
      (R := univ)
      (fun a => continuousAt_inner_surface AngleTorus.flatMetric
        ((hπ.continuous_tangentMap (by simp)).continuousAt.comp
          (continuousAt_tupleVector_apply p₀ a 0))
        ((hπ.continuous_tangentMap (by simp)).continuousAt.comp
          (continuousAt_tupleVector_apply p₀ a 0)))
      (fun a => continuousAt_inner_surface g (continuousAt_tupleVector_apply p₀ a 0)
        (continuousAt_tupleVector_apply p₀ a 0))
      (fun a ha => absurd (mem_univ _) ha) (fun p _ v c h => h)
      (fun p _ v c => by
        dsimp only
        rw [map_smul (tupleVector p₀ p)]
        erw [map_smul (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π (p 0))]
        exact inner_smul_smul AngleTorus.flatMetric _ c _ _)
      (fun p _ v c => by
        dsimp only
        rw [map_smul (tupleVector p₀ p)]
        exact inner_smul_smul g _ c _ _)
      (fun v hv _ => g.pos _ _ fun h0 => hv (by
        have h0' : tupleVector p₀ p₀ v = 0 := funext fun k => by
          obtain rfl := Subsingleton.elim k 0
          exact h0
        have := e.continuousLinearMapAt_symmL (R := ℝ)
          (FiberBundle.mem_baseSet_trivializationAt' p₀) v
        rw [← this]
        exact (congrArg _ h0').trans (map_zero _)))
    refine ⟨C, ?_⟩
    filter_upwards [hC, hbase] with p hp hpe v
    obtain ⟨a, rfl⟩ := exists_tupleVector_eq hpe v
    exact (hnorm _ _).symm.le.trans (hp a (mem_univ _))
  choose C hC using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun p _ => hC p
  refine ⟨∑ p ∈ t, |C p|, Finset.sum_nonneg fun p _ => abs_nonneg _, fun p ξ => ?_⟩
  obtain ⟨p₀, hp₀, hp⟩ := mem_iUnion₂.1 (ht (mem_univ (fun _ : Fin 1 => p)))
  exact (hp fun _ => ξ).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) hp₀))
    (inner_surface_self_nonneg g p ξ))

end Torus

/-- An angle on the strip whose circle value is not `-1` for large times in either direction is
bounded. -/
theorem exists_abs_angle_le {θ : ℝ × ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc (0 : ℝ) 1 ×ˢ univ)) {R : ℝ}
    (hends : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |z.2| →
      Circle.exp (θ z) ≠ Circle.exp Real.pi) :
    ∃ b : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), |θ z| ≤ b := by
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  set R₀ := max R 0 with hR₀
  obtain ⟨b₀, hb₀⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R₀) R₀)).exists_bound_of_continuousOn
    (hθ.mono (prod_mono subset_rfl (subset_univ _)))
  have key : ∀ H : Set (ℝ × ℝ), IsPreconnected H → H ⊆ T → (∀ z ∈ H, R ≤ |z.2|) →
      ∀ z ∈ H, ∀ w ∈ H, θ z ≤ θ w + 2 * Real.pi := by
    intro H hH hHT hHR z hz w hw
    by_contra! hlt
    set n : ℤ := ⌈(θ w - Real.pi) / (2 * Real.pi)⌉
    have h1 : θ w ≤ Real.pi + n * (2 * Real.pi) := by
      have := Int.le_ceil ((θ w - Real.pi) / (2 * Real.pi))
      rw [div_le_iff₀ Real.two_pi_pos] at this
      linarith
    have h2 : Real.pi + n * (2 * Real.pi) ≤ θ z := by
      have := Int.ceil_lt_add_one ((θ w - Real.pi) / (2 * Real.pi))
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ Real.two_pi_pos] at this
      linarith
    obtain ⟨y, hy, hyv⟩ := hH.intermediate_value hw hz (hθ.mono hHT) ⟨h1, h2⟩
    refine hends y (hHT hy) (hHR y hy) ?_
    rw [hyv]
    exact Circle.exp_eq_exp.2 ⟨n, rfl⟩
  have hR0 : 0 ≤ R₀ := le_max_right _ _
  have hup : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ Ici R₀) :=
    isPreconnected_Icc.prod isPreconnected_Ici
  have hdown : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ Iic (-R₀)) :=
    isPreconnected_Icc.prod isPreconnected_Iic
  have hRup : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R₀, R ≤ |z.2| := fun z hz =>
    (le_max_left _ _).trans (hz.2.trans (le_abs_self _))
  have hRdown : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R₀), R ≤ |z.2| := fun z hz =>
    (le_max_left _ _).trans ((le_neg.1 hz.2).trans (neg_le_abs _))
  refine ⟨b₀ + 2 * Real.pi, fun z hz => ?_⟩
  rcases le_or_gt |z.2| R₀ with h | h
  · exact (hb₀ z ⟨hz.1, abs_le.1 h⟩).trans (by linarith [Real.pi_pos])
  rcases lt_abs.1 h with h | h
  · have hm : ((0 : ℝ), R₀) ∈ Icc (0 : ℝ) 1 ×ˢ Ici R₀ := ⟨by simp, mem_Ici.2 le_rfl⟩
    have hzm : z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R₀ := ⟨hz.1, h.le⟩
    have h0 := abs_le.1 (hb₀ ((0 : ℝ), R₀) ⟨by simp, by constructor <;> linarith⟩)
    rw [abs_le]
    constructor <;>
      linarith [key _ hup (prod_mono subset_rfl (subset_univ _)) hRup z hzm _ hm,
        key _ hup (prod_mono subset_rfl (subset_univ _)) hRup _ hm z hzm, h0.1, h0.2]
  · have hm : ((0 : ℝ), -R₀) ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R₀) := ⟨by simp, mem_Iic.2 le_rfl⟩
    have hzm : z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R₀) := ⟨hz.1, mem_Iic.2 (by linarith)⟩
    have h0 := abs_le.1 (hb₀ ((0 : ℝ), -R₀) ⟨by simp, by constructor <;> linarith⟩)
    rw [abs_le]
    constructor <;>
      linarith [key _ hdown (prod_mono subset_rfl (subset_univ _)) hRdown z hzm _ hm,
        key _ hdown (prod_mono subset_rfl (subset_univ _)) hRdown _ hm z hzm, h0.1, h0.2]

/-- Multiplication by `i` keeps the two squares of a function where it is differentiable. -/
theorem sqLength_I_mul {F : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (h : DifferentiableAt ℝ F q) :
    Pinch.sqLength (fun w => Complex.I * F w) q = Pinch.sqLength F q ∧
      ‖Pinch.partialS (fun w => Complex.I * F w) q +
          Complex.I * Pinch.partialT (fun w => Complex.I * F w) q‖ =
        ‖Pinch.partialS F q + Complex.I * Pinch.partialT F q‖ := by
  have hd : ∀ v : ℝ × ℝ,
      fderiv ℝ (fun w => Complex.I * F w) q v = Complex.I * fderiv ℝ F q v := fun v => by
    rw [(h.hasFDerivAt.const_mul Complex.I).fderiv]
    rfl
  simp only [Pinch.sqLength, Pinch.partialS, Pinch.partialT, hd, ← mul_add, norm_mul,
    Complex.norm_I, one_mul, and_self]

/-- **The Dirichlet integral** of a function that is imaginary on the edge `s = 0` and real on
the edge `s = 1`. -/
theorem dirichlet_eq_of_imag_real {F : ℝ × ℝ → ℂ} {E : Set (ℝ × ℝ)} (hEf : E.Finite)
    (hEO : E ⊆ Pinch.openStrip) (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsm : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ))
    (h₀ : ∀ t : ℝ, (F (0, t)).re = 0) (h₁ : ∀ t : ℝ, (F (1, t)).im = 0)
    {M : ℝ} (hM : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ M)
    (hfin : ∫⁻ q in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F q) ≠ ⊤) :
    ∫⁻ q in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F q) =
      ∫⁻ q in Pinch.openStrip,
        ENNReal.ofReal (‖Pinch.partialS F q + Complex.I * Pinch.partialT F q‖ ^ 2) := by
  have hnull : volume E = 0 := by
    rw [Measure.volume_eq_prod]
    exact hEf.measure_zero _
  have hd : ∀ q ∈ Pinch.openStrip, q ∉ E → DifferentiableAt ℝ F q := fun q hq hqE =>
    (hsm.contDiffAt (mem_of_superset (((isOpen_Ioo.prod isOpen_univ).inter
      hEf.isClosed.isOpen_compl).mem_nhds ⟨hq, hqE⟩) fun x hx =>
        ⟨prod_mono Ioo_subset_Icc_self subset_rfl hx.1, hx.2⟩)).differentiableAt (by norm_num)
  have hae : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict Pinch.openStrip,
      DifferentiableAt ℝ F q := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with q hq hqE using hd q hq hqE
  have h1 : ∫⁻ q in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength (fun w => Complex.I * F w) q) =
      ∫⁻ q in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F q) :=
    lintegral_congr_ae (hae.mono fun q hq => by simp only [(sqLength_I_mul hq).1])
  have h2 : ∫⁻ q in Pinch.openStrip, ENNReal.ofReal
        (‖Pinch.partialS (fun w => Complex.I * F w) q +
          Complex.I * Pinch.partialT (fun w => Complex.I * F w) q‖ ^ 2) =
      ∫⁻ q in Pinch.openStrip,
        ENNReal.ofReal (‖Pinch.partialS F q + Complex.I * Pinch.partialT F q‖ ^ 2) :=
    lintegral_congr_ae (hae.mono fun q hq => by simp only [(sqLength_I_mul hq).2])
  rw [← h1, ← h2]
  exact Pinch.dirichlet_eq hEf hEO (continuousOn_const.mul hc) (contDiffOn_const.mul hsm)
    (fun t => by simp [h₀]) (fun t => by simp [h₁])
    (fun q hq => by simpa using hM q hq) (h1.trans_ne hfin)

section Strip

variable {D : PointedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- **The strip of a disc.**  It is a solution, has distinct points off finitely many inner
times, and at every inner time the structure carries a lift of `∂/∂s` to one of `∂/∂t`. -/
theorem exists_strip_facts (A : AnalyticData D) (hJ : A.IsPath J) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) :
    IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (fun z => J z.1) univ
        (stripForm u) ∧
      (∃ E : Set (ℝ × ℝ), E.Finite ∧ E ⊆ Pinch.openStrip ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ E → (points (stripForm u z)).Nodup) ∧
      ∀ z ∈ Pinch.openStrip, ∀ (p : Fin D.d → D.Surface) (a b : Fin D.d → ℂ),
        IsVectorLift (stripForm u ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm z)
          p a b →
        J z.1 (mk p) (mkDeriv p a) = mkDeriv p b := by
  obtain ⟨J₀, ⟨-, -, hV, hdiag, -, hT, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hsq := fun s hs => A.sq_apply_of_isPath hJ s hs
  have hsm := (holomorphicDisk_isSmooth_and_decays_proved D A J hJ x y φ u hu).1
  have hfin := finite_diagonalPreimage hV hdiag hJ.2.1 hT hu
  obtain ⟨-, hW, -, hhol⟩ := hu
  have hv := isStripSolution_stripForm hsq hW hhol hsm
  refine ⟨hv, ⟨{z | z ∈ Pinch.openStrip ∧ ¬ (points (stripForm u z)).Nodup}, ?_,
    fun z hz => hz.1, fun z hz hzE => ?_⟩, fun z hz p a b hl => ?_⟩
  · refine Set.Finite.of_finite_image (f := HeegaardFloer.stripMap ∘ Complex.equivRealProdCLM.symm)
      (hfin.subset ?_) fun z hz z' hz' h => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨StripDisc.stripMap_mem_ball (by
        rw [StripDisc.re_equivRealProdCLM_symm]; exact hz.1.1), by
        have := hz.2
        rwa [StripDisc.stripForm_eq] at this⟩
    · refine Complex.equivRealProdCLM.symm.injective ?_
      rw [← stripInv_stripMap (w := Complex.equivRealProdCLM.symm z) (by
          rw [StripDisc.re_equivRealProdCLM_symm]; exact Ioo_subset_Icc_self hz.1.1),
        ← stripInv_stripMap (w := Complex.equivRealProdCLM.symm z') (by
          rw [StripDisc.re_equivRealProdCLM_symm]; exact Ioo_subset_Icc_self hz'.1.1)]
      exact congrArg stripInv h
  · by_cases ho : z ∈ Pinch.openStrip
    · exact not_not.1 fun h => hzE ⟨ho, h⟩
    · refine nodup_points_of_notMem hdiag fun hzV => disjoint_left.1 hT hzV ?_
      obtain ⟨s, t⟩ := z
      rcases hz.1.1.eq_or_lt with h | h
      · subst h
        exact Or.inr (StripDisc.stripForm_mem_of_zero hW t)
      · rcases hz.1.2.eq_or_lt with h' | h'
        · subst h'
          exact Or.inl (StripDisc.stripForm_mem_of_one hW t)
        · exact absurd ⟨⟨h, h'⟩, mem_univ _⟩ ho
  · obtain ⟨s, t⟩ := z
    set w := Complex.equivRealProdCLM.symm (s, t) with hw
    have hew : Complex.equivRealProdCLM w = (s, t) := ContinuousLinearEquiv.apply_symm_apply _ _
    have hmem : Complex.equivRealProdCLM w ∈ univ ∩ Ioo (0 : ℝ) 1 ×ˢ univ := by
      rw [hew]; exact ⟨mem_univ _, hz⟩
    have hnh : univ ∩ Icc (0 : ℝ) 1 ×ˢ univ ∈ 𝓝 ((s, t) : ℝ × ℝ) :=
      inter_mem univ_mem (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
        (prod_mono Ioo_subset_Icc_self Subset.rfl))
    have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (stripForm u)
        (Complex.equivRealProdCLM w) := by
      rw [hew]
      exact ((hv.contMDiffOn _ (mem_of_mem_nhds hnh)).contMDiffAt hnh).mdifferentiableAt (by simp)
    have hfd : ∀ a : ℂ, FloerAnalysis.planeDeriv (stripForm u ∘ Complex.equivRealProdCLM) w a =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (stripForm u) (s, t)
          (Complex.equivRealProdCLM a) := fun a => by
      rw [FloerAnalysis.planeDeriv, mfderiv_comp w hvd
        Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        ContinuousLinearEquiv.fderiv, hew]
      rfl
    have heq := hv.equation _ hmem
    rw [hew] at heq
    have hs : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz.1
    have hmk : mk p = stripForm u (s, t) := by rw [hl.1, Function.comp_apply, hew]
    have h10 : Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp
    have h01 : Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hl.2.2.1, hl.2.2.2, hfd, hfd, h10, h01, hmk]
    exact (congrArg (J s (stripForm u (s, t))) (eq_neg_of_add_eq_zero_left heq)).trans
      ((map_neg _ _).trans (neg_eq_iff_eq_neg.2 (hsq s hs _ _)))

end Strip

end FloerAnalysis.Stab
