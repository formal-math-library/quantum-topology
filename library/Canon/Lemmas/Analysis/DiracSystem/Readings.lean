/-
Operators read in finitely many charts as systems of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.DiracSystem.Compact
import Canon.Lemmas.Analysis.DiracSystem.SquareMean
import Canon.Lemmas.SpectralFlow.RegularOperator

/-!
# Operators read in charts as systems of Dirac type

An inner product space of smooth sections over a closed manifold is described by finitely many
readings in charts: linear maps to functions on a model space, with a positive density, compact
cores that carry the norm, representatives of test functions and a rule for gluing limits. A
symmetric operator that is a system of Dirac type in every reading has compact graph-bounded
sets; if weak solutions of such systems are smooth, it is regular in the sense of
`SpectralFlow.RegularOperator`.

## Main results

* `DiracSystem.Readings.exists_cauchySeq_subseq`: compactness of graph-bounded sets.
* `DiracSystem.Readings.exists_weak_solution_of_image`, `DiracSystem.Readings.exists_weak_solution`:
  limits of Cauchy sequences with a given weak image, in particular of weakly killed ones.
* `DiracSystem.Readings.regularOperator`: regularity of the operator.
-/

open MeasureTheory Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι]

variable (μ : Measure E) (F S κ) in
/-- Readings in finitely many charts of an inner product space of sections. -/
structure Readings where
  /-- The image of a chart. -/
  domain : κ → Set E
  /-- The images are open. -/
  isOpen_domain : ∀ c, IsOpen (domain c)
  /-- A compact part of each image; together they carry the norm. -/
  core : κ → Set E
  /-- The cores are compact. -/
  isCompact_core : ∀ c, IsCompact (core c)
  /-- The cores lie in the images. -/
  core_subset : ∀ c, core c ⊆ domain c
  /-- The density of the inner product in a chart. -/
  density : κ → E → ℝ
  /-- The density is smooth. -/
  contDiffOn_density : ∀ c, ContDiffOn ℝ ∞ (density c) (domain c)
  /-- The density is positive. -/
  density_pos : ∀ c, ∀ x ∈ domain c, 0 < density c x
  /-- The reading of a section in a chart. -/
  read : κ → S →ₗ[ℝ] (E → F)
  /-- Readings are smooth. -/
  contDiffOn_read : ∀ c p, ContDiffOn ℝ ∞ (read c p) (domain c)
  /-- The norm is controlled by the readings on the cores. -/
  norm_sq_le : ∃ C, ∀ p, ‖p‖ ^ 2 ≤ C * ∑ c, ∫ x in core c, ‖read c p x‖ ^ 2 ∂μ
  /-- The norm controls each reading on compact sets. -/
  setIntegral_le : ∀ c K, IsCompact K → K ⊆ domain c →
    ∃ C, ∀ p, ∫ x in K, ‖read c p x‖ ^ 2 ∂μ ≤ C * ‖p‖ ^ 2
  /-- A test function in a chart is a section. -/
  exists_inner_eq : ∀ c (ψ : E → F), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ domain c → ∃ q, ∀ p, ⟪p, q⟫ = ∫ x, density c x * ⟪read c p x, ψ x⟫ ∂μ
  /-- A Cauchy sequence whose readings tend to smooth functions converges. -/
  exists_tendsto_of_local : ∀ u : ℕ → S, CauchySeq u →
    (∀ c, ∃ (W : Set E) (w : E → F), IsOpen W ∧ core c ⊆ W ∧ W ⊆ domain c ∧
      ContDiffOn ℝ ∞ w W ∧
        (∀ n, IntegrableOn (fun x => ‖read c (u n) x - w x‖ ^ 2) W μ) ∧
        Tendsto (fun n => ∫ x in W, ‖read c (u n) x - w x‖ ^ 2 ∂μ) atTop (𝓝 0)) →
    ∃ a, Tendsto u atTop (𝓝 a)

variable {μ : Measure E}

/-- A symmetric operator that is in every reading a system of Dirac type. -/
structure Readings.IsDirac (X : Readings F S κ μ) (v : ι → E) (T : End ℝ S)
    (a : κ → ι → E → F →L[ℝ] F) (b : κ → E → F →L[ℝ] F) : Prop where
  /-- The operator is symmetric. -/
  isSymmetric : T.IsSymmetric
  /-- The symbol is smooth. -/
  contDiffOn_symbol : ∀ c i, ContDiffOn ℝ ∞ (a c i) (X.domain c)
  /-- The term of order zero is smooth. -/
  contDiffOn_zeroOrder : ∀ c, ContDiffOn ℝ ∞ (b c) (X.domain c)
  /-- The operator in a reading. -/
  read_apply : ∀ c p, ∀ x ∈ X.domain c, X.read c (T p) x =
    (∑ i, a c i x (fderiv ℝ (X.read c p) x (v i))) + b c x (X.read c p x)
  /-- The symbol is of Dirac type. -/
  exists_gram : ∀ c, ∃ g : ι → ι → E → ℝ, (∀ i j, ContDiffOn ℝ ∞ (g i j) (X.domain c)) ∧
    (∀ i j, ∀ x ∈ X.domain c, ∀ p q,
      ⟪a c i x p, a c j x q⟫ + ⟪a c j x p, a c i x q⟫ = 2 * g i j x * ⟪p, q⟫) ∧
    ∀ x ∈ X.domain c, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, g i j x * ⟪p i, p j⟫

variable [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure]

namespace Readings

variable {X : Readings F S κ μ} {T : End ℝ S} {a : κ → ι → E → F →L[ℝ] F}
  {b : κ → E → F →L[ℝ] F}

/-- A reading cut off inside its chart is bounded in square mean by the norm, and so are its
derivatives by the graph norm. -/
theorem exists_bound_cutoff {v : ι → E} (h : X.IsDirac v T a b) (c : κ) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (hU : tsupport χ ⊆ X.domain c) :
    ∃ C, 0 ≤ C ∧ ∀ p, ∫ x, ‖χ x • X.read c p x‖ ^ 2 ∂μ ≤ C * ‖p‖ ^ 2 ∧
      ∑ i, ∫ x, ‖fderiv ℝ (fun y => χ y • X.read c p y) x (v i)‖ ^ 2 ∂μ ≤
        C * (‖p‖ ^ 2 + ‖T p‖ ^ 2) := by
  set K := tsupport χ with hK
  have hKc : IsCompact K := hs
  obtain ⟨g, hg, hag, hpos⟩ := h.exists_gram c
  obtain ⟨C₁, hC₁, hgard⟩ := exists_sum_integral_sq_le_on (μ := μ) (X.isOpen_domain c) hKc hU v
    (h.contDiffOn_symbol c) hg hag hpos
  obtain ⟨C₂, hC₂⟩ := X.setIntegral_le c K hKc hU
  obtain ⟨Mχ, hMχ⟩ := hKc.exists_bound_of_continuousOn hχ.continuous.continuousOn
  set q : E → F →L[ℝ] F := fun x =>
    (∑ i, fderiv ℝ χ x (v i) • a c i x) - χ x • b c x with hq
  have hqc : ContinuousOn q K :=
    (continuousOn_finsetSum _ fun i _ => (((hχ.continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousOn).smul ((h.contDiffOn_symbol c i).continuousOn.mono hU)).sub
      (hχ.continuous.continuousOn.smul ((h.contDiffOn_zeroOrder c).continuousOn.mono hU))
  obtain ⟨Mq, hMq⟩ := hKc.exists_bound_of_continuousOn hqc
  set M := max 1 (max (|Mχ|) (|Mq|)) with hM
  refine ⟨M ^ 2 * |C₂| + C₁ * (3 * M ^ 2 * |C₂|), by positivity, fun p => ?_⟩
  set u := fun y => χ y • X.read c p y with hu
  have hus : ContDiff ℝ ∞ u :=
    contDiff_smul_of_contDiffOn (X.isOpen_domain c) hχ hU (X.contDiffOn_read c p)
  have hu0 : ∀ x ∉ K, u x = 0 := fun x hx => by simp [hu, image_eq_zero_of_notMem_tsupport hx]
  have hts : tsupport u ⊆ K := closure_minimal (fun x hx => by_contra fun hn => hx (hu0 x hn))
    (isClosed_tsupport χ)
  have hread : ∀ r, IntegrableOn (fun x => ‖X.read c r x‖ ^ 2) K μ := fun r =>
    (((X.contDiffOn_read c r).continuousOn.mono hU).norm.pow 2).integrableOn_compact hKc
  have hle : ∀ r, ∫ x in K, ‖X.read c r x‖ ^ 2 ∂μ ≤ |C₂| * ‖r‖ ^ 2 := fun r =>
    (hC₂ r).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have h1 : ∫ x, ‖u x‖ ^ 2 ∂μ ≤ M ^ 2 * (|C₂| * ‖p‖ ^ 2) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by simp [hu0 x hx]]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hle p) (sq_nonneg M))
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hus.continuous.norm.pow 2).continuousOn.integrableOn_compact hKc)
      ((hread p).const_mul _) hKc.measurableSet fun x hx => ?_
    simp only [hu, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((hMχ x hx).trans ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _)))) 2)
      (sq_nonneg _)
  have himg : ∀ x ∈ K, ∑ i, a c i x (fderiv ℝ u x (v i)) =
      χ x • X.read c (T p) x + q x (X.read c p x) := fun x hx => by
    have hd : DifferentiableAt ℝ (X.read c p) x := ((X.contDiffOn_read c p).contDiffAt
      ((X.isOpen_domain c).mem_nhds (hU hx))).differentiableAt (by simp)
    rw [hu, fderiv_fun_smul ((hχ.differentiable (by simp)) x) hd, h.read_apply c p x (hU hx)]
    simp [hq, Finset.sum_add_distrib, Finset.smul_sum]
  have h2 : ∫ x, ‖∑ i, a c i x (fderiv ℝ u x (v i))‖ ^ 2 ∂μ ≤
      2 * M ^ 2 * (|C₂| * (‖p‖ ^ 2 + ‖T p‖ ^ 2)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by
      simp [fderiv_of_notMem_tsupport ℝ fun h' => hx (hts h')]]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b := ∫ x in K, ‖X.read c p x‖ ^ 2 +
      ‖X.read c (T p) x‖ ^ 2 ∂μ) ?_ (by positivity))
    · rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ (((hread p).add (hread (T p))).const_mul _) hKc.measurableSet
        fun x hx => ?_
      · exact (((continuousOn_finsetSum _ fun i _ =>
          ((h.contDiffOn_symbol c i).continuousOn.mono hU).clm_apply
          (((hus.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn))).norm.pow
          2).integrableOn_compact hKc
      · rw [himg x hx]
        have e1 : ‖χ x • X.read c (T p) x‖ ≤ M * ‖X.read c (T p) x‖ := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right ((hMχ x hx).trans ((le_abs_self _).trans
            ((le_max_left _ _).trans (le_max_right _ _)))) (norm_nonneg _)
        have e2 : ‖q x (X.read c p x)‖ ≤ M * ‖X.read c p x‖ :=
          ((q x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hMq x hx).trans
            ((le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (norm_nonneg _))
        have e3 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add e1 e2)) 2
        nlinarith [sq_nonneg (M * ‖X.read c (T p) x‖ - M * ‖X.read c p x‖)]
    · rw [integral_add (hread p) (hread (T p))]
      nlinarith [hle p, hle (T p)]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (mul_nonneg hC₁ (abs_nonneg C₂)) (mul_nonneg (sq_nonneg M)
      (sq_nonneg ‖p‖))]
  · have hg' := hgard u (contDiff_infty.mp hus 2) hts
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h1) hC₁,
      mul_nonneg (mul_nonneg hC₁ (abs_nonneg C₂)) (mul_nonneg (sq_nonneg M)
      (sq_nonneg ‖T p‖)), mul_nonneg (mul_nonneg (sq_nonneg M) (abs_nonneg C₂))
      (add_nonneg (sq_nonneg ‖p‖) (sq_nonneg ‖T p‖))]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Cut-off readings that are Cauchy in square mean on every core come from a Cauchy sequence. -/
theorem cauchySeq_of_cutoff {χ : κ → E → ℝ} (hχ : ∀ c, ContDiff ℝ ∞ (χ c))
    (hs : ∀ c, HasCompactSupport (χ c)) (hU : ∀ c, tsupport (χ c) ⊆ X.domain c)
    (h1 : ∀ c, ∀ x ∈ X.core c, χ c x = 1) {u : ℕ → S}
    (h : ∀ c, ∀ δ > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j →
      ∫ x, ‖χ c x • X.read c (u i) x - χ c x • X.read c (u j) x‖ ^ 2 ∂μ < δ) :
    CauchySeq u := by
  obtain ⟨C, hC⟩ := X.norm_sq_le
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  set δ := ε ^ 2 / ((|C| + 1) * (Fintype.card κ + 1)) with hδ
  choose N hN using fun c => h c δ (by positivity)
  refine ⟨Finset.univ.sup N, fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  have hc : ∀ c, ∫ x in X.core c, ‖X.read c (u i - u j) x‖ ^ 2 ∂μ ≤ δ := by
    intro c
    have hb := hN c i ((Finset.le_sup (Finset.mem_univ c)).trans hi) j
      ((Finset.le_sup (Finset.mem_univ c)).trans hj)
    refine le_trans ?_ hb.le
    have hd : ∀ y, χ c y • X.read c (u i) y - χ c y • X.read c (u j) y =
        χ c y • X.read c (u i - u j) y := fun y => by simp [smul_sub]
    simp only [hd]
    have hcont : Continuous fun y => χ c y • X.read c (u i - u j) y :=
      (contDiff_smul_of_contDiffOn (X.isOpen_domain c) (hχ c) (hU c)
        (X.contDiffOn_read c _)).continuous
    have hint : Integrable (fun y => ‖χ c y • X.read c (u i - u j) y‖ ^ 2) μ :=
      (hcont.norm.pow 2).integrable_of_hasCompactSupport
        ((hs c).mono fun y hy => by contrapose! hy; simp [Function.notMem_support.1 hy])
    refine le_of_eq_of_le (setIntegral_congr_fun (X.isCompact_core c).measurableSet
      fun y hy => ?_) (setIntegral_le_integral hint (ae_of_all _ fun y => sq_nonneg _))
    simp [h1 c y hy]
  calc ‖u i - u j‖ ^ 2 ≤ |C| * ∑ c, ∫ x in X.core c, ‖X.read c (u i - u j) x‖ ^ 2 ∂μ :=
        (hC _).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Finset.sum_nonneg fun c _ => integral_nonneg fun x => sq_nonneg _))
    _ ≤ |C| * (Fintype.card κ * δ) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun c _ => hc c).trans_eq ?_)
          (abs_nonneg _)
        simp
    _ < ε ^ 2 := by
        rw [hδ, ← mul_assoc, mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg C, sq_pos_of_pos hε, mul_pos (sq_pos_of_pos hε) hε]

/-- A sequence bounded in the graph norm has a Cauchy subsequence. -/
theorem exists_cauchySeq_subseq {bas : Basis ι ℝ E} (h : X.IsDirac bas T a b) (C : ℝ) (u : ℕ → S)
    (hu : ∀ n, ‖u n‖ ≤ C) (hTu : ∀ n, ‖T (u n)‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ) := by
  classical
  choose χ hχ hs hU hr W hW hcW hW1 using fun c =>
    exists_cutoff (X.isCompact_core c) (X.isOpen_domain c) (X.core_subset c)
  suffices key : ∀ s : Finset κ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ c ∈ s, ∀ δ > 0, ∃ N, ∀ i, N ≤ i →
      ∀ j, N ≤ j →
        ∫ x, ‖χ c x • X.read c (u (φ i)) x - χ c x • X.read c (u (φ j)) x‖ ^ 2 ∂μ < δ by
    obtain ⟨φ, hφ, hc⟩ := key Finset.univ
    exact ⟨φ, hφ, cauchySeq_of_cutoff hχ hs hU (fun c x hx => hW1 c x (hcW c hx))
      fun c => hc c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert c s _ ih =>
    obtain ⟨φ, hφ, hc⟩ := ih
    obtain ⟨D, hD, hb⟩ := exists_bound_cutoff h c (hχ c) (hs c) (hU c)
    have hC : 0 ≤ C := (norm_nonneg _).trans (hu 0)
    obtain ⟨ψ, hψ, hψc⟩ := exists_subseq_cauchy_integral_norm_sq_of_basis (μ := μ) bas (hs c)
      (u := fun n y => χ c y • X.read c (u (φ n)) y)
      (fun n => (contDiff_smul_of_contDiffOn (X.isOpen_domain c) (hχ c) (hU c)
        (X.contDiffOn_read c _)).of_le (by simp))
      (fun n x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
      (B := D * (C ^ 2 + C ^ 2))
      (fun n => ((hb _).1).trans (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
        (pow_le_pow_left₀ (norm_nonneg _) (hu _) 2) (sq_nonneg C)) hD))
      (fun n => ((hb _).2).trans (mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (hu _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hTu _) 2)) hD))
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun d hd δ hδ => ?_⟩
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hψc δ hδ
    · obtain ⟨N, hN⟩ := hc d hd δ hδ
      exact ⟨N, fun i hi j hj => hN _ (hi.trans (hψ.id_le i)) _ (hj.trans (hψ.id_le j))⟩

/-- The readings of a Cauchy sequence that `T - k` carries weakly to a section `f` tend on a
neighbourhood of each core to square integrable weak solutions of the system minus `k` with
right hand side the reading of `f`. -/
theorem exists_weak_solution_of_image {v : ι → E} (h : X.IsDirac v T a b) (k : ℝ) {u : ℕ → S}
    (hu : CauchySeq u) {f₀ : S}
    (hk : ∀ p, Tendsto (fun n => ⟪u n, T p - k • p⟫) atTop (𝓝 ⟪f₀, p⟫)) (c : κ) :
    ∃ (W : Set E) (w : E → F), IsOpen W ∧ X.core c ⊆ W ∧ W ⊆ X.domain c ∧ MemLp w 2 μ ∧
      (∀ n, IntegrableOn (fun x => ‖X.read c (u n) x - w x‖ ^ 2) W μ) ∧
      Tendsto (fun n => ∫ x in W, ‖X.read c (u n) x - w x‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
        -(∑ i, ∫ x, (⟪fderiv ℝ ψ x (v i), a c i x (w x)⟫ +
            ⟪ψ x, fderiv ℝ (a c i) x (v i) (w x)⟫) ∂μ) +
          ∫ x, ⟪ψ x, b c x (w x) - k • w x⟫ ∂μ = ∫ x, ⟪ψ x, X.read c f₀ x⟫ ∂μ := by
  have := FiniteDimensional.complete ℝ F
  obtain ⟨χ, hχ, hs, hU, -, W, hW, hcW, hW1⟩ :=
    exists_cutoff (X.isCompact_core c) (X.isOpen_domain c) (X.core_subset c)
  have hWU : W ⊆ X.domain c := fun x hx => hU (subset_tsupport χ (by simp [hW1 x hx]))
  set f := fun n y => χ y • X.read c (u n) y with hf
  have hfs : ∀ n, ContDiff ℝ ∞ (f n) := fun n =>
    contDiff_smul_of_contDiffOn (X.isOpen_domain c) hχ hU (X.contDiffOn_read c _)
  have hfc : ∀ n, HasCompactSupport (f n) := fun n =>
    hs.mono fun y hy => by contrapose! hy; simp [hf, Function.notMem_support.1 hy]
  have hfL : ∀ n, MemLp (f n) 2 μ := fun n =>
    (hfs n).continuous.memLp_of_hasCompactSupport (hfc n)
  obtain ⟨D, hD, hb⟩ := exists_bound_cutoff h c hχ hs hU
  have hfcauchy : ∀ δ > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j →
      ∫ x, ‖f i x - f j x‖ ^ 2 ∂μ < δ := fun δ hδ => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (√(δ / (D + 1))) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 := (hb (u i - u j)).1
    have h2 := pow_lt_pow_left₀ (by simpa [dist_eq_norm] using hN i hi j hj) (norm_nonneg _)
      two_ne_zero
    rw [Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity)] at h2
    have hd : ∀ y, χ y • X.read c (u i - u j) y = f i y - f j y := fun y => by
      simp [hf, smul_sub]
    simp only [hd] at h1
    nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg ‖u i - u j‖)]
  obtain ⟨w, hw, hlim⟩ := exists_memLp_tendsto hfL hfcauchy
  refine ⟨W, w, hW, hcW, hWU, hw, fun n => ?_, ?_, fun ψ hψ hψs hψW => ?_⟩
  · refine (((hfL n).sub hw).norm.integrable_sq.integrableOn).congr_fun (fun y hy => ?_)
      hW.measurableSet
    simp [hf, hW1 y hy]
  · refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hlim
    refine le_of_eq_of_le (setIntegral_congr_fun hW.measurableSet fun y hy => ?_)
      (setIntegral_le_integral (((hfL n).sub hw).norm.integrable_sq)
        (ae_of_all _ fun y => sq_nonneg _))
    simp [hf, hW1 y hy]
  obtain ⟨θ, hθ, hθs, hθU, -, W', -, hW', hθ1⟩ :=
    exists_cutoff hψs (X.isOpen_domain c) (hψW.trans hWU)
  have hψ0 : ∀ x ∉ W, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hψW h')
  set φ : E → F := fun x => (θ x • (X.density c x)⁻¹) • ψ x with hφ
  have hφs : ContDiff ℝ ∞ φ := (contDiff_smul_of_contDiffOn (X.isOpen_domain c) hθ hθU
    ((X.contDiffOn_density c).inv fun x hx => (X.density_pos c x hx).ne')).smul hψ
  have hφt : tsupport φ ⊆ tsupport ψ := closure_mono fun x hx => by
    contrapose! hx
    simp [hφ, Function.notMem_support.1 hx]
  obtain ⟨q, hq⟩ := X.exists_inner_eq c φ hφs (hψs.mono fun x hx => by
      contrapose! hx
      simp [hφ, Function.notMem_support.1 hx]) (hφt.trans (hψW.trans hWU))
  set A : ι → E → F →L[ℝ] F := fun i x => χ x • a c i x with hA
  have hAs : ∀ i, ContDiff ℝ ∞ (A i) := fun i =>
    contDiff_smul_of_contDiffOn (X.isOpen_domain c) hχ hU (h.contDiffOn_symbol c i)
  have hBs : ContDiff ℝ ∞ fun x => χ x • b c x - k • ContinuousLinearMap.id ℝ F :=
    (contDiff_smul_of_contDiffOn (X.isOpen_domain c) hχ hU (h.contDiffOn_zeroOrder c)).sub
      contDiff_const
  have hAW : ∀ i, ∀ x ∈ W, A i x = a c i x ∧ fderiv ℝ (A i) x = fderiv ℝ (a c i) x := by
    refine fun i x hx => ⟨by simp [hA, hW1 x hx], Filter.EventuallyEq.fderiv_eq ?_⟩
    filter_upwards [hW.mem_nhds hx] with y hy
    simp [hA, hW1 y hy]
  have hψd : ∀ i x, x ∉ W → fderiv ℝ ψ x (v i) = 0 := fun i x hx => by
    simp [fderiv_of_notMem_tsupport ℝ fun h' => hx (hψW h')]
  have hintc : ∀ {g : E → ℝ}, Continuous g → (∀ x, ψ x = 0 → fderiv ℝ ψ x = 0 → g x = 0) →
      Integrable g μ := fun hg h0 =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hψs fun x hx =>
      h0 x (image_eq_zero_of_notMem_tsupport hx) (fderiv_of_notMem_tsupport ℝ hx))
  set L : (E → F) → ℝ := fun g =>
    -(∑ i, (∫ x, ⟪adjointMap F (A i x) (fderiv ℝ ψ x (v i)), g x⟫ ∂μ +
        ∫ x, ⟪adjointMap F (fderiv ℝ (A i) x (v i)) (ψ x), g x⟫ ∂μ)) +
      ∫ x, ⟪adjointMap F (χ x • b c x - k • ContinuousLinearMap.id ℝ F) (ψ x), g x⟫ ∂μ with hL
  have hadj : ∀ (B : F →L[ℝ] F) (p g : F), ⟪adjointMap F B p, g⟫ = ⟪p, B g⟫ := fun B p g => by
    rw [real_inner_comm, ← ContinuousLinearMap.id_apply (R₁ := ℝ) p,
      ← ContinuousLinearMap.comp_apply, inner_adjointMap_comp, ContinuousLinearMap.id_apply,
      real_inner_comm]
  have hval : ∀ n, L (f n) = ⟪u n, T q - k • q⟫ := by
    intro n
    have hsym : ⟪u n, T q - k • q⟫ = ⟪T (u n) - k • u n, q⟫ := by
      rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        h.isSymmetric (u n) q]
    have hread : ∀ x, X.density c x * ⟪X.read c (T (u n) - k • u n) x, φ x⟫ =
        (∑ i, ⟪ψ x, A i x (fderiv ℝ (f n) x (v i))⟫) +
          ⟪ψ x, (χ x • b c x - k • ContinuousLinearMap.id ℝ F) (f n x)⟫ := by
      intro x
      by_cases hx : x ∈ W
      · have hd : fderiv ℝ (f n) x = fderiv ℝ (X.read c (u n)) x := by
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [hW.mem_nhds hx] with y hy
          simp [hf, hW1 y hy]
        have hden := (X.density_pos c x (hWU hx)).ne'
        by_cases hxs : x ∈ tsupport ψ
        · have h1 : θ x = 1 := hθ1 x (hW' hxs)
          rw [show φ x = (X.density c x)⁻¹ • ψ x by simp [hφ, h1], real_inner_smul_right,
            ← mul_assoc, mul_inv_cancel₀ hden, one_mul, hd,
            show f n x = X.read c (u n) x by simp [hf, hW1 x hx]]
          simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hA, hW1 x hx, one_smul,
            h.read_apply c (u n) x (hWU hx), sub_apply, smul_apply, ContinuousLinearMap.id_apply,
            inner_sub_left, inner_sub_right, inner_add_left, sum_inner, real_inner_smul_left,
            real_inner_smul_right]
          simp only [real_inner_comm (ψ x)]
          ring
        · simp [hφ, image_eq_zero_of_notMem_tsupport hxs]
      · simp [hφ, hψ0 x hx]
    have hibp : ∀ i, ∫ x, ⟪ψ x, A i x (fderiv ℝ (f n) x (v i))⟫ ∂μ =
        -(∫ x, ⟪adjointMap F (A i x) (fderiv ℝ ψ x (v i)), f n x⟫ ∂μ +
          ∫ x, ⟪adjointMap F (fderiv ℝ (A i) x (v i)) (ψ x), f n x⟫ ∂μ) := by
      intro i
      have e := integral_inner_fderiv_eq (μ := μ) (u := ψ) (w := f n) (B := A i)
        (hψ.of_le (by simp)) ((hfs n).of_le (by simp)) ((hAs i).of_le (by simp)) hψs (v i)
      rw [integral_add (hintc (hψ.continuous.inner ((((hAs i).continuous_fderiv
          (by simp)).clm_apply continuous_const).clm_apply (hfs n).continuous))
          fun x hx _ => by simp [hx])
        (hintc (hψ.continuous.inner ((hAs i).continuous.clm_apply (((hfs n).continuous_fderiv
          (by simp)).clm_apply continuous_const))) fun x hx _ => by simp [hx])] at e
      simp only [hadj]
      linarith
    rw [hsym, hq]
    simp only [hread]
    have i1 : ∀ i, Integrable (fun x => ⟪ψ x, A i x (fderiv ℝ (f n) x (v i))⟫) μ := fun i =>
      hintc (hψ.continuous.inner ((hAs i).continuous.clm_apply
        (((hfs n).continuous_fderiv (by simp)).clm_apply continuous_const)))
        fun x hx _ => by simp [hx]
    have i2 : Integrable
        (fun x => ⟪ψ x, (χ x • b c x - k • ContinuousLinearMap.id ℝ F) (f n x)⟫) μ :=
      hintc (hψ.continuous.inner (hBs.continuous.clm_apply (hfs n).continuous))
        fun x hx _ => by simp [hx]
    rw [integral_add (integrable_finsetSum _ fun i _ => i1 i) i2,
      integral_finsetSum _ fun i _ => i1 i]
    simp only [hL, hibp, Finset.sum_neg_distrib, hadj]
  have htest : ∀ {B : E → F →L[ℝ] F} {p : E → F}, Continuous B → Continuous p →
      HasCompactSupport p → MemLp (fun x => adjointMap F (B x) (p x)) 2 μ := fun hB hp hpc =>
    (((adjointMap F).continuous.comp hB).clm_apply hp).memLp_of_hasCompactSupport
      (hpc.mono fun x hx => by contrapose! hx; simp [Function.notMem_support.1 hx])
  have hLlim : Tendsto (fun n => L (f n)) atTop (𝓝 (L w)) := by
    refine ((tendsto_finsetSum _ fun i _ => ?_).neg).add (tendsto_integral_inner
      (htest hBs.continuous hψ.continuous hψs) hw hfL hlim)
    exact (tendsto_integral_inner (htest (hAs i).continuous
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hψs.fderiv_apply ℝ (v i))) hw hfL hlim).add
      (tendsto_integral_inner (htest (((hAs i).continuous_fderiv (by simp)).clm_apply
        continuous_const) hψ.continuous hψs) hw hfL hlim)
  have hLw : L w = ∫ x, ⟪ψ x, X.read c f₀ x⟫ ∂μ := by
    rw [tendsto_nhds_unique hLlim ((hk q).congr fun n => (hval n).symm), hq]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hxs : x ∈ tsupport ψ
    · simp only [hφ, hθ1 x (hW' hxs), smul_eq_mul, one_mul, real_inner_smul_right]
      rw [← mul_assoc, mul_inv_cancel₀ (X.density_pos c x (hWU (hψW hxs))).ne', one_mul,
        real_inner_comm]
    · simp [hφ, image_eq_zero_of_notMem_tsupport hxs]
  refine Eq.trans ?_ hLw
  have hint : ∀ {B : E → F →L[ℝ] F} {p : E → F}, Continuous B → Continuous p →
      HasCompactSupport p → Integrable (fun x => ⟪p x, B x (w x)⟫) μ := fun {B p} hB hp hpc => by
    simpa only [Function.comp_apply, hadj] using integrable_inner_test (μ := μ)
      (((adjointMap F).continuous.comp hB).clm_apply hp)
      (hpc.mono fun x hx => by contrapose! hx; simp [Function.notMem_support.1 hx]) hw
  simp only [hL, hadj]
  congr 1
  · refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    rw [← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ W
      · simp only [(hAW i x hx).1, (hAW i x hx).2]
      · simp [hψ0 x hx, hψd i x hx]
    · exact hint (hAs i).continuous ((hψ.continuous_fderiv (by simp)).clm_apply
        continuous_const) (hψs.fderiv_apply ℝ (v i))
    · exact hint (((hAs i).continuous_fderiv (by simp)).clm_apply continuous_const)
        hψ.continuous hψs
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ W
    · simp [hW1 x hx, inner_sub_right]
    · simp [hψ0 x hx]

/-- The readings of a Cauchy sequence that `T - k` kills weakly tend on a neighbourhood of each
core to square integrable weak solutions of the system minus `k`. -/
theorem exists_weak_solution {v : ι → E} (h : X.IsDirac v T a b) (k : ℝ) {u : ℕ → S}
    (hu : CauchySeq u) (hk : ∀ p, Tendsto (fun n => ⟪u n, T p - k • p⟫) atTop (𝓝 0)) (c : κ) :
    ∃ (W : Set E) (w : E → F), IsOpen W ∧ X.core c ⊆ W ∧ W ⊆ X.domain c ∧ MemLp w 2 μ ∧
      (∀ n, IntegrableOn (fun x => ‖X.read c (u n) x - w x‖ ^ 2) W μ) ∧
      Tendsto (fun n => ∫ x in W, ‖X.read c (u n) x - w x‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
        -(∑ i, ∫ x, (⟪fderiv ℝ ψ x (v i), a c i x (w x)⟫ +
            ⟪ψ x, fderiv ℝ (a c i) x (v i) (w x)⟫) ∂μ) +
          ∫ x, ⟪ψ x, b c x (w x) - k • w x⟫ ∂μ = 0 := by
  obtain ⟨W, w, hW, hcW, hWU, hw, hint, hlim, hweak⟩ :=
    exists_weak_solution_of_image h k hu (f₀ := 0) (by simpa only [inner_zero_left] using hk) c
  exact ⟨W, w, hW, hcW, hWU, hw, hint, hlim, fun ψ hψ hψs hψW => by
    simpa using hweak ψ hψ hψs hψW⟩

/-- An operator read as a system of Dirac type is regular, as soon as the weak solutions of such
systems are smooth. -/
theorem regularOperator {bas : Basis ι ℝ E} (h : X.IsDirac bas T a b)
    (hreg : ∀ c (k : ℝ), ∀ W : Set E, IsOpen W → W ⊆ X.domain c → ∀ w : E → F, MemLp w 2 μ →
      (∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
        -(∑ i, ∫ x, (⟪fderiv ℝ ψ x (bas i), a c i x (w x)⟫ +
            ⟪ψ x, fderiv ℝ (a c i) x (bas i) (w x)⟫) ∂μ) +
          ∫ x, ⟪ψ x, b c x (w x) - k • w x⟫ ∂μ = 0) →
      ∃ g : E → F, ContDiffOn ℝ ∞ g W ∧ w =ᵐ[μ.restrict W] g) :
    SpectralFlow.RegularOperator T := by
  refine ⟨h.isSymmetric, fun C u hu hTu => exists_cauchySeq_subseq h C u hu hTu,
    fun k u hu hk => X.exists_tendsto_of_local u hu fun c => ?_⟩
  obtain ⟨W, w, hW, hcW, hWU, hw, hint, hlim, hweak⟩ := exists_weak_solution h k hu hk c
  obtain ⟨g, hg, hwg⟩ := hreg c k W hW hWU w hw hweak
  refine ⟨W, g, hW, hcW, hWU, hg, fun n => (hint n).congr_fun_ae ?_,
    hlim.congr fun n => integral_congr_ae ?_⟩
  · filter_upwards [hwg] with x hx
    rw [hx]
  filter_upwards [hwg] with x hx
  rw [hx]

end Readings

end DiracSystem
