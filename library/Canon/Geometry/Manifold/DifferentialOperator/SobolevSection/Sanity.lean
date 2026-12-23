/-
Tests for the Sobolev spaces of sections.
-/
import Canon.Lemmas.Manifold.EllipticGlobal.Adapted
import Canon.Lemmas.Manifold.SobolevSection.Characters
import Canon.Lemmas.Manifold.SobolevSection.SquareIntegrable

/-!
# Tests for Sobolev spaces of sections

On every closed manifold the spaces `Hᵏ` are complete, the smooth sections are embedded with
dense image, operators extend with the loss of their order, `Hᵏ'` maps to `Hᵏ` for `k ≤ k'`, and the
topology is given by one norm, that of finitely many operators (cut-off partial derivatives of
coordinates). `H⁰` is the Hilbert space of square integrable sections. The pairing is the only
continuous extension of the `L²` product, conjugate linear in the smooth section and bounded by the
`L²` norms; the characters of the circle are orthonormal for it.
On the flat torus `H⁰` of the trivial line bundle is `L²`: the component at the identity is a
bijection that controls all the others; the identity does not extend to a continuous map `H⁰ →
H¹`, whose test operators grow at most linearly on the characters.
-/

noncomputable section

namespace Manifold.SobolevSectionSanity

open Bundle MeasureTheory Filter Topology
open scoped Manifold ContDiff InnerProductSpace
open Manifold.FlatTorus

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]

/-- The spaces are complete, with the smooth sections embedded densely. -/
theorem completion (k : ℕ) :
    CompleteSpace (sobolevSections g 𝕜 F V k) ∧
      DenseRange (toSobolevSections (𝕜 := 𝕜) (F := F) (V := V) g k) ∧
      Function.Injective (toSobolevSections (𝕜 := 𝕜) (F := F) (V := V) g k) :=
  ⟨completeSpace_sobolevSections g k, denseRange_toSobolevSections g k,
    toSobolevSections_injective g k⟩

/-- The pairing restricts to the `L²` product of smooth sections, in this order. -/
theorem pairing_toSobolev (k : ℕ) (t s : contMDiffSections (𝓡 n) 𝕜 F V) :
    sobolevPairing g k t (toSobolevSections g k s) = sectionInner g t s :=
  sobolevPairing_toSobolevSections g k t s

/-- The pairing is the only continuous linear form on `Hᵏ` that is the `L²` product with `t` on the
smooth sections. -/
theorem pairing_unique {k : ℕ} {t : contMDiffSections (𝓡 n) 𝕜 F V}
    {B : sobolevSections g 𝕜 F V k →L[𝕜] 𝕜}
    (hB : ∀ s, B (toSobolevSections g k s) = sectionInner g t s) : B = sobolevPairing g k t :=
  eq_sobolevPairing g hB

/-- The pairing is conjugate linear in the smooth section. -/
theorem pairing_smul_add (k : ℕ) (c : 𝕜) (t t' : contMDiffSections (𝓡 n) 𝕜 F V)
    (u : sobolevSections g 𝕜 F V k) :
    sobolevPairing g k (c • t + t') u =
      (starRingEnd 𝕜) c * sobolevPairing g k t u + sobolevPairing g k t' u := by
  rw [sobolevPairing_add, sobolevPairing_smul]

/-- The space `H⁰` is the Hilbert space of square integrable sections. -/
theorem order_zero :
    ∃ e : UniformSpace.Completion (L2Sections 𝕜 F V g) ≃L[𝕜] sobolevSections g 𝕜 F V 0,
      ∀ s, e (toSectionL2 g 𝕜 s) = toSobolevSections g 0 s :=
  exists_l2_equiv_sobolevSections g 𝕜 F V

/-- Every `Hᵏ` maps to the square integrable sections, the pairing is the product there, and it is
bounded by the product of the `L²` norms. -/
theorem pairing_eq_inner (k : ℕ) :
    ∃ ι : sobolevSections g 𝕜 F V k →L[𝕜] UniformSpace.Completion (L2Sections 𝕜 F V g),
      (∀ s, ι (toSobolevSections g k s) = toSectionL2 g 𝕜 s) ∧
        ∀ t u, sobolevPairing g k t u = ⟪toSectionL2 g 𝕜 t, ι u⟫_𝕜 ∧
          ‖sobolevPairing g k t u‖ ≤ ‖toSectionL2 g 𝕜 t‖ * ‖ι u‖ := by
  obtain ⟨ι, h, h'⟩ := exists_sobolevPairing_eq_inner g 𝕜 F V k
  exact ⟨ι, h, fun t u => ⟨h' t u, h' t u ▸ norm_inner_le_norm _ _⟩⟩

omit [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] in
/-- There is a continuous map `Hᵏ' → Hᵏ` extending the identity for `k ≤ k'`. -/
theorem inclusion {k k' : ℕ} (h : k ≤ k') :
    ∃ ι : sobolevSections g 𝕜 F V k' →L[𝕜] sobolevSections g 𝕜 F V k,
      ∀ s, ι (toSobolevSections g k' s) = toSobolevSections g k s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact exists_sobolevExtension g (isDifferentialOperator_id.of_zero m) k

omit [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] in
/-- For a smooth bundle of finite rank one norm carries the topology: that of finitely many
operators of order at most `k`, in whose completion the smooth sections sit as in `Hᵏ`. -/
theorem finitely_many_operators (k : ℕ) :
    ∃ (N : ℕ) (Q : Fin N → SobolevTestOperator n 𝕜 F V k)
      (e : finiteSobolevModel g Q ≃L[𝕜] sobolevSections g 𝕜 F V k),
      ∀ s, e (toFiniteSobolevModel g Q s) = toSobolevSections g k s := by
  obtain ⟨A, hA⟩ := EllipticPatch.exists_atlas (n := n) (M := M)
    (fun p => (trivializationAt F V p).baseSet)
    fun p => (trivializationAt F V p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p)
  obtain ⟨N, Q, hQ⟩ :=
    (EllipticPatch.Atlas.measuresSobolev (𝕜 := 𝕜) (V₀ := V) g (A := A) hA k).exists_dominatingFamily
  obtain ⟨e, he⟩ := exists_finiteSobolevModel g Q hQ
  exact ⟨N, Q, e, he⟩

end General

/-- The coordinate derivative of the circle extends to `Hᵏ⁺¹ → Hᵏ`. -/
theorem partialDeriv_extends (k : ℕ) :
    ∃ T : sobolevSections (metric 1) ℂ ℂ (Bundle.Trivial (FlatTorus 1) ℂ) (k + 1) →L[ℂ]
        sobolevSections (metric 1) ℂ ℂ (Bundle.Trivial (FlatTorus 1) ℂ) k,
      ∀ s, T (toSobolevSections (metric 1) (k + 1) s) =
        toSobolevSections (metric 1) k (partialDeriv 0 s) :=
  exists_sobolevExtension (metric 1) (isDifferentialOperator_partialDeriv 0) k

/-- The smooth functions on the circle. -/
abbrev CircleFun : Type := TorusFun 1

/-- The space `H⁰` of the trivial line bundle of the circle. -/
abbrev HZero : Type :=
  ↥(sobolevSections (metric 1) ℂ ℂ (Bundle.Trivial (FlatTorus 1) ℂ) 0)

/-- The component at the identity operator. -/
def idComponent (u : HZero) : Lp ℂ 2 (Riemannian.volumeMeasure (metric 1)) :=
  u.1 ⟨LinearMap.id, isDifferentialOperator_id⟩

/-- The constant function `1` on the circle. -/
def oneFun : CircleFun := ⟨fun _ => (1 : ℂ), mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩

/-- An operator of order zero to functions is multiplication by its value at `1`. -/
theorem apply_eq_mul_of_order_zero (P : CircleFun →ₗ[ℂ] CircleFun)
    (hP : IsDifferentialOperator 0 P) :
    ∀ (s : CircleFun) q, ((P s).1 q : ℂ) = s.1 q * (P oneFun).1 q := by
  let one : CircleFun := oneFun
  have hmul : ∀ (f : C^∞⟮𝓡 1, FlatTorus 1; 𝓘(ℝ, ℝ), ℝ⟯) q,
      (P (contMDiffSections.smulFun f one)).1 q = (f q : ℂ) * (P one).1 q :=
    fun f q => isDifferentialOperator_zero_iff.1 hP f one q
  intro s q
  have hs := mem_contMDiffSections_trivial_iff.1 s.2
  let a : C^∞⟮𝓡 1, FlatTorus 1; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y => (s.1 y : ℂ).re, Complex.reCLM.contDiff.comp_contMDiff hs⟩
  let b : C^∞⟮𝓡 1, FlatTorus 1; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y => (s.1 y : ℂ).im, Complex.imCLM.contDiff.comp_contMDiff hs⟩
  have hsplit : s = contMDiffSections.smulFun a one + Complex.I • contMDiffSections.smulFun b one := by
    refine Subtype.ext (funext fun y => ?_)
    change (s.1 y : ℂ) = ((s.1 y : ℂ).re : ℂ) * 1 + Complex.I * (((s.1 y : ℂ).im : ℂ) * 1)
    rw [mul_one, mul_one, mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  conv_lhs => rw [hsplit, map_add, map_smul]
  change (P (contMDiffSections.smulFun a one)).1 q +
    Complex.I * (P (contMDiffSections.smulFun b one)).1 q = _
  rw [hmul, hmul]
  change ((s.1 q : ℂ).re : ℂ) * _ + Complex.I * (((s.1 q : ℂ).im : ℂ) * _) = _
  conv_rhs => rw [← Complex.re_add_im (s.1 q : ℂ)]
  ring

/-- An operator of order zero to functions is multiplication by its value at `1`, hence bounded in
`L²` by the supremum of that value. -/
theorem norm_apply_le_of_order_zero (P : CircleFun →ₗ[ℂ] CircleFun)
    (hP : IsDifferentialOperator 0 P) :
    ∃ C, ∀ s, ‖smoothFunToL2 (metric 1) (P s)‖ ≤ C * ‖smoothFunToL2 (metric 1) s‖ := by
  let one : CircleFun := oneFun
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous (continuous_contMDiffSections_trivial (P one))
  have key := apply_eq_mul_of_order_zero P hP
  have := Riemannian.volumeMeasure_isFiniteMeasure (metric 1)
  refine ⟨C, fun s => Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
      (μ := Riemannian.volumeMeasure (metric 1)) (𝕜 := ℂ)
      (⟨(P s).1, continuous_contMDiffSections_trivial _⟩ : C(FlatTorus 1, ℂ)),
    ContinuousMap.coeFn_toLp (p := 2)
      (μ := Riemannian.volumeMeasure (metric 1)) (𝕜 := ℂ)
      (⟨s.1, continuous_contMDiffSections_trivial _⟩ : C(FlatTorus 1, ℂ))] with q hq hq'
  calc ‖_‖ = ‖((P s).1 q : ℂ)‖ := congrArg norm hq
    _ ≤ C * ‖(s.1 q : ℂ)‖ := by
        rw [key, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC q) (norm_nonneg _)
    _ = C * ‖_‖ := congrArg (fun z => C * ‖z‖) hq'.symm

/-- In `H⁰` every component is bounded by the component at the identity. -/
theorem norm_component_le (P : CircleFun →ₗ[ℂ] CircleFun) (hP : IsDifferentialOperator 0 P) :
    ∃ C, ∀ u : HZero, ‖u.1 ⟨P, hP⟩‖ ≤ C * ‖idComponent u‖ := by
  obtain ⟨C, hC⟩ := norm_apply_le_of_order_zero P hP
  have hP' : Continuous fun u : HZero => u.1 ⟨P, hP⟩ :=
    (continuous_apply _).comp continuous_subtype_val
  have hid : Continuous idComponent :=
    (continuous_apply
      (⟨LinearMap.id, isDifferentialOperator_id⟩ :
        {P : CircleFun →ₗ[ℂ] CircleFun // IsDifferentialOperator 0 P})).comp continuous_subtype_val
  have hclosed : IsClosed {u : HZero | ‖u.1 ⟨P, hP⟩‖ ≤ C * ‖idComponent u‖} :=
    isClosed_le hP'.norm (continuous_const.mul hid.norm)
  refine ⟨C, fun u => (denseRange_toSobolevSections (metric 1) 0).induction_on
    (p := fun u : HZero => ‖u.1 ⟨P, hP⟩‖ ≤ C * ‖idComponent u‖) u hclosed fun s => ?_⟩
  simp only [idComponent, toSobolevSections_apply, LinearMap.id_apply]
  exact hC s

/-- The space `H⁰` is `L²`: every square integrable function is the component at the identity of
exactly one element. -/
theorem idComponent_bijective : Function.Bijective idComponent := by
  refine ⟨fun u v huv => ?_, fun w => ?_⟩
  · refine Subtype.ext (funext fun P => ?_)
    obtain ⟨C, hC⟩ := norm_component_le P.1 P.2
    have h := hC (u - v)
    have h0 : idComponent (u - v) = 0 := by
      change idComponent u - idComponent v = 0
      rw [huv, sub_self]
    rw [h0, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  · obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1
      (denseRange_smoothFunToL2.closure_range ▸ Set.mem_univ w :
        w ∈ closure (Set.range (smoothFunToL2 (metric 1) (𝕜 := ℂ))))
    choose s hs using hx
    have hcauchy : ∀ P : {P : CircleFun →ₗ[ℂ] CircleFun // IsDifferentialOperator 0 P},
        ∃ l, Tendsto (fun j => (toSobolevSections (metric 1) 0 (s j)).1 P) atTop (𝓝 l) := by
      intro P
      obtain ⟨C, hC⟩ := norm_apply_le_of_order_zero P.1 P.2
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
      have hC0 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε / max C 1) (div_pos hε hC0)
      refine ⟨N, fun i hi j hj => ?_⟩
      have h := hN i hi j hj
      rw [← hs i, ← hs j, dist_eq_norm, ← map_sub] at h
      calc dist ((toSobolevSections (metric 1) 0 (s i)).1 P)
            ((toSobolevSections (metric 1) 0 (s j)).1 P)
          = ‖smoothFunToL2 (metric 1) (P.1 (s i - s j))‖ := by
            rw [dist_eq_norm, map_sub P.1, map_sub]
            rfl
        _ ≤ C * ‖smoothFunToL2 (metric 1) (s i - s j)‖ := hC _
        _ ≤ max C 1 * ‖smoothFunToL2 (metric 1) (s i - s j)‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ < max C 1 * (ε / max C 1) := mul_lt_mul_of_pos_left h hC0
        _ = ε := mul_div_cancel₀ _ hC0.ne'
    choose l hl using hcauchy
    have hmem : l ∈ sobolevSections (metric 1) ℂ ℂ (Bundle.Trivial (FlatTorus 1) ℂ) 0 := by
      refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
        (tendsto_pi_nhds.2 hl) (Eventually.of_forall fun j => ?_)
      exact (toSobolevSections (metric 1) 0 (s j)).2
    refine ⟨⟨l, hmem⟩, tendsto_nhds_unique (hl ⟨LinearMap.id, isDifferentialOperator_id⟩) ?_⟩
    simp only [toSobolevSections_apply, LinearMap.id_apply, hs]
    exact hlim

/-- The `L²` product of two characters of the circle. -/
theorem inner_phaseSection (a b : Fin 1 → ℤ) :
    sectionInner (metric 1) (phaseSection a) (phaseSection b) =
      ∫ q, (starRingEnd ℂ) (torusPhase a q) * torusPhase b q ∂haar 1 := by
  rw [sectionInner, volumeMeasure_metric]
  exact integral_congr_ae (ae_of_all _ fun q => (RCLike.inner_apply _ _).trans (mul_comm _ _))

/-- The characters of the circle are orthonormal for the pairing, in every `Hᵏ`. -/
theorem pairing_phaseSection (k : ℕ) (a b : Fin 1 → ℤ) :
    sobolevPairing (metric 1) k (phaseSection a)
      (toSobolevSections (metric 1) k (phaseSection b)) = if a = b then 1 else 0 :=
  sobolevPairing_phaseSection k a b

/-- A character has norm one in `L²`. -/
theorem norm_phase (a : Fin 1 → ℤ) : ‖smoothFunToL2 (metric 1) (phaseSection a)‖ = 1 := by
  have := Riemannian.volumeMeasure_isFiniteMeasure (metric 1)
  have h : sobolevPairing (metric 1) 0 (phaseSection a)
      (toSobolevSections (metric 1) 0 (phaseSection a)) = 1 := by
    rw [pairing_toSobolev, inner_phaseSection]
    have h1 : ∀ q, (starRingEnd ℂ) (torusPhase a q) * torusPhase a q = 1 := fun q => by
      rw [mul_comm, Complex.mul_conj']
      simp [norm_torusPhase]
    simp [h1]
  have h2 : ⟪smoothFunToL2 (metric 1) (phaseSection a),
      smoothFunToL2 (metric 1) (phaseSection a)⟫_ℂ = 1 := by
    rw [pairing_toSobolev] at h
    rw [← h, L2.inner_def, sectionInner]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
      (μ := Riemannian.volumeMeasure (metric 1)) (𝕜 := ℂ)
      (⟨(phaseSection a).1, continuous_contMDiffSections_trivial _⟩ : C(FlatTorus 1, ℂ))] with q hq
    exact congrArg (fun z : ℂ => ⟪z, z⟫_ℂ) hq
  rw [inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖smoothFunToL2 (metric 1) (phaseSection a)‖ ^ 2 = 1 :=
    Complex.ofReal_injective (by simpa using h2)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

/-- The identity does not extend to a continuous map `H⁰ → H¹`: `H¹` is finer. -/
theorem no_extension_zero_one :
    ¬ ∃ T : HZero →L[ℂ] sobolevSections (metric 1) ℂ ℂ (Bundle.Trivial (FlatTorus 1) ℂ) 1,
      ∀ s, T (toSobolevSections (metric 1) 0 s) = toSobolevSections (metric 1) 1 s := by
  rintro ⟨T, hT⟩
  let s : ℕ → CircleFun := fun j => ((j + 1 : ℂ))⁻¹ • phaseSection (fun _ => (j : ℤ) + 1)
  have hnorm : ∀ j, ‖smoothFunToL2 (metric 1) (s j)‖ = 1 / ((j : ℝ) + 1) := fun j => by
    rw [map_smul, norm_smul, norm_phase, mul_one, norm_inv, one_div]
    congr 1
    exact_mod_cast Complex.norm_natCast (j + 1)
  have h0 : Tendsto (fun j => toSobolevSections (metric 1) 0 (s j)) atTop (𝓝 0) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro P
    obtain ⟨C, hC⟩ := norm_apply_le_of_order_zero P.1 P.2
    refine squeeze_zero_norm (fun j => (hC (s j)).trans_eq (by rw [hnorm])) ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
  have h1 := (T.continuous.tendsto 0).comp h0
  simp only [Function.comp_def, hT, map_zero] at h1
  rw [tendsto_subtype_rng, tendsto_pi_nhds] at h1
  have h2 := (h1 ⟨partialDeriv 0, isDifferentialOperator_partialDeriv 0⟩).norm
  simp only [toSobolevSections_apply] at h2
  have hval : ∀ j, ‖smoothFunToL2 (metric 1) (partialDeriv 0 (s j))‖ = 2 * Real.pi := fun j => by
    rw [map_smul, partialDeriv_phaseSection, smul_smul, map_smul, norm_smul, norm_phase]
    have hj : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [show ((j + 1 : ℂ))⁻¹ * (2 * Real.pi * (((j : ℤ) + 1 : ℤ) : ℂ) * Complex.I) =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; field_simp]
    simp [abs_of_pos Real.pi_pos]
  simp only [hval] at h2
  have h3 : (2 * Real.pi : ℝ) = 0 := by
    have := tendsto_nhds_unique tendsto_const_nhds h2
    simpa using this
  linarith [Real.pi_pos]

/-- On the characters of the circle the test operators of `H¹` grow at most linearly in the
frequency: `H¹` sees one derivative and no more. -/
theorem norm_phase_one_le
    (P : {P : CircleFun →ₗ[ℂ] CircleFun // IsDifferentialOperator 1 P}) :
    ∃ C : ℝ, ∀ j : ℕ,
      ‖(toSobolevSections (metric 1) 1 (phaseSection fun _ => (j : ℤ))).1 P‖ ≤ C * (j + 1) := by
  let φ : ℕ → CircleFun := fun j => phaseSection fun _ => (j : ℤ)
  have hs := mem_contMDiffSections_trivial_iff.1 (φ 1).2
  let a : C^∞⟮𝓡 1, FlatTorus 1; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y => ((φ 1).1 y : ℂ).re, Complex.reCLM.contDiff.comp_contMDiff hs⟩
  let b : C^∞⟮𝓡 1, FlatTorus 1; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y => ((φ 1).1 y : ℂ).im, Complex.imCLM.contDiff.comp_contMDiff hs⟩
  let K : CircleFun →ₗ[ℂ] CircleFun :=
    commutatorFun P.1 a + Complex.I • commutatorFun P.1 b
  have hK : IsDifferentialOperator 0 K :=
    IsDifferentialOperator.add (P.2 a) (IsDifferentialOperator.const_smul Complex.I (P.2 b))
  have hmul : ∀ j q, ((φ (j + 1)).1 q : ℂ) = (φ 1).1 q * (φ j).1 q := by
    intro j q
    obtain ⟨x, rfl⟩ := proj_surjective q
    change torusPhase _ (proj x) = torusPhase _ (proj x) * torusPhase _ (proj x)
    rw [torusPhase_proj, torusPhase_proj, torusPhase_proj, ← Complex.exp_add]
    simp only [Fin.sum_univ_one]
    push_cast
    ring_nf
  have hsplit : ∀ j, φ (j + 1) =
      contMDiffSections.smulFun a (φ j) + Complex.I • contMDiffSections.smulFun b (φ j) := by
    intro j
    refine Subtype.ext (funext fun y => ?_)
    change ((φ (j + 1)).1 y : ℂ) = (((φ 1).1 y : ℂ).re : ℂ) * (φ j).1 y +
      Complex.I * ((((φ 1).1 y : ℂ).im : ℂ) * (φ j).1 y)
    rw [hmul]
    nth_rewrite 1 [← Complex.re_add_im ((φ 1).1 y : ℂ)]
    ring
  have hstep : ∀ j q, ((P.1 (φ (j + 1))).1 q : ℂ) =
      (φ 1).1 q * (P.1 (φ j)).1 q + (φ j).1 q * (K oneFun).1 q := by
    intro j q
    rw [← apply_eq_mul_of_order_zero K hK (φ j) q, hsplit, map_add, map_smul]
    change ((P.1 (contMDiffSections.smulFun a (φ j))).1 q : ℂ) +
        Complex.I * (P.1 (contMDiffSections.smulFun b (φ j))).1 q =
      ((φ 1).1 q : ℂ) * (P.1 (φ j)).1 q +
        (((P.1 (contMDiffSections.smulFun a (φ j))).1 q -
            (((φ 1).1 q : ℂ).re : ℂ) * (P.1 (φ j)).1 q) +
          Complex.I * ((P.1 (contMDiffSections.smulFun b (φ j))).1 q -
            (((φ 1).1 q : ℂ).im : ℂ) * (P.1 (φ j)).1 q))
    nth_rewrite 1 [← Complex.re_add_im ((φ 1).1 q : ℂ)]
    ring
  obtain ⟨C₀, hC₀⟩ := exists_norm_le_of_continuous
    (continuous_contMDiffSections_trivial (P.1 (φ 0)))
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_of_continuous
    (continuous_contMDiffSections_trivial (K oneFun))
  have hphase : ∀ j q, ‖((φ j).1 q : ℂ)‖ = 1 := fun j q => norm_torusPhase _ q
  have hbound : ∀ (j : ℕ) q, ‖((P.1 (φ j)).1 q : ℂ)‖ ≤ C₀ + (j : ℝ) * C₁ := by
    intro j q
    induction j with
    | zero => simpa using hC₀ q
    | succ j ih =>
      rw [hstep]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hphase, hphase, one_mul, one_mul, Nat.cast_succ]
      have hC₁q : ‖((K oneFun).1 q : ℂ)‖ ≤ C₁ := hC₁ q
      linarith
  have := Riemannian.volumeMeasure_isFiniteMeasure (metric 1)
  refine ⟨max C₀ C₁, fun j => ?_⟩
  rw [toSobolevSections_apply]
  calc ‖smoothFunToL2 (metric 1) (P.1 (φ j))‖
      ≤ (max C₀ C₁ * (j + 1)) * ‖smoothFunToL2 (metric 1) (φ j)‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
            (μ := Riemannian.volumeMeasure (metric 1)) (𝕜 := ℂ)
            (⟨(P.1 (φ j)).1, continuous_contMDiffSections_trivial _⟩ : C(FlatTorus 1, ℂ)),
          ContinuousMap.coeFn_toLp (p := 2)
            (μ := Riemannian.volumeMeasure (metric 1)) (𝕜 := ℂ)
            (⟨(φ j).1, continuous_contMDiffSections_trivial _⟩ : C(FlatTorus 1, ℂ))] with q hq hq'
        calc ‖_‖ = ‖((P.1 (φ j)).1 q : ℂ)‖ := congrArg norm hq
          _ ≤ max C₀ C₁ * (j + 1) * ‖((φ j).1 q : ℂ)‖ := by
              rw [hphase, mul_one]
              have := hbound j q
              have hj : (0 : ℝ) ≤ j := j.cast_nonneg
              nlinarith [le_max_left C₀ C₁, le_max_right C₀ C₁]
          _ = max C₀ C₁ * (j + 1) * ‖_‖ := congrArg (fun z => max C₀ C₁ * (j + 1) * ‖z‖) hq'.symm
    _ = max C₀ C₁ * (j + 1) := by rw [norm_phase, mul_one]

end Manifold.SobolevSectionSanity

end
