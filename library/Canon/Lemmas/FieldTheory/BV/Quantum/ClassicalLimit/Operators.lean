/-
The operators on fields given by the kernels of small parametrices.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Integral
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Observables
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Proper

/-!
# The operators of the kernels along parametrices that tend to zero

A smooth kernel acts on fields by integration in the second point.  Along a sequence of
parametrices that tends to zero the operators of the propagator differences converge smoothly on
each test field, those of the regularised kernels converge to the inverse pairing, and all these
kernels live in one proper closed set.

## Main definitions and results

* `BVTheory.kernelOperator`: the operator, and `BVTheory.integral_mul_kernelOperator_swap`: its
  transpose.
* `BVTheory.PropagatorsTendToZero.exists_tendstoSmoothly_kernelOperator`,
  `BVTheory.PropagatorsTendToZero.tendstoSmoothly_kernelOperator_regularised`: the limits.
* `BVTheory.TendsToZero.exists_proper_support`: the common support.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {E : FieldBundle n M}

/-- The operator of a two point kernel: integration against the field in the second point. -/
def kernelOperator (μ : Measure M) (K : Kernel E 2) (g : M → Fin E.size → ℝ) :
    M → Fin E.size → ℝ :=
  fun z c' => ∫ x, ∑ c, K ![z, x] ![c', c] * g x c ∂μ

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [BorelSpace M] {μ : Measure M}
  (hμ : IsSmoothPositiveDensity n μ)
include hμ

/-- The operator of a smooth kernel takes test fields to smooth fields. -/
theorem contMDiff_kernelOperator {K : Kernel E 2} (hK : IsSmoothKernel K)
    {g : M → Fin E.size → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g)
    (hgc : HasCompactSupport g) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (kernelOperator μ K g) := by
  refine contMDiff_pi_space.2 fun c' z₀ => ?_
  obtain ⟨e, G, χ, he, hG, -, hχ1, hinv⟩ := exists_coordinates n z₀
  have hp : ContMDiff ((𝓡 n).prod (𝓡 n)) (powModel n 2) ∞
      fun q : EuclideanSpace ℝ (Fin n) × M => ![G q.1, q.2] :=
    contMDiff_pow_iff.2 fun i => by
      fin_cases i
      · exact hG.comp contMDiff_fst
      · exact contMDiff_snd
  have h := contDiff_integral_of_eq_zero hμ hgc
    (h := fun t x => ∑ c, K ![G t, x] ![c', c] * g x c)
    (contMDiff_finsetSum fun c _ => ((contMDiff_pi_space.1 hK _).comp hp).mul
      ((contMDiff_pi_space.1 hg c).comp contMDiff_snd))
    fun t x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  refine (h.contMDiff.comp he).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hχ1] with z hz
  show kernelOperator μ K g z c' = _
  rw [← congrArg (fun w => kernelOperator μ K g w c') (hinv z (by simp [hz]))]
  rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- The functional of a kernel on a product of test fields is the pairing with its operator. -/
theorem kernelIntegral_pairKernel_kernelOperator {K : Kernel E 2} (hK : IsSmoothKernel K)
    (u : M → Fin E.size → ℝ) {g : M → Fin E.size → ℝ}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g) (hgc : HasCompactSupport g) :
    kernelIntegral μ K (pairKernel u g) = ∫ z, ∑ a, u z a * kernelOperator μ K g z a ∂μ := by
  have := hμ.isLocallyFiniteMeasure
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hint : ∀ a, Integrable (fun x => ∑ c, K ![z, x] ![a, c] * g x c) μ := fun a =>
    (continuous_finsetSum _ fun c _ => (((continuous_apply _).comp hK.continuous).comp
      (continuous_pair.comp ((continuous_const (y := z)).prodMk continuous_id))).mul
        ((continuous_apply c).comp hg.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hgc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  simp only [kernelOperator, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (hint a).const_mul (u z a)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [sum_word_two, Finset.mul_sum, pairKernel, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

variable [SecondCountableTopology M]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The transpose of the operator of a symmetric kernel of degree `e`, on test fields. -/
theorem integral_mul_kernelOperator_swap_test {K : Kernel E 2} (hK : IsSmoothKernel K)
    (hKs : reindex (Equiv.swap (0 : Fin 2) 1) K = K) {e : ℤ}
    (hKd : ∀ x α, E.wordDegree α ≠ e → K x α = 0) {u g : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (huc : HasCompactSupport u)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g) (hgc : HasCompactSupport g) :
    ∫ z, ∑ a, u z a * kernelOperator μ K g z a ∂μ =
      ∫ z, ∑ a, (-1 : ℝ) ^ ((e - 1) * E.degree a) * g z a * kernelOperator μ K u z a ∂μ := by
  let g' : M → Fin E.size → ℝ := fun z a => (-1 : ℝ) ^ ((e - 1) * E.degree a) * g z a
  rw [← kernelIntegral_pairKernel_kernelOperator hμ hK u hg hgc]
  refine Eq.trans ?_ (kernelIntegral_pairKernel_kernelOperator hμ hK g' hu huc)
  conv_lhs => rw [← hKs]
  rw [kernelIntegral_reindex hμ hK (isTestKernel_pairKernel hu huc hg hgc)]
  refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y =>
    Finset.sum_congr rfl fun α _ => ?_))
  by_cases hd : E.wordDegree α = e
  · rw [reindex_swap_apply]
    simp only [pairKernel, g', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs : (-1 : ℝ) ^ (E.degree (α 0) * E.degree (α 1)) =
        (-1 : ℝ) ^ ((e - 1) * E.degree (α 0)) := by
      have he : E.degree (α 1) = e - E.degree (α 0) := by
        simp [FieldBundle.wordDegree, Fin.sum_univ_two] at hd; omega
      have h2 : E.degree (α 0) * E.degree (α 1) + E.degree (α 0) * (E.degree (α 0) - 1) =
          (e - 1) * E.degree (α 0) := by rw [he]; ring
      rw [← h2, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        (Int.even_mul_pred_self _).neg_one_zpow, mul_one]
    rw [hs]
    ring
  · simp [hKd _ _ hd]

/-- **The transpose of the operator of a symmetric proper kernel of degree `e`.** -/
theorem integral_mul_kernelOperator_swap [LocallyCompactSpace M] {K : Kernel E 2}
    (hK : IsSmoothKernel K)
    (hKp : ∀ (p : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x p ∈ C}))
    (hKs : reindex (Equiv.swap (0 : Fin 2) 1) K = K) {e : ℤ}
    (hKd : ∀ x α, E.wordDegree α ≠ e → K x α = 0) {u g : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g)
    (hc : HasCompactSupport u ∨ HasCompactSupport g) :
    ∫ z, ∑ a, u z a * kernelOperator μ K g z a ∂μ =
      ∫ z, ∑ a, (-1 : ℝ) ^ ((e - 1) * E.degree a) * g z a * kernelOperator μ K u z a ∂μ := by
  obtain ⟨C, hC, hsupp⟩ : ∃ C, IsCompact C ∧ (tsupport u ⊆ C ∨ tsupport g ⊆ C) :=
    hc.elim (fun h => ⟨_, h, .inl subset_rfl⟩) fun h => ⟨_, h, .inr subset_rfl⟩
  obtain ⟨L, hL, hCL⟩ := exists_isConfinedOver hKp hC
  obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff_eq_one_nhds (n := n) (hC.union hL)
  -- a pair of fields is read through the kernel only where the cut-off is one
  have hread : ∀ (v w : M → Fin E.size → ℝ), tsupport v ⊆ C ∨ tsupport w ⊆ C → ∀ z x,
      ∀ a c, v z a * K ![z, x] ![a, c] * w x c =
        (χ • v) z a * K ![z, x] ![a, c] * (χ • w) x c := by
    intro v w hvw z x a c
    by_cases hK0 : ![z, x] ∈ tsupport K
    · rcases hvw with h | h
      · by_cases hz : z ∈ tsupport v
        · simp [(h1 z (Or.inl (h hz))).eq_of_nhds,
            (h1 x (Or.inr (hCL _ hK0 0 (h hz) 1))).eq_of_nhds]
        · simp [image_eq_zero_of_notMem_tsupport hz]
      · by_cases hx : x ∈ tsupport w
        · simp [(h1 x (Or.inl (h hx))).eq_of_nhds,
            (h1 z (Or.inr (hCL _ hK0 1 (h hx) 0))).eq_of_nhds]
        · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [image_eq_zero_of_notMem_tsupport (f := K) hK0]
  have hcut : ∀ (v w : M → Fin E.size → ℝ), tsupport v ⊆ C ∨ tsupport w ⊆ C →
      ∀ z a, v z a * kernelOperator μ K w z a = (χ • v) z a * kernelOperator μ K (χ • w) z a := by
    intro v w hvw z a
    simp only [kernelOperator, ← integral_const_mul, Finset.mul_sum, ← mul_assoc]
    exact integral_congr_ae (.of_forall fun x =>
      Finset.sum_congr rfl fun c _ => hread v w hvw z x a c)
  have h := integral_mul_kernelOperator_swap_test hμ hK hKs hKd (u := χ • u) (g := χ • g)
    (hχ.smul hu) hχc.smul_right (hχ.smul hg) hχc.smul_right
  refine Eq.trans (integral_congr_ae (.of_forall fun z => Finset.sum_congr rfl fun a _ =>
    hcut u g hsupp z a)) (h.trans (integral_congr_ae (.of_forall fun z =>
      Finset.sum_congr rfl fun a _ => ?_)))
  have := hcut g u hsupp.symm z a
  simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [mul_assoc _ (g z a), mul_assoc _ (χ z * g z a), this]

/-- The operator of a symmetric proper kernel of degree one is its own transpose. -/
theorem integral_mul_kernelOperator_comm [LocallyCompactSpace M] {K : Kernel E 2}
    (hK : IsSmoothKernel K)
    (hKp : ∀ (p : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x p ∈ C}))
    (hKs : reindex (Equiv.swap (0 : Fin 2) 1) K = K)
    (hKd : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) {u g : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g)
    (hc : HasCompactSupport u ∨ HasCompactSupport g) :
    ∫ z, ∑ a, u z a * kernelOperator μ K g z a ∂μ =
      ∫ z, ∑ a, g z a * kernelOperator μ K u z a ∂μ := by
  simpa using integral_mul_kernelOperator_swap hμ hK hKp hKs hKd hu hg hc

omit hμ

section Parametrices

variable {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ : ℕ → Parametrix G} {Φ₀ : Parametrix G}
  {P K : ℕ → Kernel T.bundle 2} {g : M → Fin T.bundle.size → ℝ}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [BorelSpace M] [SecondCountableTopology M] in
/-- The fields that the propagators make of a test field, as operators. -/
theorem PropagatorsTendToZero.exists_field (h : PropagatorsTendToZero Φ)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ g) (hgc : HasCompactSupport g) :
    ∃ v : ℕ → M → Fin T.bundle.size → ℝ, TendstoSmoothly (𝓡 n) v 0 ∧
      ∀ j u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → HasCompactSupport u →
        propagator (Φ j) (pairKernel u g) = ∫ x, ∑ a, u x a * v j x a ∂T.density := by
  obtain ⟨v, hv, hp, hlim⟩ := h g hg hgc
  exact ⟨v, ⟨hv, contMDiff_const, fun r L hL C hC => hL.map_zero ▸ hlim r L hL C hC⟩, hp⟩

omit [SecondCountableTopology M] in
/-- **The operators of the propagator differences converge smoothly on test fields.** -/
theorem PropagatorsTendToZero.exists_tendstoSmoothly_kernelOperator
    (h : PropagatorsTendToZero Φ)
    (hP : ∀ j, IsPropagatorDifference Φ₀ (Φ j) (P j))
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ g) (hgc : HasCompactSupport g) :
    ∃ v, TendstoSmoothly (𝓡 n) (fun j => kernelOperator T.density (P j) g) v := by
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨v, hv, hpair⟩ := h.exists_field hg hgc
  let w : ℕ → M → Fin T.bundle.size → ℝ := fun j z => kernelOperator T.density (P j) g z - v j z
  have hw : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (w j) := fun j =>
    (contMDiff_kernelOperator hμ (hP j).1 hg hgc).sub (hv.1 j)
  have hval : ∀ j (u : M → Fin T.bundle.size → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → HasCompactSupport u →
      ∫ z, ∑ a, u z a * w j z a ∂T.density = -propagator Φ₀ (pairKernel u g) := fun j u hu huc => by
    have ht : IsTestKernel (pairKernel u g : Kernel T.bundle 2) :=
      isTestKernel_pairKernel hu huc hg hgc
    have e := ((hP j).2 _ ht).trans (kernelIntegral_pairKernel_kernelOperator hμ (hP j).1 u hg hgc)
    rw [hpair j u hu huc] at e
    simp only [w, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [integral_sub (integrable_sum_mul hu.continuous huc
      (contMDiff_kernelOperator hμ (hP j).1 hg hgc).continuous)
      (integrable_sum_mul hu.continuous huc (hv.1 j).continuous)]
    linarith
  have hconst : ∀ j, w j = w 0 := fun j => eq_of_forall_test_integral_eq hμ (hw j) (hw 0)
    fun u hu huc => (hval j u hu huc).trans (hval 0 u hu huc).symm
  refine ⟨w 0, ?_⟩
  have hsum := hv.add (tendstoSmoothly_const (hw 0))
  have e : (fun j x => v j x + w 0 x) = fun j => kernelOperator T.density (P j) g :=
    funext fun j => funext fun x => by rw [← hconst j]; simp [w]
  rw [e] at hsum
  simpa using hsum

omit [SecondCountableTopology M] in
/-- **The operators of the regularised kernels converge to the inverse pairing.** -/
theorem PropagatorsTendToZero.tendstoSmoothly_kernelOperator_regularised
    (h : PropagatorsTendToZero Φ)
    (hK : ∀ j, IsRegularisedKernel (Φ j) (K j))
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ g) (hgc : HasCompactSupport g) :
    TendstoSmoothly (𝓡 n) (fun j => kernelOperator T.density (K j) g)
      fun z a => ∑ b, T.coevaluation z a b * g z b := by
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  have hQ := T.isEllipticComplex.isFieldOperator
  obtain ⟨r, hr⟩ := hQ.isDiffOp
  obtain ⟨htr, hB, -⟩ := hr.transpose_spec hμ
  set B := BVTheory.transpose T.density T.differential
  have hBgs := hB.contMDiff_apply g hg
  have hBgc : HasCompactSupport (B g) :=
    hgc.of_isClosed_subset (isClosed_tsupport _) (hB.tsupport_apply_subset hg)
  obtain ⟨v, hv, hpair⟩ := h.exists_field hg hgc
  obtain ⟨v', hv', hpair'⟩ := h.exists_field hBgs hBgc
  let c : M → Fin T.bundle.size → ℝ := fun z a => ∑ b, T.coevaluation z a b * g z b
  let S : (Fin T.bundle.size → ℝ) →L[ℝ] Fin T.bundle.size → ℝ :=
    ContinuousLinearMap.pi fun a => (-1 : ℝ) ^ T.bundle.degree a • ContinuousLinearMap.proj a
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ c := contMDiff_pi_space.2 fun a =>
    contMDiff_finsetSum fun b _ => (T.contMDiff_coevaluation a b).mul (contMDiff_pi_space.1 hg b)
  have hlim := ((tendstoSmoothly_const hc).add ((hv.diffOp_apply hr).const_smul (-1))).add
    ((hv'.clm_comp S).const_smul (-1))
  have e : ∀ j, kernelOperator T.density (K j) g =
      fun z => c z + (-1 : ℝ) • T.differential (v j) z + (-1 : ℝ) • S (v' j z) := by
    intro j
    refine eq_of_forall_test_integral_eq hμ (contMDiff_kernelOperator hμ (hK j).1 hg hgc)
      (hlim.1 j) fun u hu huc => ?_
    let u' : M → Fin T.bundle.size → ℝ := fun y a => (-1 : ℝ) ^ T.bundle.degree a * u y a
    have hu' : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u' :=
      contMDiff_pi_space.2 fun a => contMDiff_const.mul (contMDiff_pi_space.1 hu a)
    have hu'c : HasCompactSupport u' :=
      huc.mono fun y hy h0 => hy (funext fun a => by simp [u', h0])
    rw [← kernelIntegral_pairKernel_kernelOperator hμ (hK j).1 u hg hgc,
      ← (hK j).2 _ (isTestKernel_pairKernel hu huc hg hgc), Fin.sum_univ_two,
      applyAt_zero_pairKernel hB 1 hu, applyAt_one_pairKernel hB u hg,
      hpair j _ (hB.contMDiff_apply u hu)
        (huc.of_isClosed_subset (isClosed_tsupport _) (hB.tsupport_apply_subset hu)),
      hpair' j u' hu' hu'c]
    have hQv : ∫ x, ∑ a, B u x a * v j x a ∂T.density =
        ∫ x, ∑ a, u x a * T.differential (v j) x a ∂T.density := by
      simpa [mul_comm] using (htr.integral_eq hr (hv.1 j) hu huc).symm
    have hdiag : diagonalIntegral T.density T.coevaluation (pairKernel u g) =
        ∫ x, ∑ a, u x a * c x a ∂T.density := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [c, pairKernel, Finset.mul_sum, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hS : ∫ x, ∑ a, u' x a * v' j x a ∂T.density =
        ∫ x, ∑ a, u x a * S (v' j x) a ∂T.density := by
      refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => ?_)
      simp [S, u']
      ring
    rw [hQv, hdiag, hS]
    have hsplit : ∀ x, ∑ a, u x a *
        (c x + (-1 : ℝ) • T.differential (v j) x + (-1 : ℝ) • S (v' j x)) a =
          ∑ a, u x a * c x a -
            (∑ a, u x a * T.differential (v j) x a + ∑ a, u x a * S (v' j x) a) := fun x => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp; ring
    simp only [hsplit]
    have i1 := integrable_sum_mul (μ := T.density) hu.continuous huc hc.continuous
    have i2 := integrable_sum_mul (μ := T.density) hu.continuous huc
      (hr.contMDiff_apply _ (hv.1 j)).continuous
    have hSv : Continuous fun x => S (v' j x) := S.continuous.comp (hv'.1 j).continuous
    have i3 := integrable_sum_mul (μ := T.density) hu.continuous huc hSv
    rw [← integral_add i2 i3]
    exact (integral_sub i1 (i2.add i3)).symm
  have he0 : (fun z => c z + (-1 : ℝ) • T.differential 0 z +
      (-1 : ℝ) • S ((0 : M → Fin T.bundle.size → ℝ) z)) = c := by
    funext z
    simp [hr.map_zero]
  rw [funext fun j => e j]
  convert hlim using 1
  exact he0.symm

omit [SecondCountableTopology M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- **One proper closed set holds the diagonal and all the supports.** -/
theorem TendsToZero.exists_proper_support [LocallyCompactSpace M] (h : TendsToZero Φ)
    (Φ₀ : Parametrix G) :
    ∃ S : Set (Fin 2 → M), IsClosed S ∧
      (∀ (p : Fin 2) (C : Set M), IsCompact C → IsCompact (S ∩ {x | x p ∈ C})) ∧
      {x | x 0 = x 1} ⊆ S ∧ distSupport Φ₀.1 ⊆ S ∧ ∀ j, distSupport (Φ j).1 ⊆ S := by
  let A : Set (Fin 2 → M) := {x | x 0 = x 1} ∪ distSupport Φ₀.1 ∪ ⋃ j, distSupport (Φ j).1
  refine ⟨closure A, isClosed_closure, fun p C hC => ?_,
    (subset_union_left.trans subset_union_left).trans subset_closure,
    (subset_union_right.trans subset_union_left).trans subset_closure,
    fun j => ((subset_iUnion (fun j => distSupport (Φ j).1) j).trans subset_union_right).trans
      subset_closure⟩
  obtain ⟨C', hC', hCC'⟩ := exists_compact_superset hC
  obtain ⟨L, hL, hC'L⟩ := exists_compact_superset hC'
  have hW : IsDiagonalNhd {x : Fin 2 → M | ∀ q, x q ∈ C' → ∀ i, x i ∈ interior L} :=
    ⟨isOpen_setOf_confined hC'.isClosed isOpen_interior, fun x _ hx _ => hC'L hx⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((h _ C' hW hC').and (eventually_ge_atTop 0))
  -- in the end the supports over the compact set lie in a compact square
  have htail : ∀ j, J ≤ j → distSupport (Φ j).1 ∩ {x | x p ∈ C'} ⊆ univ.pi fun _ => L := by
    rintro j hj x ⟨hxs, hxp⟩
    have hsw : x ∘ Equiv.swap (0 : Fin 2) 1 ∈ distSupport (Φ j).1 :=
      (Φ j).2.isSymmetric.comp_mem_distSupport _ hxs
    fin_cases p
    · exact fun i _ => interior_subset ((hJ j hj).1 ⟨hxs, hxp⟩ 0 hxp i)
    · intro i _
      have h0 : (x ∘ Equiv.swap (0 : Fin 2) 1) 0 ∈ C' := hxp
      have hh := interior_subset ((hJ j hj).1 ⟨hsw, h0⟩ 0 h0 (Equiv.swap (0 : Fin 2) 1 i))
      simpa using hh
  have hdiag : IsCompact ({x : Fin 2 → M | x 0 = x 1} ∩ {x | x p ∈ C'}) :=
    (hC'.image (continuous_pi fun _ => continuous_id (X := M))).of_isClosed_subset
      ((isClosed_eq (continuous_apply 0) (continuous_apply 1)).inter
        (hC'.isClosed.preimage (continuous_apply p)))
      fun x ⟨hx, hxp⟩ => ⟨x p, hxp, funext fun i => by fin_cases p <;> fin_cases i <;> simp_all⟩
  have hD : IsCompact (((({x : Fin 2 → M | x 0 = x 1} ∪ distSupport Φ₀.1) ∩ {x | x p ∈ C'}) ∪
      ⋃ j ∈ Finset.range J, distSupport (Φ j).1 ∩ {x | x p ∈ C'}) ∪ univ.pi fun _ => L) :=
    ((union_inter_distrib_right _ _ _ ▸ hdiag.union (Φ₀.2.hasProperSupport p C' hC')).union
      ((Finset.range J).isCompact_biUnion fun j _ => (Φ j).2.hasProperSupport p C' hC')).union
      (isCompact_univ_pi fun _ => hL)
  refine hD.of_isClosed_subset (isClosed_closure.inter (hC.isClosed.preimage (continuous_apply p)))
    fun x ⟨hxA, hxp⟩ => hD.isClosed.closure_subset ?_
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨y, ⟨hyN, hyC⟩, hyA⟩ := mem_closure_iff_nhds.1 hxA
    (N ∩ {y | y p ∈ interior C'})
    (inter_mem hN ((isOpen_interior.preimage (continuous_apply p)).mem_nhds (hCC' hxp)))
  refine ⟨y, hyN, ?_⟩
  rcases hyA with hy | hy
  · exact .inl (.inl ⟨hy, interior_subset (s := C') hyC⟩)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rcases lt_or_ge j J with hlt | hle
    · exact .inl (.inr (mem_iUnion₂.2
        ⟨j, Finset.mem_range.2 hlt, hj, interior_subset (s := C') hyC⟩))
    · exact .inr (htail j hle ⟨hj, interior_subset (s := C') hyC⟩)

end Parametrices

end BVTheory
