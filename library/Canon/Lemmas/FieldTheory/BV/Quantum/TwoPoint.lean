/-
Two point kernels on a manifold: integrals, transposes in one place, transposition of the places.
-/
import Canon.FieldTheory.BV.Parametrix
import Canon.Lemmas.FieldTheory.BV.DiffOp.Field
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Density
import Canon.Lemmas.FieldTheory.BV.Koszul
import Canon.Lemmas.FieldTheory.BV.Quantum.TestFunctional
import Canon.Lemmas.FieldTheory.BV.Transpose
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two point kernels

For a smooth positive density the functional of a smooth kernel on pairs of points is an integral
over `M × M`, so it determines the kernel, also on an open set.  In it an operator in one place
moves to the test kernel as its transpose, the transposition of the two places exchanges an
operator in the one and in the other, and an operator of degree `d` shifts the degree by `d`.

## Main results

* `BVTheory.eqOn_of_kernelIntegral_eq`: kernels are determined by their functionals.
* `BVTheory.IsTranspose.integral_eq`: the transpose against a map with any support.
* `BVTheory.IsTranspose.kernelIntegral_applyAt`: the transpose in one place.
* `BVTheory.reindex_swap_applyAt`: the transposition of the places.
* `BVTheory.kernelIntegral_reindex`, `BVTheory.kernelIntegral_projectKernel`: symmetries.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {d : ℤ} {A B : FieldOp E}

/-- A sum over words of two letters. -/
theorem sum_word_two {X : Type*} [AddCommMonoid X] {N : ℕ} (f : (Fin 2 → Fin N) → X) :
    ∑ α, f α = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv (Fin N)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The pair of two points depends continuously on them. -/
theorem continuous_pair : Continuous fun p : M × M => ![p.1, p.2] :=
  continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

/-- An operator of degree `d` takes maps equal in the degree of a component minus `d` to maps
equal in that component. -/
theorem IsFieldOperator.apply_congr_degree (hA : IsFieldOperator d A) {u v : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) (a : Fin E.size)
    (h : ∀ y c, E.degree c + d = E.degree a → u y c = v y c) (x : M) :
    A u x a = A v x a := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  have hv' : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ ((-1 : ℝ) • v) :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul hv
  have h0 := hA.apply_eq_zero (u + (-1 : ℝ) • v) (hu.add hv') a x fun y c hc => by
    simp [h y c hc]
  rw [hr.map_add _ _ hu hv', hr.map_smul _ _ hv] at h0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  linarith

/-- The Koszul sign of the transposition of two letters. -/
theorem koszulSign_swap_two (α : Fin 2 → Fin E.size) :
    koszulSign (Equiv.swap (0 : Fin 2) 1) α = (-1 : ℝ) ^ (E.degree (α 0) * E.degree (α 1)) := by
  simp [koszulSign, Fin.prod_univ_two, mul_comm]

/-- The transposition of two places, written out. -/
theorem reindex_swap_apply (s : Kernel E 2) (x : Fin 2 → M) (α : Fin 2 → Fin E.size) :
    reindex (Equiv.swap (0 : Fin 2) 1) s x α =
      (-1 : ℝ) ^ (E.degree (α 0) * E.degree (α 1)) * s ![x 1, x 0] ![α 1, α 0] := by
  rw [reindex, koszulSign_swap_two]
  congr 2
  · funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp

/-- The transposition of two places is an involution. -/
theorem reindex_swap_reindex_swap (s : Kernel E 2) :
    reindex (Equiv.swap (0 : Fin 2) 1) (reindex (Equiv.swap (0 : Fin 2) 1) s) = s := by
  funext x α
  rw [reindex_swap_apply, reindex_swap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc]
  rw [mul_comm (E.degree (α 1)), ← mul_zpow]
  simp only [mul_neg, mul_one, neg_neg, one_zpow, one_mul]
  congr 1 <;> (funext i; fin_cases i <;> simp)

variable [MeasurableSpace M] {μ : Measure M}

/-- The projection moves to the test kernel. -/
theorem kernelIntegral_projectKernel (K t : Kernel E 2) :
    kernelIntegral μ (E.projectKernel K) t = kernelIntegral μ K (E.projectKernel t) := by
  refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
  simp only [FieldBundle.projectKernel, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_congr rfl fun i _ =>
    show E.proj (![x, y] i) (β i) (α i) = E.proj (![x, y] i) (α i) (β i) from
      congrFun (congrFun (E.proj_transpose _) (α i)) (β i)]
  ring

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

omit [MeasurableSpace M] in
/-- A compact set has a cut-off function with compact support. -/
theorem exists_cutoff_eq_one_nhds {C : Set M} (hC : IsCompact C) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧ ∀ x ∈ C, χ =ᶠ[𝓝 x] 1 := by
  have hι : ContMDiff (𝓡 n) (powModel n 1) ∞ fun (x : M) (_ : Fin 1) => x :=
    contMDiff_pow_iff.2 fun _ => contMDiff_id
  obtain ⟨φ, hφ, hφc, -, h1⟩ := exists_pow_cutoff (n := n) (hC.image hι.continuous) isOpen_univ
    (subset_univ _)
  exact ⟨fun x => φ fun _ => x, hφ.comp hι,
    HasCompactSupport.intro (hφc.image (continuous_apply 0)) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩,
    fun x hx => (hι.continuous.tendsto x).eventually (h1 _ ⟨x, hx, rfl⟩)⟩

omit [MeasurableSpace M] in
/-- An operator in one place does not enlarge the support. -/
theorem IsFieldOperator.tsupport_applyAt (hA : IsFieldOperator d A) (d' : ℤ) {k : ℕ} (i : Fin k)
    {s : Kernel E k} (hs : IsSmoothKernel s) : tsupport (applyAt d' A i s) ⊆ tsupport s := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport s)
  by_contra h
  have h0 : applyAt d' A i (0 : Kernel E k) = 0 := by
    simpa using hA.applyAt_smul d' i 0 hs
  refine hx ?_
  rw [(hA.applyAt_congr_nhds d' i hs isSmoothKernel_zero
    (notMem_tsupport_iff_eventuallyEq.1 h)).eq_of_nhds, h0]
  rfl

omit [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **The transposition of the places exchanges the operators in them.** -/
theorem reindex_swap_applyAt (hA : IsFieldOperator d A) {d' : ℤ}
    (hd : ∀ p : ℤ, (-1 : ℝ) ^ (d' * p) = (-1 : ℝ) ^ (d * p)) {s : Kernel E 2}
    (hs : IsSmoothKernel s) :
    reindex (Equiv.swap (0 : Fin 2) 1) (applyAt d' A 0 s) =
      applyAt d' A 1 (reindex (Equiv.swap (0 : Fin 2) 1) s) := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  funext x α
  rw [reindex_swap_apply, applyAt_eq, applyAt_eq]
  have hl : Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ := by decide
  have hr1 : Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} := by decide
  rw [hl, hr1, Finset.sum_empty, Finset.sum_singleton, mul_zero, zpow_zero, one_mul]
  set w : M → Fin E.size → ℝ := slotField 0 ![x 1, x 0] ![α 1, α 0] s
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ w := hs.contMDiff_slotField _ _ _
  set σ : ℝ := (-1 : ℝ) ^ (E.degree (α 0) * (E.degree (α 1) - d))
  have hσw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (σ • w) :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := σ)).smul hw
  rw [hA.apply_congr_degree
    ((hs.reindex (Equiv.swap (0 : Fin 2) 1)).contMDiff_slotField 1 x α) hσw (α 1)
    (fun y c hc => ?_) (x 1), hr.map_smul σ _ hw]
  · show _ = (-1 : ℝ) ^ (d' * E.degree (α 0)) * (σ * A w (x 1) (α 1))
    rw [hd, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    simp only [Matrix.cons_val_zero]
    congr 2
    ring
  · show reindex (Equiv.swap (0 : Fin 2) 1) s (update x 1 y) (update α 1 c) = σ * w y c
    rw [reindex_swap_apply]
    have e : E.degree c = E.degree (α 1) - d := by linarith
    simp only [update_self, ne_eq, zero_ne_one, not_false_eq_true, update_of_ne, e, σ, w,
      slotField]
    congr 2 <;> (funext i; fin_cases i <;> simp)

/-- The transpose moves against a smooth map with any support. -/
theorem IsTranspose.integral_eq {r : ℕ} (hB : IsTranspose μ A B)
    (hA : IsDiffOpOfOrder (𝓡 n) r A) {u v : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) (hvc : HasCompactSupport v) :
    ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * B v x a ∂μ := by
  obtain ⟨⟨r', hr'⟩, hpair⟩ := hB
  obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff_eq_one_nhds (n := n) hvc
  have hu' : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun x => χ x • u x := hχ.smul hu
  have hu'c : HasCompactSupport fun x => χ x • u x := hχc.smul_right
  have heq : ∀ x ∈ tsupport v, (fun x => χ x • u x) =ᶠ[𝓝 x] u := fun x hx =>
    (h1 x hx).mono fun y hy => by simp [hy]
  have h := hpair _ v hu' hu'c hv hvc
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
    (h.trans (integral_congr_ae (.of_forall fun x => ?_)))
  · by_cases hx : x ∈ tsupport v
    · simp only [hA.apply_congr_nhds hu' hu (heq x hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · by_cases hx : x ∈ tsupport v
    · simp [(h1 x hx).eq_of_nhds]
    · simp [hr'.apply_eq_zero_of_eventuallyEq hv (notMem_tsupport_iff_eventuallyEq.1 hx)]

variable [BorelSpace M]

/-- A continuous function with compact support is integrable in each point. -/
theorem integrable_pair_section [IsFiniteMeasureOnCompacts μ] {g : (Fin 2 → M) → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (x : M) :
    Integrable (fun y => g ![x, y]) μ := by
  refine (hg.comp (continuous_pair.comp
    ((continuous_const (y := x)).prodMk continuous_id))).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (hgc.image (continuous_apply (1 : Fin 2))) fun y hy => ?_)
  exact image_eq_zero_of_notMem_tsupport (f := g) fun h => hy ⟨![x, y], h, rfl⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The integrand of the functional of a two point kernel is continuous with compact support. -/
theorem continuous_hasCompactSupport_integrand {K t : Kernel E 2} (hK : IsSmoothKernel K)
    (ht : IsTestKernel t) :
    Continuous (fun x => ∑ α, K x α * t x α) ∧
      HasCompactSupport fun x => ∑ α, K x α * t x α := by
  refine ⟨?_, ht.2.mono fun x hx h => hx (by simp [h])⟩
  exact continuous_finsetSum _ fun α _ =>
    ((continuous_apply α).comp hK.continuous).mul ((continuous_apply α).comp ht.1.continuous)

variable [SecondCountableTopology M] (hμ : IsSmoothPositiveDensity n μ)
include hμ

omit [IsManifold (𝓡 n) ∞ M] in
/-- A continuous function with compact support on pairs is integrable, and its iterated integrals
are its integral. -/
theorem integrable_pair {g : (Fin 2 → M) → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun p : M × M => g ![p.1, p.2]) (μ.prod μ) ∧
      ∫ p : M × M, g ![p.1, p.2] ∂(μ.prod μ) = ∫ x, ∫ y, g ![x, y] ∂μ ∂μ := by
  have := hμ.isLocallyFiniteMeasure
  have h : Integrable (fun p : M × M => g ![p.1, p.2]) (μ.prod μ) :=
    (hg.comp continuous_pair).integrable_of_hasCompactSupport (HasCompactSupport.intro
      ((hgc.image (continuous_apply (0 : Fin 2))).prod (hgc.image (continuous_apply (1 : Fin 2))))
      fun p hp => image_eq_zero_of_notMem_tsupport (f := g) fun hm => hp
        ⟨⟨![p.1, p.2], hm, rfl⟩, ⟨![p.1, p.2], hm, rfl⟩⟩)
  exact ⟨h, integral_prod _ h⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- The order of the two integrals of a continuous function with compact support. -/
theorem integral_pair_swap {g : (Fin 2 → M) → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    ∫ x, ∫ y, g ![x, y] ∂μ ∂μ = ∫ y, ∫ x, g ![x, y] ∂μ ∂μ := by
  have := hμ.isLocallyFiniteMeasure
  exact integral_integral_swap (integrable_pair hμ hg hgc).1

omit [IsManifold (𝓡 n) ∞ M] in
/-- The functional of a smooth kernel is an integral over the pairs. -/
theorem kernelIntegral_eq_integral_prod {K t : Kernel E 2} (hK : IsSmoothKernel K)
    (ht : IsTestKernel t) :
    Integrable (fun p : M × M => ∑ α, K ![p.1, p.2] α * t ![p.1, p.2] α) (μ.prod μ) ∧
      kernelIntegral μ K t = ∫ p : M × M, ∑ α, K ![p.1, p.2] α * t ![p.1, p.2] α ∂(μ.prod μ) := by
  obtain ⟨hc, hcc⟩ := continuous_hasCompactSupport_integrand hK ht
  exact ⟨(integrable_pair hμ hc hcc).1, (integrable_pair hμ hc hcc).2.symm⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- The functional of a smooth kernel is additive. -/
theorem kernelIntegral_add_left {K K' t : Kernel E 2} (hK : IsSmoothKernel K)
    (hK' : IsSmoothKernel K') (ht : IsTestKernel t) :
    kernelIntegral μ (K + K') t = kernelIntegral μ K t + kernelIntegral μ K' t := by
  obtain ⟨h1, e1⟩ := kernelIntegral_eq_integral_prod hμ hK ht
  obtain ⟨h2, e2⟩ := kernelIntegral_eq_integral_prod hμ hK' ht
  rw [(kernelIntegral_eq_integral_prod hμ (hK.add hK') ht).2, e1, e2, ← integral_add h1 h2]
  exact integral_congr_ae (.of_forall fun p => by simp [add_mul, Finset.sum_add_distrib])

omit [IsManifold (𝓡 n) ∞ M] in
/-- The functional of a smooth kernel is additive in the test kernel. -/
theorem kernelIntegral_add_right {K t t' : Kernel E 2} (hK : IsSmoothKernel K)
    (ht : IsTestKernel t) (ht' : IsTestKernel t') :
    kernelIntegral μ K (t + t') = kernelIntegral μ K t + kernelIntegral μ K t' := by
  obtain ⟨h1, e1⟩ := kernelIntegral_eq_integral_prod hμ hK ht
  obtain ⟨h2, e2⟩ := kernelIntegral_eq_integral_prod hμ hK ht'
  rw [(kernelIntegral_eq_integral_prod hμ hK (ht.add ht')).2, e1, e2, ← integral_add h1 h2]
  exact integral_congr_ae (.of_forall fun p => by simp [mul_add, Finset.sum_add_distrib])

omit hμ [SecondCountableTopology M] [BorelSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The functional of a kernel commutes with scalars. -/
theorem kernelIntegral_smul_left (c : ℝ) (K t : Kernel E 2) :
    kernelIntegral μ (c • K) t = c * kernelIntegral μ K t := by
  simp only [kernelIntegral, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    integral_const_mul]

omit hμ [SecondCountableTopology M] [BorelSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The functional of a kernel commutes with scalars in the test kernel. -/
theorem kernelIntegral_smul_right (c : ℝ) (K t : Kernel E 2) :
    kernelIntegral μ K (c • t) = c * kernelIntegral μ K t := by
  simp only [kernelIntegral, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
    integral_const_mul]

/-- **A smooth kernel is determined on an open by its functional on the tests supported there.** -/
theorem eqOn_of_kernelIntegral_eq {K K' : Kernel E 2} (hK : IsSmoothKernel K)
    (hK' : IsSmoothKernel K') {W : Set (Fin 2 → M)} (hW : IsOpen W)
    (h : ∀ t, IsTestKernel t → tsupport t ⊆ W →
      kernelIntegral μ K t = kernelIntegral μ K' t) : EqOn K K' W := by
  have := hμ.isLocallyFiniteMeasure
  have := hμ.isOpenPosMeasure
  intro x hx
  obtain ⟨χ, hχ, hχc, hχW, h1⟩ := exists_pow_cutoff (n := n) isCompact_singleton hW
    (singleton_subset_iff.2 hx)
  have hneg : IsSmoothKernel ((-1 : ℝ) • K') := hK'.const_smul _
  obtain ⟨D, hD⟩ : ∃ D : Kernel E 2, D = K + (-1 : ℝ) • K' := ⟨_, rfl⟩
  have hDs : IsSmoothKernel D := hD ▸ hK.add hneg
  obtain ⟨t, htdef⟩ : ∃ t : Kernel E 2, t = fun y => (χ y * χ y) • D y := ⟨_, rfl⟩
  have hts : tsupport t ⊆ tsupport χ := closure_mono fun y hy h0 => hy (by simp [htdef, h0])
  have ht : IsTestKernel t := ⟨htdef ▸ hDs.mul_fun (hχ.mul hχ),
    hχc.of_isClosed_subset (isClosed_tsupport _) hts⟩
  obtain ⟨hi, he⟩ := kernelIntegral_eq_integral_prod hμ hDs ht
  let F : M × M → ℝ := fun p => ∑ α, (χ ![p.1, p.2] * D ![p.1, p.2] α) ^ 2
  have hF : ∀ p : M × M, ∑ α, D ![p.1, p.2] α * t ![p.1, p.2] α = F p := fun p =>
    Finset.sum_congr rfl fun α _ => by simp only [htdef, Pi.smul_apply, smul_eq_mul]; ring
  simp only [hF] at hi he
  have hz : ∫ p, F p ∂(μ.prod μ) = 0 := by
    rw [← he, hD, kernelIntegral_add_left hμ hK hneg ht, kernelIntegral_smul_left,
      h _ ht (hts.trans hχW), neg_one_mul, add_neg_cancel]
  have hfc : Continuous F := continuous_finsetSum _ fun α _ =>
    ((hχ.continuous.comp continuous_pair).mul
      (((continuous_apply α).comp hDs.continuous).comp continuous_pair)).pow 2
  have hae := (integral_eq_zero_iff_of_nonneg (f := F)
    (fun p => Finset.sum_nonneg fun α _ => sq_nonneg _) hi).1 hz
  have hall : F (x 0, x 1) = 0 :=
    congrFun (Measure.eq_of_ae_eq hae hfc continuous_zero) (x 0, x 1)
  have hx2 : ![x 0, x 1] = x := funext fun i => by fin_cases i <;> rfl
  funext α
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun β _ => sq_nonneg _).1 hall α (Finset.mem_univ α)
  rw [hx2, show χ x = 1 from (h1 x rfl).eq_of_nhds, one_mul, sq_eq_zero_iff, hD] at h2
  simpa [sub_eq_zero, ← sub_eq_add_neg] using h2

/-- **A smooth kernel is determined by its functional.** -/
theorem eq_of_kernelIntegral_eq {K K' : Kernel E 2} (hK : IsSmoothKernel K)
    (hK' : IsSmoothKernel K')
    (h : ∀ t, IsTestKernel t → kernelIntegral μ K t = kernelIntegral μ K' t) : K = K' :=
  funext fun _ => eqOn_of_kernelIntegral_eq hμ hK hK' isOpen_univ (fun t ht _ => h t ht) trivial

/-- **An operator in one place moves to the test kernel as its transpose.** -/
theorem IsTranspose.kernelIntegral_applyAt {e : ℤ} (hB : IsTranspose μ A B)
    (hA : IsFieldOperator d A) (hBf : IsFieldOperator e B) (d' : ℤ) (i : Fin 2)
    {K t : Kernel E 2} (hK : IsSmoothKernel K) (ht : IsTestKernel t) :
    kernelIntegral μ (applyAt d' A i K) t = kernelIntegral μ K (applyAt d' B i t) := by
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨r, hr⟩ := hA.isDiffOp
  have hAK := hA.isSmoothKernel_applyAt d' i hK
  have hBt := hBf.isTestKernel_applyAt d' i ht
  have hslot : ∀ (x : Fin 2 → M) (α : Fin 2 → Fin E.size),
      HasCompactSupport (slotField i x α t) := fun x α =>
    HasCompactSupport.intro (ht.2.image (continuous_apply i)) fun y hy => funext fun c => by
      show t (update x i y) (update α i c) = 0
      rw [image_eq_zero_of_notMem_tsupport (f := t) fun h => hy ⟨_, h, update_self ..⟩]
      rfl
  -- the integrals in one place
  have hone : ∀ (x : Fin 2 → M) (α : Fin 2 → Fin E.size),
      ∫ y, ∑ c, applyAt d' A i K (update x i y) (update α i c) *
          t (update x i y) (update α i c) ∂μ =
        ∫ y, ∑ c, K (update x i y) (update α i c) *
          applyAt d' B i t (update x i y) (update α i c) ∂μ := fun x α => by
    have hsum : ∀ c : Fin E.size,
        ∑ j ∈ Finset.univ.filter (· < i), E.degree (update α i c j) =
          ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j) := fun c =>
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_lt (Finset.mem_filter.1 hj).2)]
    have hfield : ∀ (s : Kernel E 2) y c,
        slotField i (update x i y) (update α i c) s = slotField i x α s := fun s y c => by
      funext y' c'
      simp [slotField]
    simp only [applyAt_eq, hsum, hfield, update_self]
    set σ := (-1 : ℝ) ^ (d' * ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j))
    calc ∫ y, ∑ c, σ * A (slotField i x α K) y c * t (update x i y) (update α i c) ∂μ
        = σ * ∫ y, ∑ c, A (slotField i x α K) y c * slotField i x α t y c ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun y => by
            simp [slotField, Finset.mul_sum, mul_assoc])
      _ = σ * ∫ y, ∑ c, slotField i x α K y c * B (slotField i x α t) y c ∂μ := by
          rw [hB.integral_eq hr (hK.contMDiff_slotField i x α) (ht.1.contMDiff_slotField i x α)
            (hslot x α)]
      _ = _ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun y => by
            simp [slotField, Finset.mul_sum, mul_left_comm])
  have hint : ∀ (P Q : Kernel E 2), IsSmoothKernel P → IsTestKernel Q →
      ∀ (a : Fin E.size) (x : M),
        Integrable (fun y => ∑ b, P ![x, y] ![a, b] * Q ![x, y] ![a, b]) μ ∧
          Integrable (fun y => ∑ b, P ![y, x] ![b, a] * Q ![y, x] ![b, a]) μ := fun P Q hP hQ a x => by
    refine ⟨integrable_finsetSum _ fun b _ => ?_, integrable_finsetSum _ fun b _ => ?_⟩
    · exact integrable_pair_section
        (((continuous_apply ![a, b]).comp hP.continuous).mul
          ((continuous_apply ![a, b]).comp hQ.1.continuous))
        (hQ.2.mono fun y hy h => hy (by simp [h])) x
    · refine ((((continuous_apply ![b, a]).comp hP.continuous).mul
        ((continuous_apply ![b, a]).comp hQ.1.continuous)).comp
          (continuous_pair.comp (continuous_id.prodMk (continuous_const (y := x)))))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.intro
          (hQ.2.image (continuous_apply (0 : Fin 2))) fun y hy => ?_)
      simp [image_eq_zero_of_notMem_tsupport (f := Q) fun h => hy ⟨![y, x], h, rfl⟩]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · -- in the first place: exchange the integrals
    show ∫ x, ∫ y, _ ∂μ ∂μ = ∫ x, ∫ y, _ ∂μ ∂μ
    rw [integral_pair_swap hμ (continuous_hasCompactSupport_integrand hAK ht).1
        (continuous_hasCompactSupport_integrand hAK ht).2,
      integral_pair_swap hμ (continuous_hasCompactSupport_integrand hK hBt).1
        (continuous_hasCompactSupport_integrand hK hBt).2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have e2 : ∀ f : (Fin 2 → Fin E.size) → ℝ, ∑ α, f α = ∑ b, ∑ a, f ![a, b] := fun f => by
      rw [sum_word_two, Finset.sum_comm]
    simp only [e2]
    rw [integral_finsetSum _ fun b _ => (hint _ _ hAK ht b y).2,
      integral_finsetSum _ fun b _ => (hint _ _ hK hBt b y).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := hone ![y, y] ![b, b]
    have e : ∀ {X : Type u} (u v w : X), update ![u, v] (0 : Fin 2) w = ![w, v] := fun u v w => by
      funext j; fin_cases j <;> simp
    have e' : ∀ (u v w : Fin E.size), update ![u, v] (0 : Fin 2) w = ![w, v] := fun u v w => by
      funext j; fin_cases j <;> simp
    simpa only [e, e'] using h
  · show ∫ x, ∫ y, _ ∂μ ∂μ = ∫ x, ∫ y, _ ∂μ ∂μ
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [sum_word_two]
    rw [integral_finsetSum _ fun a _ => (hint _ _ hAK ht a x).1,
      integral_finsetSum _ fun a _ => (hint _ _ hK hBt a x).1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := hone ![x, x] ![a, a]
    have e : ∀ {X : Type u} (u v w : X), update ![u, v] (1 : Fin 2) w = ![u, w] := fun u v w => by
      funext j; fin_cases j <;> simp
    have e' : ∀ (u v w : Fin E.size), update ![u, v] (1 : Fin 2) w = ![u, w] := fun u v w => by
      funext j; fin_cases j <;> simp
    simpa only [e, e'] using h

omit [IsManifold (𝓡 n) ∞ M] in
/-- The transposition of the places moves to the test kernel. -/
theorem kernelIntegral_reindex {K t : Kernel E 2} (hK : IsSmoothKernel K) (ht : IsTestKernel t) :
    kernelIntegral μ (reindex (Equiv.swap (0 : Fin 2) 1) K) t =
      kernelIntegral μ K (reindex (Equiv.swap (0 : Fin 2) 1) t) := by
  have hc := continuous_hasCompactSupport_integrand (hK.reindex (Equiv.swap (0 : Fin 2) 1)) ht
  show ∫ x, ∫ y, _ ∂μ ∂μ = ∫ x, ∫ y, _ ∂μ ∂μ
  rw [integral_pair_swap hμ hc.1 hc.2]
  refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
  dsimp only
  rw [sum_word_two, sum_word_two, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [reindex_swap_apply, reindex_swap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm (E.degree a)]
  ring

end BVTheory
