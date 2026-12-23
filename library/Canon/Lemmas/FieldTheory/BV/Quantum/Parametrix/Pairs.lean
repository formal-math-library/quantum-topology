/-
Forms on two point test kernels: products, the diagonal, degrees.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Determined
import Canon.Lemmas.FieldTheory.BV.Quantum.SlotCommute
import Canon.Lemmas.FieldTheory.BV.Quantum.TwoPoint
import Canon.Lemmas.FieldTheory.BV.Slot

/-!
# Forms on two point test kernels

The integral over the diagonal is a form on test kernels, such forms stay forms when an operator
is applied in one place, and they are determined by their values on products `u ⊗ v` of test
maps.  A smooth kernel whose functional sees only the arrays with components in one total degree
has that degree.

## Main results

* `BVTheory.isTestFunctional_diagonalIntegral`: the diagonal.
* `BVTheory.IsTestFunctional.comp_applyAt`: an operator in one place.
* `BVTheory.IsTestFunctional.eq_zero_of_forall_pairKernel`: products determine forms.
* `BVTheory.apply_eq_zero_of_kernelIntegral_degree`: degrees of kernels.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {d : ℤ} {A : FieldOp E}

/-- The product of two test maps is a test kernel. -/
theorem isTestKernel_pairKernel {u v : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (huc : HasCompactSupport u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) (hvc : HasCompactSupport v) [T2Space M] :
    IsTestKernel (pairKernel u v : Kernel E 2) := by
  refine ⟨contMDiff_pi_space.2 fun α => ((contMDiff_pi_space.1 hu _).comp
    (contMDiff_pow_apply 0)).mul ((contMDiff_pi_space.1 hv _).comp (contMDiff_pow_apply 1)), ?_⟩
  refine HasCompactSupport.intro ((huc.prod hvc).image continuous_pair) fun x hx => funext fun α => ?_
  by_contra h
  refine hx ⟨(x 0, x 1), ⟨subset_tsupport _ fun h0 => h ?_, subset_tsupport _ fun h0 => h ?_⟩, ?_⟩
  · simp [pairKernel, h0]
  · simp [pairKernel, h0]
  · funext i; fin_cases i <;> rfl

/-- An operator in one place shifts the degrees in which an array vanishes. -/
theorem IsFieldOperator.applyAt_apply_eq_zero (hA : IsFieldOperator d A) (d' : ℤ) (i : Fin 2)
    {s : Kernel E 2} (hs : IsSmoothKernel s) {p : ℤ}
    (h : ∀ x α, E.wordDegree α = p → s x α = 0) (x : Fin 2 → M) (α : Fin 2 → Fin E.size)
    (hα : E.wordDegree α = p + d) : applyAt d' A i s x α = 0 := by
  rw [applyAt_eq, hA.apply_eq_zero _ (hs.contMDiff_slotField i x α) (α i) (x i) fun y c hc => ?_,
    mul_zero]
  refine h _ _ ?_
  fin_cases i <;> simp [FieldBundle.wordDegree, Fin.sum_univ_two] at hc hα ⊢ <;> omega

/-- An operator in one place agrees with one that has the same values on smooth maps. -/
theorem applyAt_congr_op {k : ℕ} {B : FieldOp E}
    (h : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A u = B u) (d' : ℤ) (i : Fin k)
    {s : Kernel E k} (hs : IsSmoothKernel s) : applyAt d' A i s = applyAt d' B i s := by
  funext x α
  rw [applyAt_eq, applyAt_eq, h _ (hs.contMDiff_slotField i x α)]

/-- An operator of any degree in the first place of a product. -/
theorem applyAt_zero_pairKernel {r : ℕ}
    (hA : IsDiffOpOfOrder (𝓡 n) r A) (p : ℤ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (v : M → Fin E.size → ℝ) :
    applyAt p A 0 (pairKernel u v : Kernel E 2) = pairKernel (A u) v := by
  funext x α
  rw [applyAt_zero_two, show (fun y c => (pairKernel u v : Kernel E 2) ![y, x 1] ![c, α 1]) =
    v (x 1) (α 1) • u from funext fun y => funext fun c => by simp [pairKernel, mul_comm],
    hA.map_smul _ _ hu]
  simp [pairKernel, mul_comm]

/-- An operator with the sign of an odd one in the second place of a product. -/
theorem applyAt_one_pairKernel {r : ℕ}
    (hA : IsDiffOpOfOrder (𝓡 n) r A) (u : M → Fin E.size → ℝ) {v : M → Fin E.size → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) :
    applyAt 1 A 1 (pairKernel u v : Kernel E 2) =
      pairKernel (fun y c => (-1 : ℝ) ^ E.degree c * u y c) (A v) := by
  funext x α
  rw [applyAt_one_two, show (fun z c => (pairKernel u v : Kernel E 2) ![x 0, z] ![α 0, c]) =
    u (x 0) (α 0) • v from funext fun y => funext fun c => by simp [pairKernel],
    hA.map_smul _ _ hv]
  simp [pairKernel, mul_assoc]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

namespace IsTestFunctional

/-- A form with an operator in one place is a form. -/
theorem comp_applyAt {H : Functional E 2} (hH : IsTestFunctional H) (hA : IsFieldOperator d A)
    (d' : ℤ) (i : Fin 2) : IsTestFunctional fun t => H (applyAt d' A i t) where
  map_add s t hs ht := by
    rw [hA.applyAt_add d' i hs.1 ht.1, hH.map_add _ _ (hA.isTestKernel_applyAt d' i hs)
      (hA.isTestKernel_applyAt d' i ht)]
  map_smul c s hs := by
    rw [hA.applyAt_smul d' i c hs.1, hH.map_smul c _ (hA.isTestKernel_applyAt d' i hs)]
  apply_projectKernel s hs := by
    rw [hA.projectKernel_applyAt d' i hs.1,
      hH.apply_projectKernel _ (hA.isTestKernel_applyAt d' i hs)]
  contDiff_family m σ hσ hloc := hH.contDiff_family m _ (hA.contMDiff_applyAt_family d' i hσ)
    fun t₀ =>
      let ⟨V, hV, C, hC, h⟩ := hloc t₀
      ⟨V, hV, C, hC, fun t ht => (hA.tsupport_applyAt d' i
        (hσ.comp (contMDiff_const.prodMk contMDiff_id) : IsSmoothKernel (σ t))).trans (h t ht)⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The sum of two forms is a form. -/
theorem add {H H' : Functional E 2} (hH : IsTestFunctional H) (hH' : IsTestFunctional H') :
    IsTestFunctional (H + H') where
  map_add s t hs ht := by
    simp only [Pi.add_apply, hH.map_add s t hs ht, hH'.map_add s t hs ht]; ring
  map_smul c s hs := by
    simp only [Pi.add_apply, hH.map_smul c s hs, hH'.map_smul c s hs]; ring
  apply_projectKernel s hs := by
    simp only [Pi.add_apply, hH.apply_projectKernel s hs, hH'.apply_projectKernel s hs]
  contDiff_family m σ hσ hloc :=
    (hH.contDiff_family m σ hσ hloc).add (hH'.contDiff_family m σ hσ hloc)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A multiple of a form is a form. -/
theorem const_smul {H : Functional E 2} (hH : IsTestFunctional H) (r : ℝ) :
    IsTestFunctional (r • H) where
  map_add s t hs ht := by simp only [Pi.smul_apply, hH.map_add s t hs ht, smul_eq_mul]; ring
  map_smul c s hs := by simp only [Pi.smul_apply, hH.map_smul c s hs, smul_eq_mul]; ring
  apply_projectKernel s hs := by simp only [Pi.smul_apply, hH.apply_projectKernel s hs]
  contDiff_family m σ hσ hloc := contDiff_const.mul (hH.contDiff_family m σ hσ hloc)

/-- **A form that vanishes on products of test maps vanishes on test kernels.** -/
theorem eq_zero_of_forall_pairKernel {H : Functional E 2} (hH : IsTestFunctional H)
    (h : ∀ u v : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      HasCompactSupport u → ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → HasCompactSupport v →
        H (pairKernel u v) = 0)
    {t : Kernel E 2} (ht : IsTestKernel t) : H t = 0 := by
  classical
  obtain ⟨C, hC, htC⟩ : ∃ C : Set M, IsCompact C ∧ ∀ x ∈ tsupport t, ∀ i, x i ∈ C :=
    ⟨⋃ i, (fun x => x i) '' tsupport t,
      isCompact_iUnion fun i => ht.2.image (continuous_apply i),
      fun x hx i => mem_iUnion.2 ⟨i, x, hx, rfl⟩⟩
  obtain ⟨θ, hθ, hθc, h1⟩ := exists_cutoff_eq_one_nhds (n := n) hC
  let χ : (Fin 2 → M) → ℝ := fun x => θ (x 0) * θ (x 1)
  have hχ : ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ χ :=
    (hθ.comp (contMDiff_pow_apply 0)).mul (hθ.comp (contMDiff_pow_apply 1))
  have hχc : IsCompact (tsupport χ) := by
    refine (hθc.prod hθc).image continuous_pair |>.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => ⟨(x 0, x 1),
        ⟨subset_tsupport _ (left_ne_zero_of_mul hx), subset_tsupport _ (right_ne_zero_of_mul hx)⟩,
        funext fun i => by fin_cases i <;> rfl⟩) ?_)
    exact ((hθc.prod hθc).image continuous_pair).isClosed
  have hts : ∀ {s : Kernel E 2}, IsSmoothKernel s → IsTestKernel (χ • s : Kernel E 2) := fun hs =>
    hs.isTestKernel_mul_fun hχ hχc
  have hzero : H (χ • t : Kernel E 2) = 0 := by
    refine eq_zero_of_forall_firstTensor (k := 1)
      (Δ := fun s => H (χ • s : Kernel E 2)) hθc (fun s s' hs hs' => ?_) (fun a s hs => ?_)
      (fun φ hφ hφ1 s hs => ?_) (fun m σ hσ => ?_) (fun f c w hf hfc hw => ?_) (s := t) ht.1
    · rw [smul_add, hH.map_add _ _ (hts hs) (hts hs')]
    · rw [show (χ • a • s : Kernel E 2) = a • (χ • s : Kernel E 2) from smul_comm χ a s,
        hH.map_smul a _ (hts hs)]
    · congr 1
      funext x α
      by_cases hx : χ x = 0
      · simp [hx]
      · have hmem : x ∈ univ.pi fun _ : Fin 2 => tsupport θ := fun i _ => by
          fin_cases i
          · exact subset_tsupport _ (left_ne_zero_of_mul hx)
          · exact subset_tsupport _ (right_ne_zero_of_mul hx)
        simp [show φ x = 1 from (hφ1 x hmem).eq_of_nhds]
    · exact hH.contDiff_family m (fun t => χ • σ t) (contMDiff_pi_space.2 fun α =>
        (hχ.comp contMDiff_snd).mul (contMDiff_pi_space.1 hσ α))
        fun t₀ => ⟨univ, univ_mem, _, hχc, fun t _ => tsupport_smul_subset_left χ (σ t)⟩
    · let u : M → Fin E.size → ℝ := fun x a => if a = c then θ x * f x else 0
      let v : M → Fin E.size → ℝ := fun y b => θ y * w (fun _ => y) fun _ => b
      have e : (χ • firstTensor f c w : Kernel E 2) = pairKernel u v := by
        funext x α
        have ex : x ∘ Fin.natAdd 1 = fun _ : Fin 1 => x 1 :=
          funext fun i => by rw [Subsingleton.elim i 0]; rfl
        have ea : α ∘ Fin.natAdd 1 = fun _ : Fin 1 => α 1 :=
          funext fun i => by rw [Subsingleton.elim i 0]; rfl
        show χ x * firstTensor f c w x α = u (x 0) (α 0) * v (x 1) (α 1)
        simp only [firstTensor, u, v, χ, ex, ea, show Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) from rfl]
        split_ifs <;> ring
      rw [e]
      refine h u v (contMDiff_pi_space.2 fun a => ?_) (hθc.mono fun x hx h0 => hx (funext fun a => ?_))
        (contMDiff_pi_space.2 fun b => hθ.mul ((contMDiff_pi_space.1 hw.1 _).comp
          (contMDiff_pow_iff.2 fun _ => contMDiff_id)))
        (hθc.mono fun x hx h0 => hx (funext fun b => by simp [v, h0]))
      · by_cases ha : a = c
        · simp only [u, if_pos ha]
          exact hθ.mul hf
        · simp only [u, if_neg ha]
          exact contMDiff_const
      · simp [u, h0]
  rw [← hzero]
  refine hH.apply_congr ht (hts ht.1) fun x _ => ?_
  by_cases hx : x ∈ tsupport t
  · filter_upwards [(continuous_apply (0 : Fin 2)).continuousAt.eventually (h1 _ (htC x hx 0)),
      (continuous_apply (1 : Fin 2)).continuousAt.eventually (h1 _ (htC x hx 1))] with y h0 h1'
    funext α
    simp [χ, h0, h1']
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp [hy]

end IsTestFunctional

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The integral over the diagonal is a form on test kernels.** -/
theorem isTestFunctional_diagonalIntegral (hμ : IsSmoothPositiveDensity n μ)
    {c : M → Matrix (Fin E.size) (Fin E.size) ℝ}
    (hc : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => c x a b)
    (hcP : ∀ x, E.proj x * c x * E.proj x = c x) :
    IsTestFunctional (diagonalIntegral μ c : Functional E 2) := by
  have := hμ.isLocallyFiniteMeasure
  have hι : ContMDiff (𝓡 n) (powModel n 2) ∞ fun x : M => ![x, x] :=
    contMDiff_pow_iff.2 fun i => by fin_cases i <;> exact contMDiff_id
  have hint : ∀ {s : Kernel E 2}, IsTestKernel s →
      Integrable (fun x => ∑ a, ∑ b, c x a b * s ![x, x] ![a, b]) μ := fun {s} hs => by
    refine (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (hc a b).continuous.mul (((continuous_apply ![a, b]).comp hs.1.continuous).comp
        hι.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hs.2.image (continuous_apply (0 : Fin 2))) fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport (f := s) fun h => hx ⟨![x, x], h, rfl⟩]
  refine ⟨fun s t hs ht => ?_, fun r s hs => ?_, fun s hs => ?_, fun m σ hσ hloc => ?_⟩
  · simp only [diagonalIntegral, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact integral_add (hint hs) (hint ht)
  · simp only [diagonalIntegral, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum,
      integral_const_mul]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    have hx : ∀ a b, E.projectKernel s ![x, x] ![a, b] =
        ∑ p, ∑ q, E.proj x a p * s ![x, x] ![p, q] * E.proj x q b := fun a b => by
      simp only [FieldBundle.projectKernel, sum_word_two, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [show E.proj x q b = E.proj x b q from congrFun (congrFun (E.proj_transpose x) b) q]
      ring
    have hcx : ∀ p q, c x p q = ∑ a, ∑ b, E.proj x p a * c x a b * E.proj x b q := fun p q => by
      conv_lhs => rw [← hcP x]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp only [hx, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hcx p q, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show E.proj x a p = E.proj x p a from congrFun (congrFun (E.proj_transpose x) p) a,
      show E.proj x q b = E.proj x b q from congrFun (congrFun (E.proj_transpose x) b) q]
    ring
  · refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
    obtain ⟨θ, hθ, hθc, h1⟩ := exists_cutoff_eq_one_nhds (n := n)
      (hC.image (continuous_apply (0 : Fin 2)))
    refine (contDiff_integral_of_eq_zero hμ hθc
      (h := fun t x => θ x * ∑ a, ∑ b, c x a b * σ t ![x, x] ![a, b])
      ((hθ.comp contMDiff_snd).mul (contMDiff_finsetSum fun a _ => contMDiff_finsetSum fun b _ =>
        ((hc a b).comp contMDiff_snd).mul ((contMDiff_pi_space.1 hσ ![a, b]).comp
          (contMDiff_fst.prodMk (hι.comp contMDiff_snd)))))
      fun t x hx => by simp [image_eq_zero_of_notMem_tsupport hx]).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hV] with t ht
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ (fun y : Fin 2 → M => y 0) '' C
    · simp [(h1 x hx).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport (f := σ t) fun h => hx ⟨![x, x], hVC t ht h, rfl⟩]

/-- **A smooth kernel whose functional kills the arrays without components in degree `q` has
degree `q`.** -/
theorem apply_eq_zero_of_kernelIntegral_degree [SecondCountableTopology M]
    (hμ : IsSmoothPositiveDensity n μ) {P : Kernel E 2} (hP : IsSmoothKernel P) {q : ℤ}
    (h : ∀ t, IsTestKernel t → (∀ x α, E.wordDegree α = q → t x α = 0) →
      kernelIntegral μ P t = 0)
    (x : Fin 2 → M) {α : Fin 2 → Fin E.size} (hα : E.wordDegree α ≠ q) : P x α = 0 := by
  classical
  let S : (Fin 2 → ℤ) → Prop := fun d => ∑ i, d i ≠ q
  have e : degreeMask S P = 0 := by
    refine eq_of_kernelIntegral_eq hμ (hP.degreeMask S) isSmoothKernel_zero fun t ht => ?_
    have hm : IsTestKernel (degreeMask S t) := ⟨ht.1.degreeMask S,
      ht.2.mono fun y hy h0 => hy (funext fun β => by simp [degreeMask, h0])⟩
    have e0 : kernelIntegral μ (0 : Kernel E 2) t = 0 := by simp [kernelIntegral]
    rw [e0, ← h _ hm fun y β hβ => by simp [degreeMask, S, FieldBundle.wordDegree] at hβ ⊢; simp [hβ]]
    refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun z =>
      Finset.sum_congr rfl fun β _ => ?_))
    simp only [degreeMask]
    split_ifs <;> simp
  have hx := congrFun (congrFun e x) α
  simp only [degreeMask, S, Pi.zero_apply] at hx
  rwa [if_pos (by simpa [FieldBundle.wordDegree] using hα)] at hx

end BVTheory
