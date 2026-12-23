/-
Forms on two point test kernels composed with proper maps and compared with smooth kernels.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotMap
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Semiregular
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Transpose

/-!
# Smooth kernels as forms

A proper map of fields in one place of the test kernels keeps forms, and the functional of a
smooth kernel is a form.  So a form whose values on products of test maps are those of a smooth
kernel is the functional of the projection of that kernel.

## Main results

* `BVTheory.IsTestFunctional.comp_properFieldMap`: a proper map in one place.
* `BVTheory.IsTestFunctional.eq_kernelIntegral_of_forall_pairKernel`: smoothness from products.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {A : FieldOp E} {k : ℕ}

omit [IsManifold (𝓡 n) ∞ M] in
/-- A proper map in the first place of a product. -/
theorem IsProperFieldMap.applyAt_zero_pairKernel (hA : IsProperFieldMap A) (p : ℤ)
    {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (v : M → Fin E.size → ℝ) :
    applyAt p A 0 (pairKernel u v : Kernel E 2) = pairKernel (A u) v := by
  funext x α
  rw [applyAt_zero_two, show (fun y c => (pairKernel u v : Kernel E 2) ![y, x 1] ![c, α 1]) =
    v (x 1) (α 1) • u from funext fun y => funext fun c => by simp [pairKernel, mul_comm],
    hA.map_smul _ _ hu]
  simp [pairKernel, mul_comm]

variable [T2Space M]

omit [IsManifold (𝓡 n) ∞ M] in
/-- A proper map takes test maps to test maps. -/
theorem IsProperFieldMap.hasCompactSupport_apply (hA : IsProperFieldMap A)
    {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (huc : HasCompactSupport u) : HasCompactSupport (A u) :=
  let ⟨_, hC, h⟩ := hA.exists_output _ huc
  HasCompactSupport.intro hC (h u hu subset_rfl)

omit [IsManifold (𝓡 n) ∞ M] in
/-- A proper map in one place keeps supports in the power of a compact set in such a power. -/
theorem IsProperFieldMap.exists_tsupport_applyAt (hA : IsProperFieldMap A) (d : ℤ) (i : Fin k)
    {C : Set M} (hC : IsCompact C) : ∃ C', IsCompact C' ∧ ∀ s : Kernel E k, IsSmoothKernel s →
      tsupport s ⊆ univ.pi (fun _ => C) → tsupport (applyAt d A i s) ⊆ univ.pi fun _ => C' := by
  obtain ⟨C₁, hC₁, h1⟩ := hA.exists_output C hC
  refine ⟨C ∪ C₁, hC.union hC₁, fun s hs hsC =>
    closure_minimal (fun x hx => by_contra fun hn => hx (funext fun α => ?_))
      (isCompact_univ_pi fun _ => hC.union hC₁).isClosed⟩
  simp only [mem_univ_pi, not_forall] at hn
  obtain ⟨j, hj⟩ := hn
  rw [applyAt_eq]
  rcases eq_or_ne j i with rfl | hji
  · rw [h1 _ (hs.contMDiff_slotField j x α) (closure_minimal (fun y hy => by_contra fun hyC =>
      hy (funext fun c => ?_)) hC.isClosed) (x j) fun h => hj (.inr h)]
    · simp
    · show s (update x j y) (update α j c) = 0
      rw [image_eq_zero_of_notMem_tsupport (f := s) fun h => hyC (by simpa using hsC h j (mem_univ j))]
      rfl
  · rw [show slotField i x α s = 0 from funext fun y => funext fun c => by
      show s (update x i y) (update α i c) = 0
      rw [image_eq_zero_of_notMem_tsupport (f := s) fun h => hj (.inl (by
        simpa [update_of_ne hji] using hsC h j (mem_univ j)))]
      rfl, hA.map_zero]
    simp

/-- **A form with a proper map in one place is a form.** -/
theorem IsTestFunctional.comp_properFieldMap {H : Functional E k} (hH : IsTestFunctional H)
    (hA : IsProperFieldMap A) (d : ℤ) (i : Fin k) :
    IsTestFunctional fun t => H (applyAt d A i t) := by
  have htest : ∀ {s : Kernel E k}, IsTestKernel s → IsTestKernel (applyAt d A i s) := fun {s} hs => by
    obtain ⟨C', hC', h⟩ := hA.exists_tsupport_applyAt d i
      (isCompact_iUnion fun j : Fin k => hs.2.image (continuous_apply j))
    exact ⟨hA.isSmoothKernel_applyAt d i hs.1, (isCompact_univ_pi fun _ => hC').of_isClosed_subset
      (isClosed_tsupport _) (h s hs.1 fun x hx j _ => mem_iUnion.2 ⟨j, x, hx, rfl⟩)⟩
  refine ⟨fun s t hs ht => ?_, fun c s hs => ?_, fun s hs => ?_, fun m σ hσ hloc => ?_⟩
  · rw [hA.applyAt_add d i hs.1 ht.1, hH.map_add _ _ (htest hs) (htest ht)]
  · rw [hA.applyAt_smul d i c hs.1, hH.map_smul c _ (htest hs)]
  · rw [hA.projectKernel_applyAt d i hs.1, hH.apply_projectKernel _ (htest hs)]
  · refine hH.contDiff_family m _ (hA.contMDiff_applyAt_family d i hσ) fun t₀ => ?_
    obtain ⟨V, hV, C, hC, h⟩ := hloc t₀
    obtain ⟨C', hC', h'⟩ := hA.exists_tsupport_applyAt d i
      (isCompact_iUnion fun j : Fin k => hC.image (continuous_apply j))
    exact ⟨V, hV, _, isCompact_univ_pi fun _ => hC', fun t ht =>
      h' _ (hσ.comp (contMDiff_const.prodMk contMDiff_id))
        fun x hx j _ => mem_iUnion.2 ⟨j, x, h t ht hx, rfl⟩⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {μ : Measure M}

/-- The functional of a smooth kernel with values in the fields is a form on test kernels. -/
theorem isTestFunctional_kernelIntegral (hμ : IsSmoothPositiveDensity n μ) {K : Kernel E 2}
    (hK : IsSmoothKernel K) (hKP : E.projectKernel K = K) :
    IsTestFunctional (kernelIntegral μ K) := by
  refine ⟨fun s t hs ht => kernelIntegral_add_right hμ hK hs ht,
    fun c s _ => kernelIntegral_smul_right c K s,
    fun s _ => by rw [← kernelIntegral_projectKernel, hKP], fun m σ hσ hloc => ?_⟩
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
  obtain ⟨θ, hθ, hθc, h1⟩ := exists_cutoff_eq_one_nhds (n := n)
    ((hC.image (continuous_apply (0 : Fin 2))).union (hC.image (continuous_apply (1 : Fin 2))))
  have hp : ContMDiff (((𝓡 m).prod (powModel n 1)).prod (𝓡 n)) (powModel n 2) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin 1 → M)) × M => ![q.1.2 0, q.2] :=
    contMDiff_pow_iff.2 fun i => by
      fin_cases i
      · exact ((contMDiff_pow_apply (n := n) (0 : Fin 1)).comp contMDiff_snd).comp contMDiff_fst
      · exact contMDiff_snd
  have hin := contMDiff_integral_pow_family hμ hθc
    (h := fun (p : EuclideanSpace ℝ (Fin m) × (Fin 1 → M)) y =>
      θ y * ∑ α, K ![p.2 0, y] α * σ p.1 ![p.2 0, y] α)
    ((hθ.comp contMDiff_snd).mul (contMDiff_finsetSum fun α _ =>
      ((contMDiff_pi_space.1 hK α).comp hp).mul ((contMDiff_pi_space.1 hσ α).comp
        ((contMDiff_fst.comp contMDiff_fst).prodMk hp))))
    fun p y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  refine ((contDiff_integral_of_eq_zero hμ hθc
    (h := fun t x => θ x * ∫ y, θ y * ∑ α, K ![x, y] α * σ t ![x, y] α ∂μ)
    ((hθ.comp contMDiff_snd).mul (hin.comp
      (contMDiff_fst.prodMk (contMDiff_pow_iff.2 fun _ => contMDiff_snd))))
    fun t x hx => by simp [image_eq_zero_of_notMem_tsupport hx]).contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hV] with t ht
  refine integral_congr_ae (.of_forall fun x => ?_)
  show _ = θ x * _
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases h : ![x, y] ∈ tsupport (σ t)
  · have hx : θ x = 1 := (h1 x (.inl ⟨_, hVC t ht h, rfl⟩)).eq_of_nhds
    have hy : θ y = 1 := (h1 y (.inr ⟨_, hVC t ht h, rfl⟩)).eq_of_nhds
    simp [hx, hy]
  · simp [image_eq_zero_of_notMem_tsupport h]

/-- **A form with the values of a smooth kernel on products is the functional of its
projection.** -/
theorem IsTestFunctional.eq_kernelIntegral_of_forall_pairKernel
    (hμ : IsSmoothPositiveDensity n μ) {H : Functional E 2} (hH : IsTestFunctional H)
    {K : Kernel E 2} (hK : IsSmoothKernel K)
    (h : ∀ u v : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      HasCompactSupport u → ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → HasCompactSupport v →
        H (pairKernel u v) = kernelIntegral μ K (pairKernel u v))
    {t : Kernel E 2} (ht : IsTestKernel t) :
    H t = kernelIntegral μ (E.projectKernel K) t := by
  have hP : E.projectKernel (E.projectKernel K) = E.projectKernel K := projectKernel_projectKernel K
  have h0 := (hH.add ((isTestFunctional_kernelIntegral hμ hK.projectKernel hP).const_smul
    (-1))).eq_zero_of_forall_pairKernel (fun u v hu huc hv hvc => ?_) ht
  · simpa [← sub_eq_add_neg, sub_eq_zero] using h0
  · have hp := isTestKernel_pairKernel hu huc hv hvc (E := E)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [kernelIntegral_projectKernel, projectKernel_pairKernel,
      ← h _ _ (contMDiff_projectField hu) (E.hasCompactSupport_projectField huc)
        (contMDiff_projectField hv) (E.hasCompactSupport_projectField hvc),
      ← projectKernel_pairKernel, hH.apply_projectKernel _ hp]
    ring

end BVTheory
