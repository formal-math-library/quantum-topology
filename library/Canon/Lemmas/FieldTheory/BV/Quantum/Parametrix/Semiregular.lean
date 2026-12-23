/-
Right inverses up to smoothing, and functionals on products.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.LocalParametrix
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SmoothingSlot
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Pairs
import Canon.Lemmas.FieldTheory.BV.TransposeExistence

/-!
# Right inverses and products

A right inverse of a map of fields up to smoothing, with a transpose, and the facts about
transposes and smooth kernels evaluated on products `u ⊗ v` that parametrices built from such
maps need.

## Main definitions

* `BVTheory.IsRightInverse`: a right inverse up to a smoothing map, with a transpose.

## Main results

* `BVTheory.IsTransposePair.exists_integral_eq`: transposed maps move against any smooth map.
* `BVTheory.kernelIntegral_pairKernel`: smooth kernels on products are iterated integrals.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {E : FieldBundle n M} {μ : Measure M}

/-- `L` is a **right inverse** of `D` up to the smoothing map of the kernel `K`, for arguments
multiplied by `θ`: on test maps `θ u = D (L u) + ∫ K u`, and `L` has the transpose `L'`. -/
structure IsRightInverse (μ : Measure M) (D : FieldOp E) (θ : M → ℝ) (L L' : FieldOp E)
    (K : M → M → Matrix (Fin E.size) (Fin E.size) ℝ) : Prop where
  /-- The transpose. -/
  isTransposePair : IsTransposePair μ L L'
  /-- The kernel is smooth. -/
  contMDiff_kernel : ∀ a b, ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
    fun p : M × M => K p.1 p.2 a b
  /-- The remainder lives over a compact set. -/
  exists_support : ∃ C, IsCompact C ∧ ∀ x y, x ∉ C → K x y = 0
  /-- The kernel sees only the fields. -/
  kernel_mul_proj : ∀ x y, K x y * E.proj y = K x y
  /-- The identity. -/
  apply_eq : ∀ u : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
    HasCompactSupport u → ∀ x a,
      θ x * E.projectField u x a = D (L u) x a + ∫ y, ∑ b, K x y a b * u y b ∂μ

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

omit [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The projection of a product. -/
theorem projectKernel_pairKernel (u v : M → Fin E.size → ℝ) :
    E.projectKernel (pairKernel u v : Kernel E 2) =
      pairKernel (E.projectField u) (E.projectField v) := by
  funext x α
  simp only [FieldBundle.projectKernel, pairKernel, FieldBundle.projectField, Matrix.mulVec,
    dotProduct, Fin.prod_univ_two, Finset.sum_mul_sum, sum_word_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Transposed maps move against a smooth map with any support. -/
theorem IsTransposePair.exists_integral_eq {A B : FieldOp E} (h : IsTransposePair μ A B)
    {C : Set M} (hC : IsCompact C) :
    ∀ u v : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → tsupport u ⊆ C →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v →
        ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * B v x a ∂μ := by
  intro u v hu huC hv
  obtain ⟨C₁, hC₁, h1⟩ := h.left.exists_output C hC
  obtain ⟨C₂, hC₂, h2⟩ := h.right.exists_congr hC
  obtain ⟨χ, hχ, hχc, hone⟩ := exists_cutoff_eq_one_nhds (n := n) (hC₁.union hC₂)
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun x => χ x • v x := hχ.smul hv
  have huc : HasCompactSupport u := hC.of_isClosed_subset (isClosed_tsupport _) huC
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
    ((h.integral_eq u _ hu huc hw hχc.smul_right).trans (integral_congr_ae (.of_forall fun x => ?_)))
  · by_cases hx : x ∈ C₁
    · simp [(hone x (.inl hx)).eq_of_nhds]
    · simp [h1 u hu huC x hx]
  · by_cases hx : x ∈ C
    · dsimp only
      rw [h2 _ _ hw hv (fun y hy => (hone y (.inr hy)).mono fun z hz => by simp [hz]) x hx]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hx (huC hm)]

variable [BorelSpace M]

/-- The integral of a smooth family over a point is smooth in parameters in a Euclidean space and
a power of the manifold. -/
theorem contMDiff_integral_pow_family (hμ : IsSmoothPositiveDensity n μ) {m k : ℕ} {C : Set M}
    (hC : IsCompact C) {h : EuclideanSpace ℝ (Fin m) × (Fin k → M) → M → ℝ}
    (hh : ContMDiff (((𝓡 m).prod (powModel n k)).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin k → M)) × M => h q.1 q.2)
    (h0 : ∀ p y, y ∉ C → h p y = 0) :
    ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, ℝ) ∞ fun p => ∫ y, h p y ∂μ := by
  intro p
  obtain ⟨N, c, r, hr, hc, hinv⟩ := exists_parameter_chart (n := n) p
  have hs := contDiff_integral_of_eq_zero hμ hC (h := fun τ y => h (r τ) y)
    (hh.comp ((hr.comp contMDiff_fst).prodMk contMDiff_snd)) fun τ y hy => h0 _ y hy
  refine (hs.contMDiff.contMDiffAt.comp p hc).congr_of_eventuallyEq ?_
  filter_upwards [hinv] with q hq
  simp only [Function.comp_apply, hq]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The functional of a smooth kernel on a product is an iterated integral. -/
theorem kernelIntegral_pairKernel (hμ : IsSmoothPositiveDensity n μ) {k : Kernel E 2}
    (hk : IsSmoothKernel k) (p : M → Fin E.size → ℝ) {q : M → Fin E.size → ℝ}
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ q) (hqc : HasCompactSupport q) :
    kernelIntegral μ k (pairKernel p q) =
      ∫ x, ∑ a, p x a * ∫ y, ∑ b, k ![x, y] ![a, b] * q y b ∂μ ∂μ := by
  have := hμ.isLocallyFiniteMeasure
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hint : ∀ a, Integrable (fun y => ∑ b, k ![x, y] ![a, b] * q y b) μ := fun a =>
    (continuous_finsetSum _ fun b _ => (((continuous_apply ![a, b]).comp hk.continuous).comp
      (continuous_pair.comp (continuous_const.prodMk continuous_id))).mul
        ((continuous_apply b).comp hq.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hqc fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
  dsimp only
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (hint a).const_mul _]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [sum_word_two, pairKernel, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end BVTheory
