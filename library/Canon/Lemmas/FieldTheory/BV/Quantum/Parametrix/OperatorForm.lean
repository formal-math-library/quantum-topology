/-
The forms on two point test kernels of proper maps of fields.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Globalise
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelForm

/-!
# Forms of maps of fields

A proper map `A` of fields gives a form on two point test kernels with the values `∫ u A v` on
products `u ⊗ v`.  A form has a smooth kernel when it is the functional of one.  Composing a map
on either side with one that has a transpose keeps that, and so does taking the transpose.

## Main definitions

* `BVTheory.opForm`: the form of a map.
* `BVTheory.HasSmoothKernel`: forms given by smooth kernels.

## Main results

* `BVTheory.IsTransposePair.kernelIntegral_applyAt_zero`,
  `BVTheory.IsTransposePair.kernelIntegral_applyAt_one`: a map moved to the kernel.
* `BVTheory.HasSmoothKernel.opForm_comp_left`, `BVTheory.HasSmoothKernel.opForm_comp_right`,
  `BVTheory.HasSmoothKernel.opForm_transpose`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {E : FieldBundle n M} {μ : Measure M} {A B A' B' : FieldOp E}

/-- The form of a map of fields: the diagonal of an array with the map in the second place. -/
def opForm (μ : Measure M) (A : FieldOp E) : Functional E 2 :=
  fun t => diagonalIntegral μ E.proj (applyAt 0 A 1 t)

/-- The form is the functional of a smooth kernel. -/
def HasSmoothKernel (μ : Measure M) (H : Functional E 2) : Prop :=
  ∃ k : Kernel E 2, IsSmoothKernel k ∧ ∀ t, IsTestKernel t → H t = kernelIntegral μ k t

variable [IsManifold (𝓡 n) ∞ M]

omit [MeasurableSpace M] [IsManifold (𝓡 n) ∞ M] in
/-- A map with the sign of an even one in the second place of a product. -/
theorem IsProperFieldMap.applyAt_one_pairKernel (hA : IsProperFieldMap A)
    (u : M → Fin E.size → ℝ) {v : M → Fin E.size → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) :
    applyAt 0 A 1 (pairKernel u v : Kernel E 2) = pairKernel u (A v) := by
  funext x α
  rw [applyAt_one_two, show (fun z c => (pairKernel u v : Kernel E 2) ![x 0, z] ![α 0, c]) =
    u (x 0) (α 0) • v from funext fun y => funext fun c => by simp [pairKernel],
    hA.map_smul _ _ hv]
  simp [pairKernel]

variable [T2Space M] [BorelSpace M]

omit [BorelSpace M] [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The value on a product. -/
theorem opForm_pairKernel (hA : IsProperFieldMap A) (u : M → Fin E.size → ℝ)
    {v : M → Fin E.size → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) :
    opForm μ A (pairKernel u v) = ∫ x, ∑ a, u x a * A v x a ∂μ := by
  show diagonalIntegral μ E.proj (applyAt 0 A 1 (pairKernel u v : Kernel E 2)) = _
  rw [hA.applyAt_one_pairKernel u hv]
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => ?_)
  conv_rhs => rw [← congrFun (congrFun (hA.projectField_apply v hv) x) a]
  simp [pairKernel, FieldBundle.projectField, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_left_comm]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Two forms with equal values on products of test maps are equal on test kernels. -/
theorem IsTestFunctional.eq_of_forall_pairKernel {H H' : Functional E 2} (hH : IsTestFunctional H)
    (hH' : IsTestFunctional H')
    (h : ∀ u v : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      HasCompactSupport u → ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → HasCompactSupport v →
        H (pairKernel u v) = H' (pairKernel u v))
    {t : Kernel E 2} (ht : IsTestKernel t) : H t = H' t := by
  have h0 := (hH.add (hH'.const_smul (-1))).eq_zero_of_forall_pairKernel
    (fun u v hu huc hv hvc => by simp [h u v hu huc hv hvc]) ht
  simpa [← sub_eq_add_neg, sub_eq_zero] using h0

variable [SecondCountableTopology M] (hμ : IsSmoothPositiveDensity n μ)
include hμ

omit [SecondCountableTopology M] in
/-- The form of a proper map is a form on test kernels. -/
theorem isTestFunctional_opForm (hA : IsProperFieldMap A) : IsTestFunctional (opForm μ A) :=
  (isTestFunctional_diagonalIntegral hμ E.contMDiff_proj fun x => by
    rw [E.proj_mul_proj, E.proj_mul_proj]).comp_properFieldMap hA 0 1

omit [SecondCountableTopology M] in
/-- The form depends only on the values on smooth maps. -/
theorem opForm_congr (hA : IsProperFieldMap A) (hB : IsProperFieldMap B)
    (h : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A u = B u) {t : Kernel E 2}
    (ht : IsTestKernel t) : opForm μ A t = opForm μ B t :=
  (isTestFunctional_opForm hμ hA).eq_of_forall_pairKernel (isTestFunctional_opForm hμ hB)
    (fun u v _ _ hv _ => by rw [opForm_pairKernel hA u hv, opForm_pairKernel hB u hv, h v hv]) ht

omit [SecondCountableTopology M] in
/-- The form of a sum. -/
theorem opForm_add (hA : IsProperFieldMap A) (hB : IsProperFieldMap B) {t : Kernel E 2}
    (ht : IsTestKernel t) : opForm μ (A + B) t = opForm μ A t + opForm μ B t := by
  have := hμ.isLocallyFiniteMeasure
  refine (isTestFunctional_opForm hμ (hA.add hB)).eq_of_forall_pairKernel
    ((isTestFunctional_opForm hμ hA).add (isTestFunctional_opForm hμ hB))
    (fun u v hu huc hv _ => ?_) ht
  rw [Pi.add_apply (opForm μ A), opForm_pairKernel (hA.add hB) u hv, opForm_pairKernel hA u hv,
    opForm_pairKernel hB u hv,
    ← integral_add (integrable_sum_mul hu.continuous huc (hA.contMDiff_apply hv).continuous)
      (integrable_sum_mul hu.continuous huc (hB.contMDiff_apply hv).continuous)]
  exact integral_congr_ae (.of_forall fun x => by simp [mul_add, Finset.sum_add_distrib])

omit [SecondCountableTopology M] in
/-- The form of a multiple. -/
theorem opForm_smul (hA : IsProperFieldMap A) (c : ℝ) {t : Kernel E 2} (ht : IsTestKernel t) :
    opForm μ (c • A) t = c * opForm μ A t := by
  refine (isTestFunctional_opForm hμ (hA.const_smul c)).eq_of_forall_pairKernel
    ((isTestFunctional_opForm hμ hA).const_smul c) (fun u v _ _ hv _ => ?_) ht
  rw [Pi.smul_apply, smul_eq_mul, opForm_pairKernel (hA.const_smul c) u hv,
    opForm_pairKernel hA u hv, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by simp [Finset.mul_sum, mul_left_comm])

omit [SecondCountableTopology M] in
/-- The form with a transposed map in the first place. -/
theorem opForm_applyAt_zero (hA : IsProperFieldMap A) (h : IsTransposePair μ B B')
    {t : Kernel E 2} (ht : IsTestKernel t) :
    opForm μ A (applyAt 0 B 0 t) = opForm μ (B' ∘ A : FieldOp E) t := by
  refine ((isTestFunctional_opForm hμ hA).comp_properFieldMap h.left 0 0).eq_of_forall_pairKernel
    (isTestFunctional_opForm hμ (h.right.comp hA)) (fun u v hu huc hv _ => ?_) ht
  rw [h.left.applyAt_zero_pairKernel 0 hu, opForm_pairKernel hA _ hv,
    opForm_pairKernel (h.right.comp hA) u hv]
  exact h.exists_integral_eq huc u _ hu subset_rfl (hA.contMDiff_apply hv)

omit [SecondCountableTopology M] in
/-- The form with a map in the second place. -/
theorem opForm_applyAt_one (hA : IsProperFieldMap A) (hB : IsProperFieldMap B)
    {t : Kernel E 2} (ht : IsTestKernel t) :
    opForm μ A (applyAt 0 B 1 t) = opForm μ (A ∘ B : FieldOp E) t := by
  refine ((isTestFunctional_opForm hμ hA).comp_properFieldMap hB 0 1).eq_of_forall_pairKernel
    (isTestFunctional_opForm hμ (hA.comp hB)) (fun u v _ _ hv _ => ?_) ht
  rw [hB.applyAt_one_pairKernel u hv, opForm_pairKernel hA _ (hB.contMDiff_apply hv),
    opForm_pairKernel (hA.comp hB) u hv]
  rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- The functional of a smooth kernel on a product, with the other order of integration. -/
theorem kernelIntegral_pairKernel_swap {k : Kernel E 2} (hk : IsSmoothKernel k)
    {p q : M → Fin E.size → ℝ} (hp : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ p)
    (hpc : HasCompactSupport p) (hq : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ q)
    (hqc : HasCompactSupport q) :
    kernelIntegral μ k (pairKernel p q) =
      kernelIntegral μ (fun x α => k ![x 1, x 0] ![α 1, α 0] : Kernel E 2) (pairKernel q p) := by
  obtain ⟨hc, hcs⟩ := continuous_hasCompactSupport_integrand hk
    (isTestKernel_pairKernel hp hpc hq hqc)
  show ∫ x, ∫ y, _ ∂μ ∂μ = ∫ x, ∫ y, _ ∂μ ∂μ
  rw [integral_pair_swap hμ hc hcs]
  refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
  simp only [sum_word_two, pairKernel, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- A transposed map in the second place moves to the kernel. -/
theorem IsTransposePair.kernelIntegral_applyAt_one (h : IsTransposePair μ A A') {k : Kernel E 2}
    (hk : IsSmoothKernel k) (hkP : E.projectKernel k = k) {t : Kernel E 2} (ht : IsTestKernel t) :
    kernelIntegral μ k (applyAt 0 A 1 t) = kernelIntegral μ (applyAt 0 A' 1 k) t := by
  have hk' : IsSmoothKernel (applyAt 0 A' 1 k) := h.right.isSmoothKernel_applyAt 0 1 hk
  have hk'P : E.projectKernel (applyAt 0 A' 1 k) = applyAt 0 A' 1 k := by
    rw [← h.right.projectKernel_applyAt 0 1 hk, hkP]
  refine ((isTestFunctional_kernelIntegral hμ hk hkP).comp_properFieldMap h.left 0
    1).eq_of_forall_pairKernel (isTestFunctional_kernelIntegral hμ hk' hk'P)
    (fun u v hu _ hv hvc => ?_) ht
  rw [h.left.applyAt_one_pairKernel u hv, kernelIntegral_pairKernel hμ hk u
    (h.left.contMDiff_apply hv) (h.left.hasCompactSupport_apply hv hvc),
    kernelIntegral_pairKernel hμ hk' u hv hvc]
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ =>
    congrArg (u x a * ·) ?_)
  have hkx : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun y b => k ![x, y] ![a, b] :=
    contMDiff_pi_space.2 fun b => (contMDiff_pi_space.1 hk ![a, b]).comp
      (contMDiff_pow_iff.2 fun i => by
        fin_cases i
        · exact contMDiff_const
        · exact contMDiff_id)
  calc ∫ y, ∑ b, k ![x, y] ![a, b] * A v y b ∂μ
      = ∫ y, ∑ b, A v y b * k ![x, y] ![a, b] ∂μ := by simp only [mul_comm]
    _ = ∫ y, ∑ b, v y b * A' (fun y b => k ![x, y] ![a, b]) y b ∂μ :=
        h.exists_integral_eq hvc v _ hv subset_rfl hkx
    _ = _ := integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun b _ => by
        simp [applyAt_one_two, mul_comm])

/-- A transposed map in the first place moves to the kernel. -/
theorem IsTransposePair.kernelIntegral_applyAt_zero (h : IsTransposePair μ A A') {k : Kernel E 2}
    (hk : IsSmoothKernel k) (hkP : E.projectKernel k = k) {t : Kernel E 2} (ht : IsTestKernel t) :
    kernelIntegral μ k (applyAt 0 A 0 t) = kernelIntegral μ (applyAt 0 A' 0 k) t := by
  have hk' : IsSmoothKernel (applyAt 0 A' 0 k) := h.right.isSmoothKernel_applyAt 0 0 hk
  have hk'P : E.projectKernel (applyAt 0 A' 0 k) = applyAt 0 A' 0 k := by
    rw [← h.right.projectKernel_applyAt 0 0 hk, hkP]
  refine ((isTestFunctional_kernelIntegral hμ hk hkP).comp_properFieldMap h.left 0
    0).eq_of_forall_pairKernel (isTestFunctional_kernelIntegral hμ hk' hk'P)
    (fun u v hu huc hv hvc => ?_) ht
  let S : Kernel E 2 := fun x α => k ![x 1, x 0] ![α 1, α 0]
  have hswap : ContMDiff (powModel n 2) (powModel n 2) ∞ fun x : Fin 2 → M => ![x 1, x 0] :=
    contMDiff_pow_iff.2 fun i => by
      fin_cases i
      · exact contMDiff_pow_apply 1
      · exact contMDiff_pow_apply 0
  have hS : IsSmoothKernel S := contMDiff_pi_space.2 fun α =>
    (contMDiff_pi_space.1 hk _).comp hswap
  have hSP : E.projectKernel S = S := by
    funext x α
    conv_rhs => rw [show S x α = k ![x 1, x 0] ![α 1, α 0] from rfl, ← hkP]
    simp only [FieldBundle.projectKernel, sum_word_two, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, S]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have hAu := h.left.contMDiff_apply hu
  have hAuc := h.left.hasCompactSupport_apply hu huc
  rw [h.left.applyAt_zero_pairKernel 0 hu, kernelIntegral_pairKernel_swap hμ hk hAu hAuc hv hvc,
    kernelIntegral_pairKernel_swap hμ hk' hu huc hv hvc, ← h.left.applyAt_one_pairKernel v hu,
    h.kernelIntegral_applyAt_one hμ hS hSP (isTestKernel_pairKernel hv hvc hu huc)]
  congr 1
  funext x α
  rw [applyAt_one_two, applyAt_zero_two]
  simp [S]

namespace HasSmoothKernel

variable {H H' : Functional E 2}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] [SecondCountableTopology M] hμ in
/-- Forms equal on test kernels have smooth kernels together. -/
theorem congr (h : HasSmoothKernel μ H) (e : ∀ t, IsTestKernel t → H' t = H t) :
    HasSmoothKernel μ H' :=
  let ⟨k, hk, hkt⟩ := h
  ⟨k, hk, fun t ht => (e t ht).trans (hkt t ht)⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- Sums. -/
theorem add (h : HasSmoothKernel μ H) (h' : HasSmoothKernel μ H') :
    HasSmoothKernel μ (H + H') :=
  let ⟨k, hk, hkt⟩ := h
  let ⟨k', hk', hkt'⟩ := h'
  ⟨k + k', hk.add hk', fun t ht => by
    rw [kernelIntegral_add_left hμ hk hk' ht, Pi.add_apply, hkt t ht, hkt' t ht]⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] [SecondCountableTopology M] hμ in
/-- Multiples. -/
theorem const_smul (h : HasSmoothKernel μ H) (c : ℝ) : HasSmoothKernel μ (c • H) :=
  let ⟨k, hk, hkt⟩ := h
  ⟨c • k, hk.const_smul c, fun t ht => by
    rw [kernelIntegral_smul_left, Pi.smul_apply, smul_eq_mul, hkt t ht]⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] [SecondCountableTopology M] hμ in
/-- The kernel of a form may be taken with values in the fields. -/
theorem exists_projected (h : HasSmoothKernel μ H) (hH : IsTestFunctional H) :
    ∃ k : Kernel E 2, IsSmoothKernel k ∧ E.projectKernel k = k ∧
      ∀ t, IsTestKernel t → H t = kernelIntegral μ k t :=
  let ⟨k, hk, hkt⟩ := h
  ⟨E.projectKernel k, hk.projectKernel, projectKernel_projectKernel k, fun t ht => by
    rw [kernelIntegral_projectKernel, ← hkt _ ht.projectKernel, hH.apply_projectKernel t ht]⟩

/-- **A map applied after one with a smooth kernel.** -/
theorem opForm_comp_left (h : HasSmoothKernel μ (opForm μ A)) (hA : IsProperFieldMap A)
    (hB : IsTransposePair μ B B') : HasSmoothKernel μ (opForm μ (B ∘ A : FieldOp E)) := by
  obtain ⟨k, hk, hkP, hkt⟩ := h.exists_projected (isTestFunctional_opForm hμ hA)
  refine ⟨applyAt 0 B 0 k, hB.left.isSmoothKernel_applyAt 0 0 hk, fun t ht => ?_⟩
  have ht' : IsTestKernel (applyAt 0 B' 0 t) := by
    obtain ⟨C', hC', hs⟩ := hB.right.exists_tsupport_applyAt 0 (0 : Fin 2)
      (isCompact_iUnion fun j : Fin 2 => ht.2.image (continuous_apply j))
    exact ⟨hB.right.isSmoothKernel_applyAt 0 0 ht.1, (isCompact_univ_pi fun _ => hC').of_isClosed_subset
      (isClosed_tsupport _) (hs t ht.1 fun x hx j _ => mem_iUnion.2 ⟨j, x, hx, rfl⟩)⟩
  rw [← opForm_applyAt_zero hμ hA hB.symm ht, hkt _ ht',
    hB.symm.kernelIntegral_applyAt_zero hμ hk hkP ht]

/-- **A map applied before one with a smooth kernel.** -/
theorem opForm_comp_right (h : HasSmoothKernel μ (opForm μ A)) (hA : IsProperFieldMap A)
    (hB : IsTransposePair μ B B') : HasSmoothKernel μ (opForm μ (A ∘ B : FieldOp E)) := by
  obtain ⟨k, hk, hkP, hkt⟩ := h.exists_projected (isTestFunctional_opForm hμ hA)
  refine ⟨applyAt 0 B' 1 k, hB.right.isSmoothKernel_applyAt 0 1 hk, fun t ht => ?_⟩
  have ht' : IsTestKernel (applyAt 0 B 1 t) := by
    obtain ⟨C', hC', hs⟩ := hB.left.exists_tsupport_applyAt 0 (1 : Fin 2)
      (isCompact_iUnion fun j : Fin 2 => ht.2.image (continuous_apply j))
    exact ⟨hB.left.isSmoothKernel_applyAt 0 1 ht.1, (isCompact_univ_pi fun _ => hC').of_isClosed_subset
      (isClosed_tsupport _) (hs t ht.1 fun x hx j _ => mem_iUnion.2 ⟨j, x, hx, rfl⟩)⟩
  rw [← opForm_applyAt_one hμ hA hB.left ht, hkt _ ht',
    hB.kernelIntegral_applyAt_one hμ hk hkP ht]

/-- **The transpose of a map with a smooth kernel has one.** -/
theorem opForm_transpose (h : HasSmoothKernel μ (opForm μ A)) (hA : IsTransposePair μ A A') :
    HasSmoothKernel μ (opForm μ A') := by
  obtain ⟨k, hk, hkt⟩ := h
  let S : Kernel E 2 := fun x α => k ![x 1, x 0] ![α 1, α 0]
  have hS : IsSmoothKernel S := contMDiff_pi_space.2 fun α =>
    (contMDiff_pi_space.1 hk _).comp (contMDiff_pow_iff.2 fun i => by
      fin_cases i
      · exact contMDiff_pow_apply 1
      · exact contMDiff_pow_apply 0)
  refine ⟨E.projectKernel S, hS.projectKernel, fun t ht =>
    (isTestFunctional_opForm hμ hA.right).eq_kernelIntegral_of_forall_pairKernel hμ hS
      (fun u v hu huc hv hvc => ?_) ht⟩
  rw [opForm_pairKernel hA.right u hv, ← kernelIntegral_pairKernel_swap hμ hk hv hvc hu huc,
    ← hkt _ (isTestKernel_pairKernel hv hvc hu huc), opForm_pairKernel hA.left v hu,
    ← hA.integral_eq u v hu huc hv hvc]
  exact integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => mul_comm _ _)

end HasSmoothKernel

end BVTheory
