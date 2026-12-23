/-
Forms on two point test kernels composed with operators summed over the places.
-/
import Canon.Lemmas.FieldTheory.BV.Product
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference

/-!
# Sums over the two places

A form on test kernels composed with the sum over the two places of a transposed operator is the
image of the form under that operator.  For the differential `δ` and the gauge fixing operator `γ`
of a theory these sums satisfy `δ² = 0` and `δ γ + γ δ = Δ`, the sum of the Laplacian over the
places, so `Δ` commutes with `δ`.

## Main definitions and results

* `BVTheory.placeSum`: the composite.
* `BVTheory.placeSum_op_differential`: the Laplacian as the commutator.
* `BVTheory.sum_laplacian_placeSum_differential`: the Laplacian commutes with the differential.
* `BVTheory.IsTestFunctional.exists_contMDiffOn_of_sum_laplacian`: regularity of forms.
-/

open scoped Manifold ContDiff
open MeasureTheory Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

section

variable {E : FieldBundle n M} {d : ℤ} {A : FieldOp E} {H : Functional E 2}

/-- A form on arrays composed with the sum over the two places of an operator of odd degree. -/
def placeSum (A : FieldOp E) (H : Functional E 2) : Functional E 2 :=
  fun t => ∑ i, H (applyAt 1 A i t)

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The composite is a form on test kernels. -/
theorem isTestFunctional_placeSum (hA : IsFieldOperator d A) (hH : IsTestFunctional H) :
    IsTestFunctional (placeSum A H) := by
  have e : placeSum A H = (fun t => H (applyAt 1 A 0 t)) + fun t => H (applyAt 1 A 1 t) :=
    funext fun t => by simp [placeSum, Fin.sum_univ_two]
  exact e ▸ (hH.comp_applyAt hA 1 0).add (hH.comp_applyAt hA 1 1)

/-- The transposition of the places before a form gives a form. -/
theorem IsTestFunctional.comp_reindex_swap (hH : IsTestFunctional H) :
    IsTestFunctional fun t => H (reindex (Equiv.swap (0 : Fin 2) 1) t) := by
  refine ⟨fun s t hs ht => ?_, fun c s hs => ?_, fun s hs => ?_, fun m σ hσ hloc => ?_⟩
  · rw [show reindex (Equiv.swap (0 : Fin 2) 1) (s + t) =
      reindex (Equiv.swap (0 : Fin 2) 1) s + reindex (Equiv.swap (0 : Fin 2) 1) t by
        funext x α; simp [reindex, mul_add],
      hH.map_add _ _ hs.reindex_two ht.reindex_two]
  · rw [show reindex (Equiv.swap (0 : Fin 2) 1) (c • s) =
      c • reindex (Equiv.swap (0 : Fin 2) 1) s by funext x α; simp [reindex, mul_left_comm],
      hH.map_smul c _ hs.reindex_two]
  · rw [← projectKernel_reindex, hH.apply_projectKernel _ hs.reindex_two]
  · have hp := contMDiff_pow_comp (n := n) (r := ∞) (M := M) (Equiv.swap (0 : Fin 2) 1)
    refine hH.contDiff_family m _ (contMDiff_pi_space.2 fun α => contMDiff_const.mul
      ((contMDiff_pi_space.1 hσ _).comp (contMDiff_fst.prodMk (hp.comp contMDiff_snd))))
      fun t₀ => ?_
    obtain ⟨V, hV, C, hC, h⟩ := hloc t₀
    refine ⟨V, hV, _, hC.image hp.continuous, fun t ht => closure_minimal (fun x hx => ?_)
      (hC.image hp.continuous).isClosed⟩
    refine ⟨x ∘ Equiv.swap (0 : Fin 2) 1, h t ht (subset_tsupport _ fun h0 => hx ?_),
      funext fun i => by simp [Function.comp]⟩
    funext α
    simp [reindex, h0]

/-- An operator of odd degree keeps the symmetry of a form. -/
theorem placeSum_reindex (hA : IsFieldOperator d A) (hd : Odd d)
    (hH : ∀ s, IsTestKernel s → H (reindex (Equiv.swap (0 : Fin 2) 1) s) = H s)
    {t : Kernel E 2} (ht : IsTestKernel t) :
    placeSum A H (reindex (Equiv.swap (0 : Fin 2) 1) t) = placeSum A H t := by
  have hs : ∀ p : ℤ, (-1 : ℝ) ^ (1 * p) = (-1 : ℝ) ^ (d * p) := fun p => by
    rw [one_mul, zpow_mul, hd.neg_one_zpow]
  have h0 := reindex_swap_applyAt hA hs ht.1
  have h1 := reindex_swap_applyAt hA hs ht.reindex_two.1
  rw [reindex_swap_reindex_swap] at h1
  simp only [placeSum, Fin.sum_univ_two]
  rw [← h0, hH _ (hA.isTestKernel_applyAt 1 0 ht), ← h1,
    hH _ (hA.isTestKernel_applyAt 1 0 ht.reindex_two)]
  ring

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {μ : Measure M}

/-- If a form is the integral of a smooth kernel on the tests supported in a set, its image under
an operator is there the integral of the image of the kernel. -/
theorem placeSum_eq_kernelIntegral (hμ : IsSmoothPositiveDensity n μ) (hA : IsFieldOperator d A)
    {S : Set (Fin 2 → M)} {K : Kernel E 2} (hK : IsSmoothKernel K)
    (hH : ∀ s, IsTestKernel s → tsupport s ⊆ S → H s = kernelIntegral μ K s)
    {t : Kernel E 2} (ht : IsTestKernel t) (hts : tsupport t ⊆ S) :
    placeSum (BVTheory.transpose μ A) H t = kernelIntegral μ (∑ j, applyAt 1 A j K) t := by
  have hB := hA.isFieldOperator_transpose hμ
  have hT := hA.isTranspose_transpose hμ
  simp only [placeSum, Fin.sum_univ_two]
  rw [kernelIntegral_add_left hμ (hA.isSmoothKernel_applyAt 1 0 hK)
      (hA.isSmoothKernel_applyAt 1 1 hK) ht,
    hT.kernelIntegral_applyAt hμ hA hB 1 0 hK ht, hT.kernelIntegral_applyAt hμ hA hB 1 1 hK ht,
    hH _ (hB.isTestKernel_applyAt 1 0 ht) ((hB.tsupport_applyAt 1 0 ht.1).trans hts),
    hH _ (hB.isTestKernel_applyAt 1 1 ht) ((hB.tsupport_applyAt 1 1 ht.1).trans hts)]

end

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {H : Functional T.bundle 2}
  {t : Kernel T.bundle 2}

/-- **The transposed differential squares to zero.** -/
theorem ClassicalTheory.transpose_differential_apply_apply (T : ClassicalTheory n M)
    {v : M → Fin T.bundle.size → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v) :
    BVTheory.transpose T.density T.differential
      (BVTheory.transpose T.density T.differential v) = 0 := by
  obtain ⟨r, hr⟩ := T.isEllipticComplex.isFieldOperator.isDiffOp
  obtain ⟨-, hB, hpair⟩ := hr.transpose_spec T.isSmoothPositiveDensity
  refine eq_of_forall_test_integral_eq T.isSmoothPositiveDensity
    (hB.contMDiff_apply _ (hB.contMDiff_apply v hv)) contMDiff_const fun u hu huc => ?_
  rw [← hpair u _ hu huc (hB.contMDiff_apply v hv), ← hpair _ v (hr.contMDiff_apply u hu)
    (huc.of_isClosed_subset (isClosed_tsupport _) (hr.tsupport_apply_subset hu)) hv,
    T.isEllipticComplex.apply_apply u hu]
  simp

/-- The sum over the places of the differential squares to zero on forms. -/
theorem placeSum_differential_differential (hH : IsTestFunctional H) (ht : IsTestKernel t) :
    placeSum (BVTheory.transpose T.density T.differential)
      (placeSum (BVTheory.transpose T.density T.differential) H) t = 0 := by
  have hB := T.isFieldOperator_transpose
  set B := BVTheory.transpose T.density T.differential with hBdef
  have hzero : ∀ i, applyAt 1 B i (applyAt 1 B i t) = (0 : Kernel T.bundle 2) := fun i => by
    rw [applyAt_one_applyAt_one hB hB i ht.1]
    funext x α
    rw [applyAt_eq, hBdef,
      T.transpose_differential_apply_apply (ht.1.contMDiff_slotField i x α)]
    simp
  simp only [placeSum, Fin.sum_univ_two, hzero, hH.map_zero]
  rw [hB.applyAt_applyAt_two hB (by decide) ht.1, ← neg_one_smul ℝ,
    hH.map_smul _ _ (hB.isTestKernel_applyAt 1 1 (hB.isTestKernel_applyAt 1 0 ht))]
  ring

/-- **The Laplacian summed over the places is the commutator** of the sums of the differential and
of the gauge fixing operator. -/
theorem placeSum_op_differential (hH : IsTestFunctional H) (ht : IsTestKernel t) :
    placeSum (BVTheory.transpose T.density T.differential)
        (placeSum (BVTheory.transpose T.density G.op) H) t +
      placeSum (BVTheory.transpose T.density G.op)
        (placeSum (BVTheory.transpose T.density T.differential) H) t =
      ∑ i, H (applyAt 0 (BVTheory.transpose T.density G.laplacian) i t) := by
  have hμ := T.isSmoothPositiveDensity
  have hB := T.isFieldOperator_transpose
  have hA := G.isFieldOperator_transpose
  set B := BVTheory.transpose T.density T.differential
  set A := BVTheory.transpose T.density G.op
  set D := BVTheory.transpose T.density G.laplacian
  obtain ⟨r, hr⟩ := T.isEllipticComplex.isFieldOperator.isDiffOp
  obtain ⟨r', hr'⟩ := G.isFieldOperator.isDiffOp
  have hD : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u →
      D u = A (B u) + B (A u) := fun u hu =>
    ((hr.comp hr').transpose_add_apply hμ (hr'.comp hr) hu).trans
      (congrArg₂ (· + ·) (hr.transpose_comp_apply hμ hr' hu) (hr'.transpose_comp_apply hμ hr hu))
  have hAB : ∀ i j, IsTestKernel (applyAt 1 A i (applyAt 1 B j t)) := fun i j =>
    hA.isTestKernel_applyAt 1 i (hB.isTestKernel_applyAt 1 j ht)
  have hBA : ∀ i j, IsTestKernel (applyAt 1 B i (applyAt 1 A j t)) := fun i j =>
    hB.isTestKernel_applyAt 1 i (hA.isTestKernel_applyAt 1 j ht)
  have hd : ∀ i, H (applyAt 1 A i (applyAt 1 B i t)) + H (applyAt 1 B i (applyAt 1 A i t)) =
      H (applyAt 0 D i t) := fun i => by
    rw [← hH.map_add _ _ (hAB i i) (hBA i i), applyAt_one_applyAt_one hA hB i ht.1,
      applyAt_one_applyAt_one hB hA i ht.1,
      applyAt_congr_op (A := D) (B := fun u => A (B u) + B (A u)) hD 0 i ht.1]
    congr 1
    funext x α
    simp [applyAt]
  have a01 : H (applyAt 1 A 0 (applyAt 1 B 1 t)) = -H (applyAt 1 B 1 (applyAt 1 A 0 t)) := by
    rw [hA.applyAt_applyAt_two hB odd_one ht.1, ← neg_one_smul ℝ, hH.map_smul _ _ (hBA 1 0),
      neg_one_mul]
  have a10 : H (applyAt 1 A 1 (applyAt 1 B 0 t)) = -H (applyAt 1 B 0 (applyAt 1 A 1 t)) := by
    rw [show applyAt 1 A 1 (applyAt 1 B 0 t) = -applyAt 1 B 0 (applyAt 1 A 1 t) by
      rw [hB.applyAt_applyAt_two hA (by decide) ht.1, neg_neg], ← neg_one_smul ℝ,
      hH.map_smul _ _ (hBA 0 1), neg_one_mul]
  simp only [placeSum, Fin.sum_univ_two, a01, a10]
  linear_combination hd 0 + hd 1

/-- **The Laplacian summed over the places commutes with the differential.** -/
theorem sum_laplacian_placeSum_differential (hH : IsTestFunctional H) (ht : IsTestKernel t) :
    ∑ i, placeSum (BVTheory.transpose T.density T.differential) H
        (applyAt 0 (BVTheory.transpose T.density G.laplacian) i t) =
      placeSum (BVTheory.transpose T.density T.differential)
        (fun s => ∑ i, H (applyAt 0 (BVTheory.transpose T.density G.laplacian) i s)) t := by
  have hB := T.isFieldOperator_transpose
  have hA := G.isFieldOperator_transpose
  set B := BVTheory.transpose T.density T.differential
  set A := BVTheory.transpose T.density G.op
  rw [← placeSum_op_differential (G := G) (isTestFunctional_placeSum hB hH) ht]
  show _ = ∑ j, ∑ i, H (applyAt 0 (BVTheory.transpose T.density G.laplacian) i (applyAt 1 B j t))
  simp only [← placeSum_op_differential (G := G) hH (hB.isTestKernel_applyAt 1 _ ht),
    Finset.sum_add_distrib]
  have h0 := placeSum_differential_differential (isTestFunctional_placeSum hA hH) ht
  have h1 : placeSum A (placeSum B (placeSum B H)) t = 0 := Finset.sum_eq_zero fun i _ =>
    placeSum_differential_differential hH (hA.isTestKernel_applyAt 1 i ht)
  rw [h1, add_zero]
  show _ = placeSum B (placeSum B (placeSum A H)) t + placeSum B (placeSum A (placeSum B H)) t
  rw [h0, zero_add]

variable [SecondCountableTopology M]

/-- **A form that the summed Laplacian takes to a smooth array on an open set is a smooth array
there.** -/
theorem IsTestFunctional.exists_contMDiffOn_of_sum_laplacian (hH : IsTestFunctional H)
    {O : Set (Fin 2 → M)} (hO : IsOpen O) {f : Kernel T.bundle 2}
    (hf : ContMDiffOn (powModel n 2) 𝓘(ℝ, (Fin 2 → Fin T.bundle.size) → ℝ) ∞ f O)
    (h : ∀ t, IsTestKernel t → tsupport t ⊆ O →
      ∑ i, H (applyAt 0 (BVTheory.transpose T.density G.laplacian) i t) =
        ∫ x, ∑ α, f x α * t x α ∂(Measure.pi fun _ : Fin 2 => T.density)) :
    ∃ g : Kernel T.bundle 2,
      ContMDiffOn (powModel n 2) 𝓘(ℝ, (Fin 2 → Fin T.bundle.size) → ℝ) ∞ g O ∧
        ∀ t, IsTestKernel t → tsupport t ⊆ O →
          H t = ∫ x, ∑ α, g x α * t x α ∂(Measure.pi fun _ : Fin 2 => T.density) := by
  have hD := G.isFieldOperator_laplacian
  obtain ⟨g, hg, hgt⟩ := G.isGeneralisedLaplacian.exists_contMDiffOn_of_sum_applyAt
    (D := G.laplacian) T.isSmoothPositiveDensity hD.1 (k := 2) two_pos hH.extendTest_spec.1 hO hf
    fun t ht hts => by
      simp only [hH.extendTest_apply_testKernel (hD.2.isTestKernel_applyAt 0 _ ht)]
      exact h t ht hts
  exact ⟨g, hg, fun t ht hts => (hH.extendTest_apply_testKernel ht).symm.trans (hgt t ht hts)⟩

end BVTheory
