/-
The kernels of parametrices: the regularised kernel, supports, symmetry, degrees, closedness.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.DiagonalClosed

/-!
# Properties of the kernels of parametrices

For a parametrix `Φ` with smooth defect `k` the sum over the places of the differential takes the
propagator to the kernel of the identity plus `½ (k + σ k)`, `σ` the transposition of the places,
so the regularised kernel exists.  It is symmetric, closed, of degree one and supported on the
diagonal and the support of `Φ`; the propagator differences are symmetric, of degree zero and
supported in the supports of the parametrices.

## Main results

* `BVTheory.exists_isRegularisedKernel`, `BVTheory.IsRegularisedKernel.unique`
* `BVTheory.IsRegularisedKernel.isProper`: its support is proper.
* `BVTheory.IsRegularisedKernel.sum_applyAt_differential`: it is closed.
* `BVTheory.IsRegularisedKernel.sub_eq`: the change of the parametrix.
-/

open scoped Manifold ContDiff
open MeasureTheory Function Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The permutations of two places. -/
theorem perm_two_eq (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  revert π
  decide

/-- The identity permutation changes no array. -/
theorem reindex_one_two {E : FieldBundle n M} (s : Kernel E 2) :
    reindex (1 : Equiv.Perm (Fin 2)) s = s := by
  funext x α
  simp [reindex, koszulSign_one]

/-- The transposition of the places keeps test kernels. -/
theorem IsTestKernel.reindex_two {E : FieldBundle n M} [T2Space M] [IsManifold (𝓡 n) ∞ M]
    {t : Kernel E 2} (ht : IsTestKernel t) :
    IsTestKernel (reindex (Equiv.swap (0 : Fin 2) 1) t) := by
  refine ⟨ht.1.reindex _, HasCompactSupport.intro
    (ht.2.image (contMDiff_pow_comp (n := n) (r := ∞) (Equiv.swap (0 : Fin 2) 1)).continuous)
    fun x hx => funext fun α => ?_⟩
  have hs : x ∘ Equiv.swap (0 : Fin 2) 1 ∉ tsupport t := fun h =>
    hx ⟨_, h, funext fun i => by simp [Function.comp]⟩
  simp [reindex, image_eq_zero_of_notMem_tsupport hs]

/-- The composite of operators on the fields is one, the degrees adding. -/
theorem IsFieldOperator.comp_op {E : FieldBundle n M} {d e : ℤ} {A B : FieldOp E}
    (hA : IsFieldOperator d A) (hB : IsFieldOperator e B) :
    IsFieldOperator (d + e) fun u => A (B u) := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  obtain ⟨r', hr'⟩ := hB.isDiffOp
  exact ⟨⟨_, hr.comp hr'⟩, fun u hu => congrArg A (hB.apply_projectField u hu),
    fun u hu => hA.projectField_apply _ (hr'.contMDiff_apply u hu),
    fun u hu a x h => hA.apply_eq_zero _ (hr'.contMDiff_apply u hu) a x fun y c hc =>
      hB.apply_eq_zero u hu c y fun z b hb => h z b (by omega)⟩

/-- The sum of operators on the fields of one degree is one. -/
theorem IsFieldOperator.add_op {E : FieldBundle n M} {d : ℤ} {A B : FieldOp E}
    (hA : IsFieldOperator d A) (hB : IsFieldOperator d B) :
    IsFieldOperator d fun u => A u + B u := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  obtain ⟨r', hr'⟩ := hB.isDiffOp
  refine ⟨⟨_, hr.add hr'⟩, fun u hu => ?_, fun u hu => ?_, fun u hu a x h => ?_⟩
  · simp only [hA.apply_projectField u hu, hB.apply_projectField u hu]
  · funext x
    simp only [FieldBundle.projectField, Pi.add_apply, Matrix.mulVec_add]
    exact congrArg₂ (· + ·) (congrFun (hA.projectField_apply u hu) x)
      (congrFun (hB.projectField_apply u hu) x)
  · simp [hA.apply_eq_zero u hu a x h, hB.apply_eq_zero u hu a x h]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ Ψ : Parametrix G}
  {P P' K K' : Kernel T.bundle 2}

omit [SecondCountableTopology M] in
/-- The transpose of the gauge fixing operator has degree one. -/
theorem GaugeFixing.isFieldOperator_transpose (G : GaugeFixing T) :
    IsFieldOperator 1 (BVTheory.transpose T.density G.op) := by
  simpa using G.isFieldOperator.isFieldOperator_transpose T.isSmoothPositiveDensity

omit [SecondCountableTopology M] in
/-- The transpose of the differential has degree minus one. -/
theorem ClassicalTheory.isFieldOperator_transpose (T : ClassicalTheory n M) :
    IsFieldOperator (-1) (BVTheory.transpose T.density T.differential) :=
  T.isEllipticComplex.isFieldOperator.isFieldOperator_transpose T.isSmoothPositiveDensity

omit [SecondCountableTopology M] in
/-- The propagator is a form on test kernels. -/
theorem isTestFunctional_propagator (Φ : Parametrix G) : IsTestFunctional (propagator Φ) := by
  have h := Φ.2.isDistribution.isTestFunctional
  have e : propagator Φ = (1 / 2 : ℝ) •
      ((fun t => Φ.1 (applyAt 1 (BVTheory.transpose T.density G.op) 0 t)) +
        fun t => Φ.1 (applyAt 1 (BVTheory.transpose T.density G.op) 1 t)) := by
    funext t
    simp [propagator, Fin.sum_univ_two]
  rw [e]
  exact ((h.comp_applyAt G.isFieldOperator_transpose 1 0).add
    (h.comp_applyAt G.isFieldOperator_transpose 1 1)).const_smul _

omit [SecondCountableTopology M] in
/-- The propagator is symmetric. -/
theorem propagator_reindex (Φ : Parametrix G) {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    propagator Φ (reindex (Equiv.swap (0 : Fin 2) 1) t) = propagator Φ t := by
  have hA := G.isFieldOperator_transpose
  have h0 := reindex_swap_applyAt (d' := 1) hA (fun _ => rfl) ht.1
  have h1 := reindex_swap_applyAt (d' := 1) hA (fun _ => rfl) (ht.1.reindex (Equiv.swap (0 : Fin 2) 1))
  rw [reindex_swap_reindex_swap] at h1
  simp only [propagator, Fin.sum_univ_two]
  rw [← h0, Φ.2.isSymmetric _ _ (hA.isTestKernel_applyAt 1 0 ht), ← h1,
    Φ.2.isSymmetric _ _ (hA.isTestKernel_applyAt 1 0 ht.reindex_two)]
  ring

omit [SecondCountableTopology M] in
/-- The propagator vanishes away from the support of the parametrix. -/
theorem propagator_eq_zero_of_disjoint (Φ : Parametrix G) {t : Kernel T.bundle 2}
    (ht : IsTestKernel t) (hd : Disjoint (tsupport t) (distSupport Φ.1)) :
    propagator Φ t = 0 := by
  have hA := G.isFieldOperator_transpose
  simp only [propagator]
  rw [Finset.sum_eq_zero, mul_zero]
  exact fun i _ => Φ.2.isDistribution.isTestFunctional.apply_of_disjoint
    (hA.isTestKernel_applyAt 1 i ht) (hd.mono_left (hA.tsupport_applyAt 1 i ht.1))

omit [SecondCountableTopology M] in
/-- The propagator kills the arrays without components in degree zero. -/
theorem propagator_eq_zero_of_degree (Φ : Parametrix G) {t : Kernel T.bundle 2}
    (ht : IsTestKernel t) (h : ∀ x α, T.bundle.wordDegree α = 0 → t x α = 0) :
    propagator Φ t = 0 := by
  have hA := G.isFieldOperator_transpose
  simp only [propagator]
  rw [Finset.sum_eq_zero, mul_zero]
  exact fun i _ => Φ.2.isOfDegree _ (hA.isTestKernel_applyAt 1 i ht) fun x α hα =>
    hA.applyAt_apply_eq_zero 1 i ht.1 h x α (by omega)

omit [SecondCountableTopology M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] [T2Space M] in
/-- The kernel of the identity is symmetric. -/
theorem diagonalIntegral_reindex (t : Kernel T.bundle 2) :
    diagonalIntegral T.density T.coevaluation (reindex (Equiv.swap (0 : Fin 2) 1) t) =
      diagonalIntegral T.density T.coevaluation t := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [reindex_swap_apply, T.toPairedBundle.coevaluation_swap x b a]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h : T.bundle.degree a + T.bundle.degree b = 1
  · have he : Even (T.bundle.degree a * T.bundle.degree b) := by
      rcases Int.even_or_odd (T.bundle.degree a) with ha | ha
      · exact ha.mul_right _
      · exact (show T.bundle.degree b = 1 - T.bundle.degree a by omega) ▸
          (odd_one.sub_odd ha).mul_left _
    rw [he.neg_one_zpow, one_mul]
  · rw [T.toPairedBundle.coevaluation_eq_zero x (by omega)]
    simp

omit [SecondCountableTopology M] in
/-- The Laplacian of a gauge fixing and its transpose have degree zero. -/
theorem GaugeFixing.isFieldOperator_laplacian (G : GaugeFixing T) :
    IsFieldOperator 0 G.laplacian ∧
      IsFieldOperator 0 (BVTheory.transpose T.density G.laplacian) := by
  have h1 : IsFieldOperator 0 (fun u => T.differential (G.op u)) := by
    simpa using T.isEllipticComplex.isFieldOperator.comp_op G.isFieldOperator
  have h2 : IsFieldOperator 0 (fun u => G.op (T.differential u)) := by
    simpa using G.isFieldOperator.comp_op T.isEllipticComplex.isFieldOperator
  have h : IsFieldOperator 0 G.laplacian := h1.add_op h2
  exact ⟨h, by simpa using h.isFieldOperator_transpose T.isSmoothPositiveDensity⟩

omit [SecondCountableTopology M] in
/-- A symmetric functional sees the transposed Laplacian in the second place as in the first. -/
theorem apply_laplacianTranspose_one (Φ : Parametrix G) {t : Kernel T.bundle 2}
    (ht : IsTestKernel t) :
    Φ.1 (applyAt 0 (BVTheory.transpose T.density G.laplacian) 1 t) =
      Φ.1 (applyAt 0 (BVTheory.transpose T.density G.laplacian) 0
        (reindex (Equiv.swap (0 : Fin 2) 1) t)) := by
  have hlap := G.isFieldOperator_laplacian.2
  have h := reindex_swap_applyAt (d' := 0) hlap (fun _ => rfl) ht.reindex_two.1
  rw [reindex_swap_reindex_swap] at h
  rw [← h, Φ.2.isSymmetric _ _ (hlap.isTestKernel_applyAt 0 0 ht.reindex_two)]

omit [SecondCountableTopology M] in
/-- **The differential of the propagator**: the kernel of the identity and the symmetrised
defect. -/
theorem sum_propagator_applyAt (Φ : Parametrix G) {k : Kernel T.bundle 2}
    (hk : ∀ t, IsTestKernel t → Φ.1 (applyAt 0 (BVTheory.transpose T.density G.laplacian) 0 t) -
      diagonalIntegral T.density T.coevaluation t = kernelIntegral T.density k t)
    {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    ∑ j, propagator Φ (applyAt 1 (BVTheory.transpose T.density T.differential) j t) =
      diagonalIntegral T.density T.coevaluation t + (1 / 2 : ℝ) * (kernelIntegral T.density k t +
        kernelIntegral T.density k (reindex (Equiv.swap (0 : Fin 2) 1) t)) := by
  have hμ := T.isSmoothPositiveDensity
  have hB := T.isFieldOperator_transpose
  have hA := G.isFieldOperator_transpose
  have hΦ := Φ.2.isDistribution.isTestFunctional
  set B := BVTheory.transpose T.density T.differential
  set A := BVTheory.transpose T.density G.op
  set D := BVTheory.transpose T.density G.laplacian
  obtain ⟨r, hr⟩ := T.isEllipticComplex.isFieldOperator.isDiffOp
  obtain ⟨r', hr'⟩ := G.isFieldOperator.isDiffOp
  have hD : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u →
      D u = A (B u) + B (A u) := fun u hu =>
    ((hr.comp hr').transpose_add_apply hμ (hr'.comp hr) hu).trans
      (congrArg₂ (· + ·) (hr.transpose_comp_apply hμ hr' hu) (hr'.transpose_comp_apply hμ hr hu))
  have hDt : ∀ i, IsTestKernel (applyAt 0 D i t) ∧
      applyAt 1 A i (applyAt 1 B i t) + applyAt 1 B i (applyAt 1 A i t) = applyAt 0 D i t := by
    intro i
    have e : applyAt 1 A i (applyAt 1 B i t) + applyAt 1 B i (applyAt 1 A i t) =
        applyAt 0 D i t := by
      rw [applyAt_one_applyAt_one hA hB i ht.1, applyAt_one_applyAt_one hB hA i ht.1,
        applyAt_congr_op (A := D) (B := fun u => A (B u) + B (A u)) hD 0 i ht.1]
      funext x α
      simp [applyAt]
    exact ⟨e ▸ (hA.isTestKernel_applyAt 1 i (hB.isTestKernel_applyAt 1 i ht)).add
      (hB.isTestKernel_applyAt 1 i (hA.isTestKernel_applyAt 1 i ht)), e⟩
  have hAB : ∀ i j, IsTestKernel (applyAt 1 A i (applyAt 1 B j t)) := fun i j =>
    hA.isTestKernel_applyAt 1 i (hB.isTestKernel_applyAt 1 j ht)
  have hBA : ∀ i j, IsTestKernel (applyAt 1 B i (applyAt 1 A j t)) := fun i j =>
    hB.isTestKernel_applyAt 1 i (hA.isTestKernel_applyAt 1 j ht)
  -- the parametrix is closed
  have c : ∀ j, Φ.1 (applyAt 1 B 0 (applyAt 1 A j t)) + Φ.1 (applyAt 1 B 1 (applyAt 1 A j t)) = 0 :=
    fun j => by simpa [Fin.sum_univ_two] using Φ.2.closed _ (hA.isTestKernel_applyAt 1 j ht)
  have a01 : Φ.1 (applyAt 1 A 0 (applyAt 1 B 1 t)) = -Φ.1 (applyAt 1 B 1 (applyAt 1 A 0 t)) := by
    rw [hA.applyAt_applyAt_two hB odd_one ht.1, ← neg_one_smul ℝ, hΦ.map_smul _ _ (hBA 1 0),
      neg_one_mul]
  have a10 : Φ.1 (applyAt 1 A 1 (applyAt 1 B 0 t)) = -Φ.1 (applyAt 1 B 0 (applyAt 1 A 1 t)) := by
    rw [show applyAt 1 A 1 (applyAt 1 B 0 t) = -applyAt 1 B 0 (applyAt 1 A 1 t) by
      rw [hB.applyAt_applyAt_two hA (by decide) ht.1, neg_neg], ← neg_one_smul ℝ,
      hΦ.map_smul _ _ (hBA 0 1), neg_one_mul]
  have hd : ∀ i, Φ.1 (applyAt 1 A i (applyAt 1 B i t)) + Φ.1 (applyAt 1 B i (applyAt 1 A i t)) =
      Φ.1 (applyAt 0 D i t) := fun i => by rw [← hΦ.map_add _ _ (hAB i i) (hBA i i), (hDt i).2]
  have hσ := ht.reindex_two
  have e1 : Φ.1 (applyAt 0 D 1 t) =
      Φ.1 (applyAt 0 D 0 (reindex (Equiv.swap (0 : Fin 2) 1) t)) :=
    apply_laplacianTranspose_one Φ ht
  have k0 := hk t ht
  have k1 := hk _ hσ
  rw [diagonalIntegral_reindex] at k1
  simp only [propagator, Fin.sum_univ_two]
  rw [show BVTheory.transpose T.density G.op = A from rfl, a01, a10]
  linear_combination (1 / 2 : ℝ) * (hd 0) + (1 / 2 : ℝ) * (hd 1) - (1 / 2 : ℝ) * (c 0) -
    (1 / 2 : ℝ) * (c 1) + (1 / 2 : ℝ) * e1 + (1 / 2 : ℝ) * k0 + (1 / 2 : ℝ) * k1

/-- **The regularised kernel exists.** -/
theorem exists_isRegularisedKernel (Φ : Parametrix G) : ∃ K, IsRegularisedKernel Φ K := by
  have hμ := T.isSmoothPositiveDensity
  obtain ⟨k, hk, hkt⟩ := Φ.2.exists_smooth
  refine ⟨(-(1 / 2) : ℝ) • (k + reindex (Equiv.swap (0 : Fin 2) 1) k),
    (hk.add (hk.reindex _)).const_smul _, fun t ht => ?_⟩
  rw [sum_propagator_applyAt Φ hkt ht, kernelIntegral_smul_left,
    kernelIntegral_add_left hμ hk (hk.reindex _) ht, kernelIntegral_reindex hμ hk ht]
  ring

omit [IsManifold (𝓡 n) ∞ M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] in
/-- The functional of the zero kernel. -/
theorem kernelIntegral_zero_left {E : FieldBundle n M} {μ : Measure M} (t : Kernel E 2) :
    kernelIntegral μ (0 : Kernel E 2) t = 0 := by
  simp [kernelIntegral]

/-- A smooth kernel whose functional vanishes on the arrays supported off a closed set is
supported in it. -/
theorem tsupport_subset_of_kernelIntegral_eq_zero {E : FieldBundle n M} {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) {Q : Kernel E 2} (hQ : IsSmoothKernel Q)
    {S : Set (Fin 2 → M)} (hS : IsClosed S)
    (h : ∀ t, IsTestKernel t → Disjoint (tsupport t) S → kernelIntegral μ Q t = 0) :
    tsupport Q ⊆ S :=
  closure_minimal (fun _ hx => by_contra fun hn => hx
    (eqOn_of_kernelIntegral_eq hμ hQ isSmoothKernel_zero hS.isOpen_compl
      (fun t ht hts => (h t ht (disjoint_left.2 fun _ hy hyS => hts hy hyS)).trans
        (kernelIntegral_zero_left t).symm) hn)) hS

/-- The difference of two propagators is supported in the supports of the parametrices. -/
theorem IsPropagatorDifference.tsupport_subset (h : IsPropagatorDifference Φ Ψ P) :
    tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1 :=
  tsupport_subset_of_kernelIntegral_eq_zero T.isSmoothPositiveDensity h.1
    ((isClosed_distSupport _).union (isClosed_distSupport _)) fun t ht hd => by
    rw [← h.2 t ht, propagator_eq_zero_of_disjoint Φ ht (hd.mono_right subset_union_left),
      propagator_eq_zero_of_disjoint Ψ ht (hd.mono_right subset_union_right), sub_zero]

/-- It is symmetric. -/
theorem IsPropagatorDifference.reindex_eq (h : IsPropagatorDifference Φ Ψ P)
    (π : Equiv.Perm (Fin 2)) : reindex π P = P := by
  rcases perm_two_eq π with rfl | rfl
  · exact reindex_one_two P
  · refine eq_of_kernelIntegral_eq T.isSmoothPositiveDensity (h.1.reindex _) h.1 fun t ht => ?_
    rw [kernelIntegral_reindex T.isSmoothPositiveDensity h.1 ht, ← h.2 _ ht.reindex_two, ← h.2 t ht,
      propagator_reindex Φ ht, propagator_reindex Ψ ht]

/-- Its values are fields. -/
theorem IsPropagatorDifference.projectKernel_eq (h : IsPropagatorDifference Φ Ψ P) :
    T.bundle.projectKernel P = P := by
  refine eq_of_kernelIntegral_eq T.isSmoothPositiveDensity h.1.projectKernel h.1 fun t ht => ?_
  rw [kernelIntegral_projectKernel, ← h.2 _ ht.projectKernel, ← h.2 t ht,
    (isTestFunctional_propagator Φ).apply_projectKernel t ht,
    (isTestFunctional_propagator Ψ).apply_projectKernel t ht]

/-- It has degree zero. -/
theorem IsPropagatorDifference.apply_of_wordDegree_ne (h : IsPropagatorDifference Φ Ψ P)
    (x : Fin 2 → M) {α : Fin 2 → Fin T.bundle.size} (hα : T.bundle.wordDegree α ≠ 0) :
    P x α = 0 :=
  apply_eq_zero_of_kernelIntegral_degree T.isSmoothPositiveDensity h.1 (fun t ht ht0 => by
    rw [← h.2 t ht, propagator_eq_zero_of_degree Φ ht ht0, propagator_eq_zero_of_degree Ψ ht ht0,
      sub_zero]) x hα

/-- The regularised kernel is supported on the diagonal and the support of the parametrix. -/
theorem IsRegularisedKernel.tsupport_subset (h : IsRegularisedKernel Φ K) :
    tsupport K ⊆ {x | x 0 = x 1} ∪ distSupport Φ.1 := by
  have hB := T.isFieldOperator_transpose
  refine tsupport_subset_of_kernelIntegral_eq_zero T.isSmoothPositiveDensity h.1
    ((isClosed_eq (continuous_apply 0) (continuous_apply 1)).union (isClosed_distSupport _))
    fun t ht hd => ?_
  rw [← h.2 t ht, Finset.sum_eq_zero (fun j _ => propagator_eq_zero_of_disjoint Φ
      (hB.isTestKernel_applyAt 1 j ht)
      ((hd.mono_right subset_union_right).mono_left (hB.tsupport_applyAt 1 j ht.1))), sub_zero]
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
  simp [image_eq_zero_of_notMem_tsupport (f := t) fun hm =>
    disjoint_left.1 hd hm (.inl (show ![x, x] 0 = ![x, x] 1 from rfl))]

/-- The regularised kernel has proper support. -/
theorem IsRegularisedKernel.isProper {Φ : Parametrix G} {K : Kernel T.bundle 2}
    (h : IsRegularisedKernel Φ K) (j : Fin 2) (C : Set M) (hC : IsCompact C) :
    IsCompact (tsupport K ∩ {x | x j ∈ C}) := by
  refine ((hC.image (continuous_pi (f := fun a : M => fun _ : Fin 2 => a) fun _ =>
    continuous_id)).union (Φ.2.hasProperSupport j C hC)).of_isClosed_subset
    ((isClosed_tsupport K).inter (hC.isClosed.preimage (continuous_apply j))) fun x hx => ?_
  rcases h.tsupport_subset hx.1 with hd | hs
  · refine .inl ⟨x j, hx.2, funext fun a => ?_⟩
    have hd' : x 0 = x 1 := hd
    fin_cases a <;> fin_cases j <;> simp [hd']
  · exact .inr ⟨hs, hx.2⟩

/-- A parametrix has one regularised kernel. -/
theorem IsRegularisedKernel.unique (h : IsRegularisedKernel Φ K) (h' : IsRegularisedKernel Φ K') :
    K = K' :=
  eq_of_kernelIntegral_eq T.isSmoothPositiveDensity h.1 h'.1 fun t ht =>
    (h.2 t ht).symm.trans (h'.2 t ht)

/-- It is symmetric. -/
theorem IsRegularisedKernel.reindex_eq (h : IsRegularisedKernel Φ K) (π : Equiv.Perm (Fin 2)) :
    reindex π K = K := by
  rcases perm_two_eq π with rfl | rfl
  · exact reindex_one_two K
  · have hμ := T.isSmoothPositiveDensity
    obtain ⟨k, -, hk⟩ := Φ.2.exists_smooth
    refine eq_of_kernelIntegral_eq hμ (h.1.reindex _) h.1 fun t ht => ?_
    rw [kernelIntegral_reindex hμ h.1 ht, ← h.2 _ ht.reindex_two, ← h.2 t ht,
      sum_propagator_applyAt Φ hk ht.reindex_two, sum_propagator_applyAt Φ hk ht,
      reindex_swap_reindex_swap, diagonalIntegral_reindex]
    ring

/-- Its values are fields. -/
theorem IsRegularisedKernel.projectKernel_eq (h : IsRegularisedKernel Φ K) :
    T.bundle.projectKernel K = K := by
  have hμ := T.isSmoothPositiveDensity
  have hB := T.isFieldOperator_transpose
  refine eq_of_kernelIntegral_eq hμ h.1.projectKernel h.1 fun t ht => ?_
  rw [kernelIntegral_projectKernel, ← h.2 _ ht.projectKernel, ← h.2 t ht,
    (isTestFunctional_diagonalIntegral hμ T.contMDiff_coevaluation
      T.coevaluation_eq).apply_projectKernel t ht]
  simp only [hB.projectKernel_applyAt 1 _ ht.1,
    (isTestFunctional_propagator Φ).apply_projectKernel _ (hB.isTestKernel_applyAt 1 _ ht)]

/-- It has degree one. -/
theorem IsRegularisedKernel.apply_of_wordDegree_ne (h : IsRegularisedKernel Φ K)
    (x : Fin 2 → M) {α : Fin 2 → Fin T.bundle.size} (hα : T.bundle.wordDegree α ≠ 1) :
    K x α = 0 := by
  have hB := T.isFieldOperator_transpose
  refine apply_eq_zero_of_kernelIntegral_degree T.isSmoothPositiveDensity h.1
    (fun t ht ht0 => ?_) x hα
  rw [← h.2 t ht, Finset.sum_eq_zero (fun j _ => propagator_eq_zero_of_degree Φ
      (hB.isTestKernel_applyAt 1 j ht) fun y β hβ =>
        hB.applyAt_apply_eq_zero 1 j ht.1 ht0 y β (by omega)), sub_zero]
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : T.bundle.degree a + T.bundle.degree b = 1
  · simp [ht0 ![y, y] ![a, b] (by simpa [FieldBundle.wordDegree, Fin.sum_univ_two] using hab)]
  · simp [T.toPairedBundle.coevaluation_eq_zero y hab]

/-- The sum over the places of the differential in the test kernel. -/
theorem kernelIntegral_sum_applyAt_differential {Q t : Kernel T.bundle 2} (hQ : IsSmoothKernel Q)
    (ht : IsTestKernel t) :
    kernelIntegral T.density (∑ j, applyAt 1 T.differential j Q) t =
      ∑ j, kernelIntegral T.density Q
        (applyAt 1 (BVTheory.transpose T.density T.differential) j t) := by
  have hμ := T.isSmoothPositiveDensity
  have hQf := T.isEllipticComplex.isFieldOperator
  simp only [Fin.sum_univ_two]
  rw [kernelIntegral_add_left hμ (hQf.isSmoothKernel_applyAt 1 0 hQ)
      (hQf.isSmoothKernel_applyAt 1 1 hQ) ht,
    (hQf.isTranspose_transpose hμ).kernelIntegral_applyAt hμ hQf T.isFieldOperator_transpose 1 0
      hQ ht,
    (hQf.isTranspose_transpose hμ).kernelIntegral_applyAt hμ hQf T.isFieldOperator_transpose 1 1
      hQ ht]

/-- The differential of the regularised kernels is zero. -/
theorem IsRegularisedKernel.sum_applyAt_differential (h : IsRegularisedKernel Φ K) :
    ∑ j, applyAt 1 T.differential j K = 0 := by
  have hμ := T.isSmoothPositiveDensity
  have hQ := T.isEllipticComplex.isFieldOperator
  have hB := T.isFieldOperator_transpose
  obtain ⟨r, hr⟩ := hQ.isDiffOp
  obtain ⟨-, hB', hpair⟩ := hr.transpose_spec hμ
  set B := BVTheory.transpose T.density T.differential with hBdef
  have hBB : ∀ v, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v → B (B v) = 0 := fun v hv => by
    refine eq_of_forall_test_integral_eq hμ (hB'.contMDiff_apply _ (hB'.contMDiff_apply v hv))
      contMDiff_const fun u hu huc => ?_
    rw [← hpair u _ hu huc (hB'.contMDiff_apply v hv), ← hpair _ v (hr.contMDiff_apply u hu)
      (huc.of_isClosed_subset (isClosed_tsupport _) (hr.tsupport_apply_subset hu)) hv,
      T.isEllipticComplex.apply_apply u hu]
    simp
  refine eq_of_kernelIntegral_eq hμ (isSmoothKernel_sum _ fun j _ =>
    hQ.isSmoothKernel_applyAt 1 j h.1) isSmoothKernel_zero fun t ht => ?_
  rw [kernelIntegral_zero_left, kernelIntegral_sum_applyAt_differential h.1 ht]
  rw [Finset.sum_congr rfl fun j _ => (h.2 _ (hB.isTestKernel_applyAt 1 j ht)).symm,
    Finset.sum_sub_distrib]
  rw [T.sum_diagonalIntegral_applyAt ht, zero_sub, neg_eq_zero]
  have hP := isTestFunctional_propagator Φ
  have hzero : ∀ i, applyAt 1 B i (applyAt 1 B i t) = (0 : Kernel T.bundle 2) := fun i => by
    rw [applyAt_one_applyAt_one hB hB i ht.1]
    funext x α
    rw [applyAt_eq, hBB _ (ht.1.contMDiff_slotField i x α)]
    simp
  simp only [Fin.sum_univ_two, ← hBdef, hzero, hP.map_zero]
  rw [hB.applyAt_applyAt_two hB (by decide) ht.1, ← neg_one_smul ℝ, hP.map_smul _ _
    (hB.isTestKernel_applyAt 1 1 (hB.isTestKernel_applyAt 1 0 ht))]
  ring

/-- Two regularised kernels differ by the differential of the propagator between them. -/
theorem IsRegularisedKernel.sub_eq (hK : IsRegularisedKernel Φ K)
    (hK' : IsRegularisedKernel Ψ K') (hP : IsPropagatorDifference Φ Ψ P) :
    K' - K = -∑ j, applyAt 1 T.differential j P := by
  have hμ := T.isSmoothPositiveDensity
  have hB := T.isFieldOperator_transpose
  have hS : IsSmoothKernel (∑ j, applyAt 1 T.differential j P) :=
    isSmoothKernel_sum _ fun j _ => T.isEllipticComplex.isFieldOperator.isSmoothKernel_applyAt 1 j hP.1
  have e : K' + ∑ j, applyAt 1 T.differential j P = K := by
    refine eq_of_kernelIntegral_eq hμ (hK'.1.add hS) hK.1 fun t ht => ?_
    rw [kernelIntegral_add_left hμ hK'.1 hS ht, kernelIntegral_sum_applyAt_differential hP.1 ht,
      ← hK'.2 t ht, ← hK.2 t ht]
    rw [Finset.sum_congr rfl fun j _ => (hP.2 _ (hB.isTestKernel_applyAt 1 j ht)).symm,
      Finset.sum_sub_distrib]
    ring
  rw [← e]
  abel

end BVTheory
