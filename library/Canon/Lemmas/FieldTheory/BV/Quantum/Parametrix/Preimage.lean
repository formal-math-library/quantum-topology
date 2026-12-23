/-
A form that the summed Laplacian takes to the kernel of an inverse of the Laplacian.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ApproximateInverse
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.DiagonalClosed
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.PlaceSum

/-!
# Parametrices from forms

If `L` inverts the Laplacian `D` composed with the coevaluation up to smoothing, then `L` is its
own transpose up to smoothing and `N = ½ L' Ω L` gives a symmetric form `R` of degree one with
`Δ R = L + smooth`, `Δ` the Laplacian summed over the places, and `δ R` smooth, `δ` the
differential.  Any symmetric form with these properties and proper support gives the parametrix
`δ γ R`, `γ` the gauge fixing operator.

## Main results

* `BVTheory.GaugeFixing.exists_squareInverse`: the maps `L` and `N`.
* `BVTheory.exists_parametrix_of_preimage`: the parametrix `δ γ R`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

section

variable {E : FieldBundle n M} {μ : Measure M} {N : FieldOp E}

/-- The form of an exchanging map has degree one. -/
theorem opForm_eq_zero_of_degree (hex : IsExchanging N) {t : Kernel E 2} (ht : IsTestKernel t)
    (h : ∀ x α, E.wordDegree α = 1 → t x α = 0) : opForm μ N t = 0 := by
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : E.degree a = E.degree b
  · refine mul_eq_zero_of_right _ ?_
    rw [applyAt_eq]
    refine mul_eq_zero_of_right _ ?_
    refine hex _ (ht.1.contMDiff_slotField 1 ![x, x] ![a, b]) _ _ fun y c hc => ?_
    refine h _ _ ?_
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    simp [FieldBundle.wordDegree, Fin.sum_univ_two]
    omega
  · simp [E.proj_eq_zero x a b hab]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]

/-- The form of a map of degree one that is its own transpose is symmetric. -/
theorem opForm_reindex (hμ : IsSmoothPositiveDensity n μ) (hN : IsTransposePair μ N N)
    {H : Functional E 2} (hH : ∀ t, IsTestKernel t → H t = opForm μ N t)
    (hex : IsExchanging N) {t : Kernel E 2} (ht : IsTestKernel t) :
    H (reindex (Equiv.swap (0 : Fin 2) 1) t) = H t := by
  rw [hH _ ht.reindex_two, hH t ht]
  have hR := isTestFunctional_opForm hμ hN.left
  refine hR.comp_reindex_swap.eq_of_forall_pairKernel hR (fun u v hu huc hv hvc => ?_) ht
  have hp := (isTestKernel_pairKernel hu huc hv hvc (E := E)).reindex_two
  have hq := isTestKernel_pairKernel hv hvc hu huc (E := E)
  have h0 := opForm_eq_zero_of_degree (μ := μ) hex (hp.add (hq.const_smul (-1))) fun x α hα => by
    have he : Even (E.degree (α 0) * E.degree (α 1)) := by
      simp only [FieldBundle.wordDegree, Fin.sum_univ_two] at hα
      rcases Int.even_or_odd (E.degree (α 0)) with ha | ha
      · exact ha.mul_right _
      · exact (show E.degree (α 1) = 1 - E.degree (α 0) by omega) ▸
          (odd_one.sub_odd ha).mul_left _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, reindex_swap_apply, he.neg_one_zpow]
    simp [pairKernel, mul_comm]
  rw [hR.map_add _ _ hp (hq.const_smul _), hR.map_smul _ _ hq, neg_one_mul,
    ← sub_eq_add_neg, sub_eq_zero] at h0
  rw [h0, opForm_pairKernel hN.left v hu, opForm_pairKernel hN.left u hv,
    ← hN.integral_eq u v hu huc hv hvc]
  exact integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => mul_comm _ _)

variable [SecondCountableTopology M]

/-- An operator in one place keeps forms with smooth kernels. -/
theorem HasSmoothKernel.placeSum {H : Functional E 2} (h : HasSmoothKernel μ H)
    (hμ : IsSmoothPositiveDensity n μ) {d : ℤ} {A : FieldOp E} (hA : IsFieldOperator d A) :
    HasSmoothKernel μ (BVTheory.placeSum (BVTheory.transpose μ A) H) :=
  let ⟨k, hk, hkt⟩ := h
  ⟨∑ j, applyAt 1 A j k, isSmoothKernel_sum _ fun j _ => hA.isSmoothKernel_applyAt 1 j hk,
    fun _ ht => placeSum_eq_kernelIntegral hμ hA hk (fun s hs _ => hkt s hs) ht (subset_univ _)⟩

end

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] [SecondCountableTopology M]
  {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- **A form with a smooth image under the summed Laplacian has a smooth kernel.** -/
theorem hasSmoothKernel_of_sum_laplacian {H : Functional T.bundle 2} (hH : IsTestFunctional H)
    (h : HasSmoothKernel T.density fun t =>
      ∑ i, H (applyAt 0 (BVTheory.transpose T.density G.laplacian) i t)) :
    HasSmoothKernel T.density H := by
  have hμ := T.isSmoothPositiveDensity
  obtain ⟨k, hk, hkt⟩ := h
  obtain ⟨g, hg, hgt⟩ := hH.exists_contMDiffOn_of_sum_laplacian (G := G) isOpen_univ
    hk.contMDiffOn fun t ht _ => by rw [← kernelIntegral_eq_integral_pi hμ hk ht]; exact hkt t ht
  have hgs : IsSmoothKernel g := contMDiffOn_univ.1 hg
  exact ⟨g, hgs, fun t ht => by
    rw [kernelIntegral_eq_integral_pi hμ hgs ht]; exact hgt t ht (subset_univ _)⟩

omit [SecondCountableTopology M] in
/-- The summed Laplacian of the form of a map. -/
theorem sum_laplacian_opForm {A : FieldOp T.bundle} (hA : IsProperFieldMap A)
    {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    ∑ i, opForm T.density A (applyAt 0 (BVTheory.transpose T.density G.laplacian) i t) =
      opForm T.density (G.laplacian ∘ A : FieldOp T.bundle) t +
        opForm T.density (A ∘ BVTheory.transpose T.density G.laplacian : FieldOp T.bundle) t := by
  have hμ := T.isSmoothPositiveDensity
  have hD := G.isFieldOperator_laplacian.1.isTransposePair_transpose hμ
  rw [Fin.sum_univ_two, opForm_applyAt_zero hμ hA hD.symm ht,
    opForm_applyAt_one hμ hA hD.right ht]

variable (G) in
/-- **The maps `L` and `N`**: `L` inverts the Laplacian up to smoothing, the summed Laplacian
takes the symmetric form of `N` to that of `L` up to smoothing, and its differential is smooth. -/
theorem GaugeFixing.exists_squareInverse :
    ∃ L N : FieldOp T.bundle, IsProperFieldMap L ∧ IsTransposePair T.density N N ∧
      IsExchanging N ∧
      HasSmoothKernel T.density (fun t => opForm T.density L
        (applyAt 0 (BVTheory.transpose T.density G.laplacian) 0 t) -
          diagonalIntegral T.density T.coevaluation t) ∧
      HasSmoothKernel T.density (fun t =>
        ∑ i, opForm T.density L (applyAt 0 (BVTheory.transpose T.density G.laplacian) i t) -
          2 * diagonalIntegral T.density T.coevaluation t) ∧
      HasSmoothKernel T.density (fun t =>
        ∑ i, opForm T.density N (applyAt 0 (BVTheory.transpose T.density G.laplacian) i t) -
          opForm T.density L t) ∧
      HasSmoothKernel T.density
        (placeSum (BVTheory.transpose T.density T.differential) (opForm T.density N)) := by
  have hμ := T.isSmoothPositiveDensity
  obtain ⟨L, L', hL, hex, hex', hdef⟩ := G.exists_approximateInverse
  have hDf := G.isFieldOperator_laplacian
  have hD := hDf.1.isTransposePair_transpose hμ
  have hC := isTransposePair_coevaluationMap (T := T)
  have hΩ := isTransposePair_pairingMap (T := T)
  set D' := BVTheory.transpose T.density G.laplacian with hD'def
  have hΩL : IsTransposePair T.density (pairingMap T ∘ L : FieldOp T.bundle)
      (L' ∘ pairingMap T : FieldOp T.bundle) := hΩ.comp hL
  have hE : IsTransposePair T.density
      (G.laplacian ∘ L + (-1 : ℝ) • coevaluationMap T : FieldOp T.bundle)
      (L' ∘ D' + (-1 : ℝ) • coevaluationMap T : FieldOp T.bundle) :=
    (hD.comp hL).add hμ (hC.const_smul _)
  set E₁ : FieldOp T.bundle := G.laplacian ∘ L + (-1 : ℝ) • coevaluationMap T with hE₁
  set E₁' : FieldOp T.bundle := L' ∘ D' + (-1 : ℝ) • coevaluationMap T with hE₁'
  have hdef' : HasSmoothKernel T.density (opForm T.density E₁') :=
    hdef.opForm_transpose hμ hE
  -- `L` is its own transpose up to smoothing
  have hS : IsTransposePair T.density (L' + (-1 : ℝ) • L : FieldOp T.bundle)
      (L + (-1 : ℝ) • L' : FieldOp T.bundle) := hL.symm.add hμ (hL.const_smul _)
  set S : FieldOp T.bundle := L' + (-1 : ℝ) • L with hSdef
  set X : FieldOp T.bundle := L' ∘ pairingMap T with hXdef
  set Y : FieldOp T.bundle := pairingMap T ∘ L with hYdef
  have hXE : HasSmoothKernel T.density (opForm T.density (X ∘ E₁ : FieldOp T.bundle)) :=
    hdef.opForm_comp_left hμ hE.left hΩL.symm
  have hEY : HasSmoothKernel T.density (opForm T.density (E₁' ∘ Y : FieldOp T.bundle)) :=
    hdef'.opForm_comp_right hμ hE.right hΩL
  have hneg : ∀ {w : M → Fin T.bundle.size → ℝ},
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ w →
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ ((-1 : ℝ) • w) := fun hw =>
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul hw
  have hSk : HasSmoothKernel T.density (opForm T.density S) := by
    refine (hEY.add hμ (hXE.const_smul (-1))).congr fun t ht => ?_
    have hXE' := hΩL.symm.left.comp hE.left
    have hEY' := hE.right.comp hΩL.left
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← opForm_smul hμ hXE' (-1) ht,
      ← opForm_add hμ hEY' (hXE'.const_smul _) ht]
    refine opForm_congr hμ hS.left (hEY'.add (hXE'.const_smul _)) (fun u hu => ?_) ht
    have hLu := hL.left.contMDiff_apply hu
    have hDLu := hD.left.contMDiff_apply hLu
    have hCu := hC.left.contMDiff_apply hu
    have hmu : ∀ {w : M → Fin T.bundle.size → ℝ},
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ w →
          X (G.laplacian (L u) + (-1 : ℝ) • w) = X (G.laplacian (L u)) + (-1 : ℝ) • X w :=
      fun {w} hw => by
        rw [hΩL.symm.left.map_add _ _ hDLu (hneg hw), hΩL.symm.left.map_smul _ _ hw]
    simp only [Pi.add_apply, Pi.smul_apply, comp_apply, hE₁', hE₁, hSdef, hmu hCu]
    simp only [hXdef, hYdef, comp_apply, hD'def, G.transpose_laplacian_pairingMap hLu,
      coevaluationMap_pairingMap, hL.left.projectField_apply u hu, pairingMap_coevaluationMap,
      hL.right.apply_projectField u hu]
    funext x a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- the form of `N`
  let N : FieldOp T.bundle := (1 / 2 : ℝ) • (L' ∘ pairingMap T ∘ L : FieldOp T.bundle)
  have hN₀ : IsTransposePair T.density (L' ∘ pairingMap T ∘ L : FieldOp T.bundle)
      (L' ∘ pairingMap T ∘ L : FieldOp T.bundle) := hL.symm.comp hΩL
  have hN : IsTransposePair T.density N N := hN₀.const_smul _
  have hexN : IsExchanging N :=
    (hex'.comp_comp isExchanging_pairingMap hex hΩ.left hL.left).const_smul _
  -- its image under the Laplacian in one place
  have hDN : IsTransposePair T.density
      (G.laplacian ∘ N + (-(1 / 2) : ℝ) • L : FieldOp T.bundle)
      (N ∘ D' + (-(1 / 2) : ℝ) • L' : FieldOp T.bundle) :=
    (hD.comp hN).add hμ (hL.const_smul _)
  have hSY := hS.comp hΩL
  have hDSY : HasSmoothKernel T.density
      (opForm T.density (G.laplacian ∘ (S ∘ Y) : FieldOp T.bundle)) :=
    (hSk.opForm_comp_right hμ hS.left hΩL).opForm_comp_left hμ hSY.left hD
  have hE₁Y : HasSmoothKernel T.density (opForm T.density (E₁ ∘ Y : FieldOp T.bundle)) :=
    hdef.opForm_comp_right hμ hE.left hΩL
  have hDNk : HasSmoothKernel T.density
      (opForm T.density (G.laplacian ∘ N + (-(1 / 2) : ℝ) • L : FieldOp T.bundle)) := by
    have h1 := hD.left.comp hSY.left
    have h2 := hE.left.comp hΩL.left
    refine ((hDSY.add hμ hE₁Y).const_smul (1 / 2)).congr fun t ht => ?_
    rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, ← opForm_add hμ h1 h2 ht,
      ← opForm_smul hμ (h1.add h2) (1 / 2) ht]
    refine opForm_congr hμ hDN.left ((h1.add h2).const_smul _) (fun u hu => ?_) ht
    have hLu := hL.left.contMDiff_apply hu
    have hYu := hΩL.left.contMDiff_apply hu
    have hL'Yu := hL.right.contMDiff_apply hYu
    have hLYu := hL.left.contMDiff_apply hYu
    have e1 : G.laplacian (S (Y u)) = G.laplacian (L' (Y u)) +
        (-1 : ℝ) • G.laplacian (L (Y u)) := by
      rw [show S (Y u) = L' (Y u) + (-1 : ℝ) • L (Y u) from rfl,
        hD.left.map_add _ _ hL'Yu (hneg hLYu),
        hD.left.map_smul _ _ hLYu]
    have e2 : G.laplacian (N u) = (1 / 2 : ℝ) • G.laplacian (L' (Y u)) :=
      hD.left.map_smul _ _ hL'Yu
    have e3 : coevaluationMap T (Y u) = L u := by
      rw [hYdef, comp_apply, coevaluationMap_pairingMap, hL.left.projectField_apply u hu]
    simp only [Pi.add_apply, Pi.smul_apply, comp_apply, hE₁, e1, e2, e3]
    funext x a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hND : HasSmoothKernel T.density
      (opForm T.density (N ∘ D' + (-(1 / 2) : ℝ) • L' : FieldOp T.bundle)) :=
    hDNk.opForm_transpose hμ hDN
  have hLN := hD.left.comp hN.left
  have hND' := hN.left.comp hD.right
  -- the summed Laplacian
  have hΔN : HasSmoothKernel T.density (fun t =>
      ∑ i, opForm T.density N (applyAt 0 D' i t) - opForm T.density L t) := by
    refine ((hDNk.add hμ hND).add hμ (hSk.const_smul (1 / 2))).congr fun t ht => ?_
    rw [sum_laplacian_opForm hN.left ht, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      opForm_add hμ hLN (hL.left.const_smul _) ht, opForm_add hμ hND' (hL.right.const_smul _) ht,
      hSdef, opForm_add hμ hL.right (hL.left.const_smul _) ht,
      opForm_smul hμ hL.left _ ht, opForm_smul hμ hL.left _ ht, opForm_smul hμ hL.right _ ht]
    ring
  have hdefect : HasSmoothKernel T.density (fun t => opForm T.density L (applyAt 0 D' 0 t) -
      diagonalIntegral T.density T.coevaluation t) := by
    refine hdef.congr fun t ht => ?_
    rw [opForm_applyAt_zero hμ hL.left hD.symm ht, diagonalIntegral_eq_opForm ht, hE₁,
      opForm_add hμ (hD.left.comp hL.left) (hC.left.const_smul _) ht,
      opForm_smul hμ hC.left _ ht]
    ring
  have hB := T.isFieldOperator_transpose
  have hQ := T.isEllipticComplex.isFieldOperator
  have hSD' : HasSmoothKernel T.density (opForm T.density (S ∘ D' : FieldOp T.bundle)) :=
    hSk.opForm_comp_right hμ hS.left hD.symm
  have hLD' := hL.left.comp hD.right
  have hL'D' := hL.right.comp hD.right
  have hΔL : HasSmoothKernel T.density (fun t =>
      ∑ i, opForm T.density L (applyAt 0 D' i t) -
        2 * diagonalIntegral T.density T.coevaluation t) := by
    refine ((hdef.add hμ hdef').add hμ (hSD'.const_smul (-1))).congr fun t ht => ?_
    have eS : opForm T.density (S ∘ D' : FieldOp T.bundle) t =
        opForm T.density (L' ∘ D' : FieldOp T.bundle) t -
          opForm T.density (L ∘ D' : FieldOp T.bundle) t := by
      rw [show (S ∘ D' : FieldOp T.bundle) =
          (L' ∘ D' + (-1 : ℝ) • (L ∘ D') : FieldOp T.bundle) from rfl,
        opForm_add hμ hL'D' (hLD'.const_smul _) ht, opForm_smul hμ hLD' _ ht]
      ring
    rw [sum_laplacian_opForm hL.left ht, diagonalIntegral_eq_opForm ht, Pi.add_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, eS, hE₁, hE₁',
      opForm_add hμ (hD.left.comp hL.left) (hC.left.const_smul _) ht,
      opForm_add hμ hL'D' (hC.left.const_smul _) ht, opForm_smul hμ hC.left _ ht]
    ring
  refine ⟨L, N, hL.left, hN, hexN, hdefect, hΔL, hΔN, ?_⟩
  -- closedness up to smoothing
  have hLt := isTestFunctional_opForm hμ hL.left
  have hδL : HasSmoothKernel T.density
      (placeSum (BVTheory.transpose T.density T.differential) (opForm T.density L)) := by
    refine hasSmoothKernel_of_sum_laplacian (G := G) (isTestFunctional_placeSum hB hLt) ?_
    refine (hΔL.placeSum hμ hQ).congr fun t ht => ?_
    rw [sum_laplacian_placeSum_differential hLt ht]
    simp only [placeSum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [T.sum_diagonalIntegral_applyAt ht]
    simp [hD'def]
  have hNt := isTestFunctional_opForm hμ hN.left
  refine hasSmoothKernel_of_sum_laplacian (G := G) (isTestFunctional_placeSum hB hNt) ?_
  refine ((hΔN.placeSum hμ hQ).add hμ hδL).congr fun t ht => ?_
  rw [sum_laplacian_placeSum_differential hNt ht]
  simp only [placeSum, Pi.add_apply, Finset.sum_sub_distrib, hD'def]
  ring

/-- **Parametrices from forms.**  A symmetric form `R` of degree one supported in a set with
proper projections, with `Δ R = L + smooth` and `δ R` smooth, gives the parametrix `δ γ R`. -/
theorem exists_parametrix_of_preimage {L : Functional T.bundle 2} {R : Functional T.bundle 2}
    (hR : IsTestFunctional R)
    (hdeg : ∀ t, IsTestKernel t → (∀ x α, T.bundle.wordDegree α = 1 → t x α = 0) → R t = 0)
    (hsym : ∀ t, IsTestKernel t → R (reindex (Equiv.swap (0 : Fin 2) 1) t) = R t)
    {S : Set (Fin 2 → M)} (hS : IsClosed S)
    (hSp : ∀ j C, IsCompact C → IsCompact (S ∩ {x | x j ∈ C}))
    (hRS : ∀ t, IsTestKernel t → Disjoint (tsupport t) S → R t = 0)
    (hdefect : HasSmoothKernel T.density (fun t =>
      L (applyAt 0 (BVTheory.transpose T.density G.laplacian) 0 t) -
        diagonalIntegral T.density T.coevaluation t))
    (hΔR : HasSmoothKernel T.density (fun t =>
      ∑ i, R (applyAt 0 (BVTheory.transpose T.density G.laplacian) i t) - L t))
    (hδR : HasSmoothKernel T.density
      (placeSum (BVTheory.transpose T.density T.differential) R)) :
    ∃ Φ : Parametrix G, distSupport Φ.1 ⊆ S ∧ ∀ t, IsTestKernel t → Φ.1 t =
      placeSum (BVTheory.transpose T.density T.differential)
        (placeSum (BVTheory.transpose T.density G.op) R) t := by
  have hμ := T.isSmoothPositiveDensity
  have hB := T.isFieldOperator_transpose
  have hA := G.isFieldOperator_transpose
  set B := BVTheory.transpose T.density T.differential with hBdef
  set A := BVTheory.transpose T.density G.op with hAdef
  set H := placeSum A R with hHdef
  have hH : IsTestFunctional H := isTestFunctional_placeSum hA hR
  set F := placeSum B H with hFdef
  have hF : IsTestFunctional F := isTestFunctional_placeSum hB hH
  obtain ⟨hd, hsupp⟩ := hF.extendTest_spec
  have hin : distSupport (extendTest F) ⊆ S := by
    rw [hsupp]
    refine distSupport_subset_of_eq_zero hS fun t ht hdisj =>
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ =>
        hRS _ (hA.isTestKernel_applyAt 1 i (hB.isTestKernel_applyAt 1 j ht)) ?_
    exact (hdisj.mono_left (hB.tsupport_applyAt 1 j ht.1)).mono_left
      (hA.tsupport_applyAt 1 i (hB.isSmoothKernel_applyAt 1 j ht.1))
  refine ⟨⟨extendTest F, hd, fun π t ht => ?_, fun t ht h => ?_, fun j C hC => ?_,
    fun t ht => ?_, ?_⟩, hin, fun t ht => hF.extendTest_apply_testKernel ht⟩
  · rcases perm_two_eq π with rfl | rfl
    · rw [reindex_one_two]
    · rw [hF.extendTest_apply_testKernel ht.reindex_two, hF.extendTest_apply_testKernel ht]
      exact placeSum_reindex hB (by decide)
        (fun s hs => placeSum_reindex hA odd_one hsym hs) ht
  · rw [hF.extendTest_apply_testKernel ht]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    refine hdeg _ (hA.isTestKernel_applyAt 1 i (hB.isTestKernel_applyAt 1 j ht))
      fun x α hα => hA.applyAt_apply_eq_zero 1 i (hB.isTestKernel_applyAt 1 j ht).1
        (p := 0) (fun y β hβ => ?_) x α (by omega)
    exact hB.applyAt_apply_eq_zero 1 j ht.1 (p := 1) (fun z γ hγ => h z γ (by omega)) y β
      (by omega)
  · exact (hSp j C hC).of_isClosed_subset
      ((isClosed_distSupport _).inter (hC.isClosed.preimage (continuous_apply j)))
      (inter_subset_inter_left _ hin)
  · refine (Finset.sum_congr rfl fun i _ =>
      hF.extendTest_apply_testKernel (hB.isTestKernel_applyAt 1 i ht)).trans ?_
    exact placeSum_differential_differential hH ht
  · obtain ⟨m, hm, hmt⟩ : HasSmoothKernel T.density fun t => F t - L t := by
      refine (hΔR.add hμ ((hδR.placeSum hμ G.isFieldOperator).const_smul (-1))).congr
        fun t ht => ?_
      have e := placeSum_op_differential (G := G) hR ht
      simp only [← hBdef, ← hAdef, ← hHdef, ← hFdef] at e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hAdef]
      linarith
    obtain ⟨k₀, hk₀, hkt⟩ := hdefect
    have hD := G.isFieldOperator_laplacian
    refine ⟨k₀ + applyAt 0 G.laplacian 0 m, hk₀.add (hD.1.isSmoothKernel_applyAt 0 0 hm),
      fun t ht => ?_⟩
    have ht' := hD.2.isTestKernel_applyAt 0 0 ht
    have e1 := hmt _ ht'
    have e2 := hkt t ht
    simp only at e1 e2
    rw [hF.extendTest_apply_testKernel ht',
      kernelIntegral_add_left hμ hk₀ (hD.1.isSmoothKernel_applyAt 0 0 hm) ht,
      (hD.1.isTranspose_transpose hμ).kernelIntegral_applyAt hμ hD.1 hD.2 0 0 hm ht]
    linarith

end BVTheory
