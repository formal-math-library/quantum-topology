/-
Parametrices that tend to zero together with their propagators.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmallParameter
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.Smoothly
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.DiagonalCutoff
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Mollified
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SmoothingSlot
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Shrinking parametrices

A gauge fixing has parametrices whose supports shrink to the diagonal and whose propagators tend
to zero on every test field.  They come from the mollified preimages `N τ` cut by functions `χ j`
near the diagonal: at small enough parameters `t j` what the cut removes tends to zero smoothly,
and so does `N (t j) u`.

## Main definitions and results

* `BVTheory.PairingsTendToZero`: forms that tend to zero on each test map.
* `BVTheory.GaugeFixing.exists_isWithin`: parametrices in every neighbourhood of the diagonal.
* `BVTheory.exists_tendsToZero_parametrices`: the parametrices.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The maps given by a sequence of forms tend to zero smoothly on every test map in the second
place. -/
def PairingsTendToZero [MeasurableSpace M] {E : FieldBundle n M} (μ : Measure M)
    (H : ℕ → Functional E 2) : Prop :=
  ∀ u : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → HasCompactSupport u →
    ∃ v : ℕ → M → Fin E.size → ℝ, TendstoSmoothly (𝓡 n) v 0 ∧
      ∀ j p, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ p → HasCompactSupport p →
        H j (pairKernel p u) = ∫ x, ∑ a, p x a * v j x a ∂μ

/-- Neighbourhoods of the diagonal that shrink to it over each compact set. -/
theorem exists_shrinking_diagonalNhds {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    ∃ W : ℕ → Set (Fin 2 → X), (∀ j, IsDiagonalNhd (W j)) ∧
      ∀ (V : Set (Fin 2 → X)) (K : Set X), IsDiagonalNhd V → IsCompact K →
        ∀ᶠ j in atTop, W j ∩ {x | x 0 ∈ K} ⊆ V := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  refine ⟨fun j => {x | dist (x 0) (x 1) < 1 / ((j : ℝ) + 1)}, fun j =>
    ⟨isOpen_lt ((continuous_apply 0).dist (continuous_apply 1)) continuous_const,
      fun p => by simp; positivity⟩, fun V K hV hK => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := (hK.image (continuous_pi fun _ : Fin 2 => continuous_id))
    |>.exists_thickening_subset_open hV.1 (by rintro _ ⟨p, -, rfl⟩; exact hV.2 p)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (eventually_lt_nhds hδ)] with j hj x hx
  refine hsub (Metric.mem_thickening_iff.mpr ⟨fun _ => x 0, ⟨x 0, hx.2, rfl⟩, ?_⟩)
  refine (dist_pi_lt_iff hδ).mpr fun i => ?_
  fin_cases i
  · simpa using hδ
  · simpa [dist_comm] using (show dist (x 0) (x 1) < δ from hx.1.trans hj)

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- Sums over the places of an operator keep forms that tend to zero on test maps. -/
theorem PairingsTendToZero.placeSum {E : FieldBundle n M} {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) {H : ℕ → Functional E 2} (h : PairingsTendToZero μ H)
    {d : ℤ} {A : FieldOp E} (hA : IsFieldOperator d A) :
    PairingsTendToZero μ fun j => BVTheory.placeSum A (H j) := by
  intro u hu huc
  have := hμ.isLocallyFiniteMeasure
  have hAp := hA.isProperFieldMap
  have hT := hA.isTransposePair_transpose hμ
  obtain ⟨r, hr⟩ := (hA.isFieldOperator_transpose hμ).isDiffOp
  obtain ⟨v, hv, hvp⟩ := h u hu huc
  obtain ⟨w, hw, hwp⟩ := h (A u) (hAp.contMDiff_apply hu) (hAp.hasCompactSupport_apply hu huc)
  let J : (Fin E.size → ℝ) →L[ℝ] Fin E.size → ℝ := ContinuousLinearMap.pi fun a =>
    ((-1 : ℝ) ^ E.degree a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin E.size => ℝ) a
  have hlim : TendstoSmoothly (𝓡 n)
      (fun j x => BVTheory.transpose μ A (v j) x + J (w j x)) 0 := by
    have h0 := (hv.diffOp_apply hr).add (hw.clm_comp J)
    simpa [hr.map_zero, ← Pi.zero_def] using h0
  refine ⟨_, hlim, fun j p hp hpc => ?_⟩
  have hAv := hr.contMDiff_apply _ (hv.1 j)
  have hJw : Continuous fun x => J (w j x) := J.continuous.comp (hw.1 j).continuous
  have hJp : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun x => J (p x) :=
    J.contDiff.contMDiff.comp hp
  have hJpc : HasCompactSupport fun x => J (p x) := hpc.comp_left (map_zero J)
  have e1 : applyAt 1 A 1 (pairKernel p u : Kernel E 2) = pairKernel (fun x => J (p x)) (A u) := by
    funext x α
    rw [applyAt_one_two, show (fun z c => (pairKernel p u : Kernel E 2) ![x 0, z] ![α 0, c]) =
      p (x 0) (α 0) • u from funext fun z => funext fun c => by simp [pairKernel],
      hAp.map_smul _ _ hu]
    simp [pairKernel, J, mul_assoc]
  simp only [BVTheory.placeSum, Fin.sum_univ_two]
  rw [hAp.applyAt_zero_pairKernel 1 hp, e1,
    hvp j _ (hAp.contMDiff_apply hp) (hAp.hasCompactSupport_apply hp hpc),
    hwp j _ hJp hJpc, hT.exists_integral_eq hpc p _ hp subset_rfl (hv.1 j),
    ← integral_add (integrable_sum_mul hp.continuous hpc hAv.continuous)
      (integrable_sum_mul hJp.continuous hJpc (hw.1 j).continuous)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [J, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]

variable [SecondCountableTopology M]

omit [SecondCountableTopology M] in
/-- The fields made by kernels that tend to zero smoothly tend to zero smoothly. -/
theorem tendstoSmoothly_kernelApply {E : FieldBundle n M} {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) {q : ℕ → Kernel E 2}
    (hq : TendstoSmoothly (powModel n 2) q 0) (hqP : ∀ j, E.projectKernel (q j) = q j)
    {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (huc : HasCompactSupport u) :
    TendstoSmoothly (𝓡 n) (fun j x a => ∫ y, ∑ b, q j ![x, y] ![a, b] * u y b ∂μ) 0 := by
  classical
  have := hμ.isLocallyFiniteMeasure
  have := boundaryless_powModel n 1
  have := boundaryless_powModel n 2
  have huc' : ∀ c, HasCompactSupport fun y => u y c := fun c =>
    huc.mono fun y hy h0 => hy (by simp [h0])
  have hF := fun c => integralFunctional_spec (E := E) hμ (contMDiff_pi_space.1 hu c) (huc' c) c
  -- the places of the kernel
  let φ : (Fin 1 → M) × (Fin 1 → M) → Fin 2 → M := fun p => ![p.1 0, p.2 0]
  have hφ : ContMDiff ((powModel n 1).prod (powModel n 1)) (powModel n 2) ∞ φ :=
    contMDiff_pow_iff.2 fun i => by
      fin_cases i
      · exact (contMDiff_pow_apply (0 : Fin 1)).comp contMDiff_fst
      · exact (contMDiff_pow_apply (0 : Fin 1)).comp contMDiff_snd
  have hcoord := fun k (x₀ : Fin k → M) =>
    let ⟨e, g, χ, he, hg, hχ, h1, hinv⟩ := exists_pow_coordinates n x₀
    (⟨e, g, χ, he, hg, hχ, h1, fun y hy => hinv y (subset_tsupport _ hy)⟩ :
      ∃ (e : (Fin k → M) → Fin k → EuclideanSpace ℝ (Fin n))
        (g : (Fin k → EuclideanSpace ℝ (Fin n)) → Fin k → M) (χ : (Fin k → M) → ℝ),
        ContMDiff (powModel n k) 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) ∞ e ∧
          ContMDiff 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) (powModel n k) ∞ g ∧
          ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 x₀] 1 ∧ ∀ x, χ x ≠ 0 → g (e x) = x)
  have hqφ : TendstoSmoothly ((powModel n 1).prod (powModel n 1))
      (fun j p => q j (φ p)) fun _ => 0 := hq.comp (hcoord 2) hφ
  -- one component, as integral functionals on the second place
  have hone : ∀ a c, TendstoSmoothly (powModel n 1)
      (fun j (y : Fin 1 → M) => integralFunctional μ (fun y => u y c) c
        (fun z β => q j ![y 0, z 0] ![a, β 0] : Kernel E 1)) fun _ => 0 := fun a c => by
    let R : ((Fin 2 → Fin E.size) → ℝ) →L[ℝ] (Fin 1 → Fin E.size) → ℝ :=
      ContinuousLinearMap.pi fun β =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 → Fin E.size => ℝ) ![a, β 0]
    have hσ : TendstoSmoothly ((powModel n 1).prod (powModel n 1))
        (fun j (p : (Fin 1 → M) × (Fin 1 → M)) =>
          (fun z β => q j ![p.1 0, z 0] ![a, β 0] : Kernel E 1) p.2)
        fun p => (fun _ => (0 : Kernel E 1)) p.1 p.2 := by
      have h := hqφ.clm_comp R
      simp only [map_zero] at h
      exact h
    have h := TendstoSmoothly.apply_family
      (H := fun _ (_ : M) => integralFunctional μ (fun y => u y c) c)
      (H₀ := fun _ => integralFunctional μ (fun y => u y c) c) (fun _ _ => (hF c).1)
      (fun _ => (hF c).1) (fun _ _ => ⟨_, (hF c).2, fun _ _ => ⟨fun _ => subset_rfl, subset_rfl⟩⟩)
      (fun _ _ => tendstoSmoothly_const contMDiff_const) (0 : Fin 1)
      (σ := fun j y => fun z β => q j ![y 0, z 0] ![a, β 0]) (σ₀ := fun _ => 0) hσ
    simpa only [(hF c).1.isTestFunctional.map_zero] using h
  have hsum : ∀ a (s : Finset (Fin E.size)), TendstoSmoothly (powModel n 1)
      (fun j (y : Fin 1 → M) => ∑ c ∈ s, integralFunctional μ (fun y => u y c) c
        (fun z β => q j ![y 0, z 0] ![a, β 0] : Kernel E 1)) fun _ => 0 := fun a s => by
    induction s using Finset.induction_on with
    | empty => simpa using tendstoSmoothly_const contMDiff_const
    | @insert c s hc ih => simpa [Finset.sum_insert hc] using (hone a c).add ih
  have hdiag : ContMDiff (𝓡 n) (powModel n 1) ∞ fun (x : M) (_ : Fin 1) => x :=
    contMDiff_pow_iff.2 fun _ => contMDiff_id
  have h := (tendstoSmoothly_pi (v := fun (_ : Fin 1 → M) (_ : Fin E.size) => (0 : ℝ))
    fun a => hsum a Finset.univ).comp (hcoord 1) hdiag
  convert h using 1
  swap
  · rfl
  funext j x a
  have hqs := hq.1 j
  have hint : ∀ c, Integrable (fun y => q j ![x, y] ![a, c] * u y c) μ := fun c =>
    (((continuous_apply ![a, c]).comp hqs.continuous).comp
      (continuous_pair.comp (continuous_const.prodMk continuous_id)) |>.mul
        ((continuous_apply c).comp hu.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro huc fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
  rw [integral_finsetSum _ fun c _ => hint c]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hs : IsSmoothKernel (fun z β => q j ![x, z 0] ![a, β 0] : Kernel E 1) :=
    contMDiff_pi_space.2 fun β => (contMDiff_pi_space.1 hqs _).comp (contMDiff_pow_iff.2 fun i => by
      fin_cases i
      · exact contMDiff_const
      · exact contMDiff_pow_apply 0)
  rw [integralFunctional, onSmooth_apply _ hs]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e := congrFun (congrFun (applyAt_projectField (1 : Fin 2) (q j)) ![x, y]) ![a, c]
  rw [hqP j, applyAt_one_two] at e
  simp only [zero_mul, zpow_zero, one_mul, FieldBundle.projectField, Matrix.mulVec, dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one] at e
  simp only [e]
  ring

variable {T : ClassicalTheory n M}

/-- **The parametrix of a preimage cut near the diagonal.**  If what a function `χ` near the
diagonal cuts from the form of `N` is a smooth kernel, the cut form gives a parametrix supported
in the support of `χ`. -/
theorem exists_parametrix_of_cut {G : GaugeFixing T} {L N : FieldOp T.bundle}
    (hdef : HasSmoothKernel T.density (fun t => opForm T.density L
      (applyAt 0 (BVTheory.transpose T.density G.laplacian) 0 t) -
        diagonalIntegral T.density T.coevaluation t))
    (hN : IsTransposePair T.density N N) (hex : IsExchanging N)
    (hΔ : HasSmoothKernel T.density (fun t => ∑ i, opForm T.density N
      (applyAt 0 (BVTheory.transpose T.density G.laplacian) i t) - opForm T.density L t))
    (hδ : HasSmoothKernel T.density
      (placeSum (BVTheory.transpose T.density T.differential) (opForm T.density N)))
    {χ : (Fin 2 → M) → ℝ} (hχ : ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsym : ∀ x, χ (x ∘ Equiv.swap (0 : Fin 2) 1) = χ x)
    (hχp : ∀ j C, IsCompact C → IsCompact (tsupport χ ∩ {x | x j ∈ C}))
    {q : Kernel T.bundle 2} (hq : IsSmoothKernel q)
    (hqt : ∀ t, IsTestKernel t →
      opForm T.density N t - opForm T.density N (χ • t) = kernelIntegral T.density q t) :
    ∃ Φ : Parametrix G, distSupport Φ.1 ⊆ tsupport χ ∧
      ∀ s, IsTestKernel s → Φ.1 s = placeSum (BVTheory.transpose T.density T.differential)
        (placeSum (BVTheory.transpose T.density G.op)
          fun s => opForm T.density N (χ • s)) s := by
  have hμ := T.isSmoothPositiveDensity
  have hform := isTestFunctional_opForm hμ hN.left
  have hR : IsTestFunctional fun s : Kernel T.bundle 2 => opForm T.density N (χ • s) := by
    refine ⟨fun a b ha hb => ?_, fun c a ha => ?_, fun a ha => ?_, fun m σ hσ hloc => ?_⟩
    · simp only [smul_add, hform.map_add _ _ (ha.mul_fun hχ) (hb.mul_fun hχ)]
    · simp only [← hform.map_smul c _ (ha.mul_fun hχ), smul_comm χ c a]
    · simp only [← projectKernel_mul_fun, hform.apply_projectKernel _ (ha.mul_fun hχ)]
    · exact hform.contDiff_family m _ (contMDiff_pi_space.2 fun α =>
        (hχ.comp contMDiff_snd).mul (contMDiff_pi_space.1 hσ α)) fun t₀ =>
          let ⟨V, hV, C, hC, h⟩ := hloc t₀
          ⟨V, hV, C, hC, fun s hs => (tsupport_smul_subset_right χ (σ s)).trans (h s hs)⟩
  have hRq : ∀ s, IsTestKernel s → opForm T.density N (χ • s) =
      opForm T.density N s - kernelIntegral T.density q s := fun s hs => by
    rw [← hqt s hs, sub_sub_cancel]
  have hB := T.isFieldOperator_transpose
  have hD := G.isFieldOperator_laplacian
  refine exists_parametrix_of_preimage (L := opForm T.density L) hR (fun s hs h => ?_)
    (fun s hs => ?_) (isClosed_tsupport _) hχp (fun s hs hdisj => ?_) hdef ?_ ?_
  · exact opForm_eq_zero_of_degree hex (hs.mul_fun hχ) fun x α hα => by simp [h x α hα]
  · simp only [← reindex_mul_fun hχsym]
    exact opForm_reindex hμ hN (fun _ _ => rfl) hex (hs.mul_fun hχ)
  · have e : (χ • s : Kernel T.bundle 2) = 0 := funext fun x => by
      by_cases hx : x ∈ tsupport χ
      · simp [image_eq_zero_of_notMem_tsupport (f := s) fun h => disjoint_left.1 hdisj h hx]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp only [e, hform.map_zero]
  · have hk : HasSmoothKernel T.density fun s => ∑ i, kernelIntegral T.density q
        (applyAt 0 (BVTheory.transpose T.density G.laplacian) i s) :=
      ⟨∑ i, applyAt 0 G.laplacian i q,
        isSmoothKernel_sum _ fun i _ => hD.1.isSmoothKernel_applyAt 0 i hq, fun s hs => by
          simp only [Fin.sum_univ_two]
          rw [kernelIntegral_add_left hμ (hD.1.isSmoothKernel_applyAt 0 0 hq)
              (hD.1.isSmoothKernel_applyAt 0 1 hq) hs,
            (hD.1.isTranspose_transpose hμ).kernelIntegral_applyAt hμ hD.1 hD.2 0 0 hq hs,
            (hD.1.isTranspose_transpose hμ).kernelIntegral_applyAt hμ hD.1 hD.2 0 1 hq hs]⟩
    refine (hΔ.add hμ (hk.const_smul (-1))).congr fun s hs => ?_
    simp only [hRq _ (hD.2.isTestKernel_applyAt 0 _ hs), Finset.sum_sub_distrib, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · have hk : HasSmoothKernel T.density (kernelIntegral T.density q) := ⟨_, hq, fun _ _ => rfl⟩
    refine (hδ.add hμ
      ((hk.placeSum hμ T.isEllipticComplex.isFieldOperator).const_smul (-1))).congr fun s hs => ?_
    simp only [placeSum, hRq _ (hB.isTestKernel_applyAt 1 _ hs), Finset.sum_sub_distrib,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Every gauge fixing has parametrices inside every neighbourhood of the diagonal.** -/
theorem GaugeFixing.exists_isWithin (G : GaugeFixing T) {W : Set (Fin 2 → M)}
    (hW : IsDiagonalNhd W) :
    ∃ Φ : Parametrix G, Φ.IsWithin W := by
  obtain ⟨χ, χ', hχ, -, hχsym, hχW, hχp, hχ'1, hχχ'⟩ := exists_diagonal_cutoffs (n := n) hW
  obtain ⟨L, N, hdef, hN, -, hNτ, hcut⟩ := G.exists_mollifiedPreimages
  obtain ⟨q, -, hq, -⟩ := hcut χ hχ fun p =>
    hχχ' _ (subset_tsupport _ (by simp [(hχ'1 p).eq_of_nhds]))
  obtain ⟨hqs, -, hqt⟩ := hq 1 one_ne_zero
  obtain ⟨Φ, hΦ, -⟩ := exists_parametrix_of_cut hdef (hN 1).1 (hN 1).2 (hNτ 1 one_ne_zero).1
    (hNτ 1 one_ne_zero).2 hχ hχsym hχp hqs hqt
  exact ⟨Φ, hΦ.trans hχW⟩

/-- **Parametrices that tend to zero together with their propagators.** -/
theorem exists_tendsToZero_parametrices (G : GaugeFixing T) :
    ∃ Φ : ℕ → Parametrix G, TendsToZero Φ ∧ PropagatorsTendToZero Φ := by
  classical
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  have := boundaryless_powModel n 2
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have := Manifold.metrizableSpace (𝓡 n) M
  obtain ⟨W, hW, hWev⟩ := exists_shrinking_diagonalNhds (X := M)
  choose χ χ' hχ hχ' hχsym hχW hχp hχ'1 hχχ' using fun j => exists_diagonal_cutoffs (n := n) (hW j)
  have hχ1 : ∀ j (p : M), χ j =ᶠ[𝓝 fun _ => p] 1 := fun j p =>
    hχχ' j _ (subset_tsupport _ (by simp [(hχ'1 j p).eq_of_nhds]))
  obtain ⟨L, N, hdef, hN, hNu, hNτ, hcut⟩ := G.exists_mollifiedPreimages
  choose q hq0 hqτ hqloc using fun j => hcut (χ j) (hχ j) (hχ1 j)
  obtain ⟨t, ht0, ht, htq⟩ := exists_tendstoSmoothly_diagonal
    (A := Fin 2 → EuclideanSpace ℝ (Fin n)) (IX := powModel n 2)
    (fun x₀ => by
      obtain ⟨e, g, η, he, hg, hη, h1, hinv⟩ := exists_pow_coordinates n x₀
      exact ⟨e, g, η, he, hg, hη, h1, fun y hy => hinv y (subset_tsupport _ hy)⟩)
    (fun j τ hτ => (hqτ j τ hτ).1) hq0 hqloc
  -- the forms
  let R : ℕ → Functional T.bundle 2 := fun j s => opForm T.density (N (t j)) (χ j • s)
  have hRq : ∀ j s, IsTestKernel s → R j s =
      opForm T.density (N (t j)) s - kernelIntegral T.density (q j (t j)) s := fun j s hs => by
    rw [← (hqτ j _ (ht0 j)).2.2 s hs, sub_sub_cancel]
  have hB := T.isFieldOperator_transpose
  have hA := G.isFieldOperator_transpose
  have hΦ := fun j => exists_parametrix_of_cut hdef (hN (t j)).1 (hN (t j)).2
    (hNτ _ (ht0 j)).1 (hNτ _ (ht0 j)).2 (hχ j) (hχsym j) (hχp j) (hqτ j _ (ht0 j)).1
    (hqτ j _ (ht0 j)).2.2
  choose Φ hΦs hΦt using hΦ
  refine ⟨Φ, fun V K hV hK => (hWev V K hV hK).mono fun j hj =>
    (inter_subset_inter_left _ ((hΦs j).trans (hχW j))).trans hj, fun u hu huc => ?_⟩
  -- on test fields the forms tend to zero
  have hR0 : PairingsTendToZero T.density R := by
    intro u hu huc
    obtain ⟨hNs, hN0⟩ := hNu u hu
    have h1 : TendstoSmoothly (𝓡 n) (fun j => N (t j) u) 0 := by
      have h := tendstoSmoothly_pi fun c => tendstoSmoothly_of_family (F := fun τ => N τ u) hNs ht c
      simpa [hN0, ← Pi.zero_def] using h
    have h2 := tendstoSmoothly_kernelApply hμ
      (q := fun j => q j (t j)) (tendstoSmoothly_pi htq)
      (fun j => (hqτ j _ (ht0 j)).2.1) hu huc
    refine ⟨fun j x => N (t j) u x + (-1 : ℝ) • fun a =>
      ∫ y, ∑ b, q j (t j) ![x, y] ![a, b] * u y b ∂T.density, ?_, fun j p hp hpc => ?_⟩
    · simpa [← Pi.zero_def] using h1.add (h2.const_smul (-1))
    · rw [hRq j _ (isTestKernel_pairKernel hp hpc hu huc),
        opForm_pairKernel (hN (t j)).1.left p hu,
        kernelIntegral_pairKernel hμ (hqτ j _ (ht0 j)).1 p hu huc,
        ← integral_sub (integrable_sum_mul hp.continuous hpc (h1.1 j).continuous)
          (integrable_sum_mul hp.continuous hpc (h2.1 j).continuous)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [mul_add, Finset.sum_add_distrib, sub_eq_add_neg]
  obtain ⟨v, hv, hvp⟩ := ((hR0.placeSum hμ hA).placeSum hμ hB).placeSum hμ hA u hu huc
  have hv2 := hv.const_smul (1 / 2)
  refine ⟨fun j x => (1 / 2 : ℝ) • v j x, fun j => hv2.1 j, fun j p hp hpc => ?_,
    fun r Lr hLr C hC => ?_⟩
  · have hs := isTestKernel_pairKernel hp hpc hu huc (E := T.bundle)
    have e := hvp j p hp hpc
    simp only [placeSum] at e
    rw [propagator, Finset.sum_congr rfl fun i _ => hΦt j _ (hA.isTestKernel_applyAt 1 i hs)]
    simp only [placeSum]
    rw [e, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp [Finset.mul_sum, mul_left_comm])
  · have h := hv2.2.2 r Lr hLr C hC
    have e : Lr (fun x => (1 / 2 : ℝ) • (0 : M → Fin T.bundle.size → ℝ) x) = 0 := by
      simpa [← Pi.zero_def] using hLr.map_zero
    rwa [e] at h

end BVTheory
