/-
A global right inverse of the Laplacian of a gauge fixing up to smoothing.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Adjoint
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.RightInverse
import Mathlib.Topology.ShrinkingLemma

/-!
# Global right inverses up to smoothing

A locally finite cover of the manifold by small open sets carries local parametrices with locally
finite supports.  Their right inverses, cut by a partition of unity and summed, invert the
Laplacian `D` of a gauge fixing up to a smooth kernel: composed with the coevaluation they give a
proper map `L` with a transpose that exchanges the degrees `p` and `1 - p` and has `D L - C`
smoothing.

## Main results

* `BVTheory.IsTransposePair.finsum`: locally finite sums of transposed maps.
* `BVTheory.GaugeFixing.exists_approximateInverse`: the map `L`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] {E : FieldBundle n M} {ι : Type*} {A B : ι → FieldOp E}
  {C : ι → Set M}

omit [T2Space M] in
/-- Over a set met by the members of `s` only, a locally finite sum of maps living over the
members is the sum over `s`. -/
theorem finsum_apply_eq_sum (hout : ∀ i u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      ∀ x ∉ C i, A i u x = 0) {K : Set M} {s : Finset ι}
    (hs : ∀ i, (C i ∩ K).Nonempty → i ∈ s) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) {x : M} (hx : x ∈ K) :
    ∑ᶠ i, A i u x = ∑ i ∈ s, A i u x :=
  finsum_eq_sum_of_support_subset _ fun i hi => by
    by_contra h
    exact hi (hout i u hu x fun hxC => h (hs i ⟨x, hxC, hx⟩))

omit [T2Space M] in
/-- **A locally finite sum of proper maps living over compact sets is proper.** -/
theorem IsProperFieldMap.finsum [IsManifold (𝓡 n) ∞ M] (hA : ∀ i, IsProperFieldMap (A i))
    (hCc : ∀ i, IsCompact (C i))
    (hC : LocallyFinite C)
    (hin : ∀ i u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → (∀ y ∈ C i, u =ᶠ[𝓝 y] 0) →
      A i u = 0)
    (hout : ∀ i u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x ∉ C i, A i u x = 0) :
    IsProperFieldMap fun u x => ∑ᶠ i, A i u x := by
  classical
  have hfin : ∀ {K : Set M}, IsCompact K → ∃ s : Finset ι, ∀ i, (C i ∩ K).Nonempty → i ∈ s :=
    fun hK => ⟨(hC.finite_nonempty_inter_compact hK).toFinset, fun i hi => by simpa using hi⟩
  have hpt : ∀ x : M, ∃ s : Finset ι, ∀ i, (C i ∩ {x}).Nonempty → i ∈ s := fun _ =>
    hfin isCompact_singleton
  refine ⟨fun u v hu hv => funext fun x => ?_, fun c u hu => funext fun x => ?_, fun m Φ hΦ => ?_,
    fun u hu => funext fun x => ?_, fun u hu => funext fun x => ?_, fun K hK => ?_, fun K hK => ?_⟩
  · obtain ⟨s, hs⟩ := hpt x
    show _ = (∑ᶠ i, A i u x) + ∑ᶠ i, A i v x
    rw [finsum_apply_eq_sum hout hs (hu.add hv) rfl, finsum_apply_eq_sum hout hs hu rfl,
      finsum_apply_eq_sum hout hs hv rfl, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun ((hA i).map_add u v hu hv) x
  · obtain ⟨s, hs⟩ := hpt x
    show _ = c • ∑ᶠ i, A i u x
    rw [finsum_apply_eq_sum hout hs (u := c • u)
      ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hu) rfl, finsum_apply_eq_sum hout hs hu rfl,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => congrFun ((hA i).map_smul c u hu) x
  · refine contMDiff_finsum (fun i => (hA i).contMDiff_family m Φ hΦ)
      ((hC.preimage_continuous continuous_snd).subset fun i q hq => ?_)
    exact by_contra fun h => hq
      (hout i _ (hΦ.comp (contMDiff_const.prodMk contMDiff_id)) _ h)
  · obtain ⟨s, hs⟩ := hpt x
    rw [finsum_apply_eq_sum hout hs (contMDiff_projectField hu) rfl,
      finsum_apply_eq_sum hout hs hu rfl]
    exact Finset.sum_congr rfl fun i _ => congrFun ((hA i).apply_projectField u hu) x
  · obtain ⟨s, hs⟩ := hpt x
    show (E.proj x).mulVec (∑ᶠ i, A i u x) = ∑ᶠ i, A i u x
    rw [finsum_apply_eq_sum hout hs hu rfl, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => congrFun ((hA i).projectField_apply u hu) x
  · obtain ⟨s, hs⟩ := hfin hK
    refine ⟨⋃ i ∈ s, C i, s.isCompact_biUnion fun i _ => hCc i, fun u hu h0 x hx => ?_⟩
    rw [finsum_apply_eq_sum hout hs hu hx]
    exact Finset.sum_eq_zero fun i hi =>
      congrFun (hin i u hu fun y hy => h0 y (mem_biUnion hi hy)) x
  · obtain ⟨s, hs⟩ := hfin hK
    refine ⟨⋃ i ∈ s, C i, s.isCompact_biUnion fun i _ => hCc i, fun u hu hsub x hx => ?_⟩
    refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
    by_cases hi : i ∈ s
    · exact hout i u hu x fun h => hx (mem_biUnion hi h)
    · exact congrFun (hin i u hu fun y hy => notMem_tsupport_iff_eventuallyEq.1 fun h =>
        hi (hs i ⟨y, hy, hsub h⟩)) x

variable [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The transpose of a map living over a compact set lives over it. -/
theorem IsTransposePair.eq_zero_of_support (hμ : IsSmoothPositiveDensity n μ) {a b : FieldOp E}
    (h : IsTransposePair μ a b) {S : Set M} (hS : IsClosed S)
    (hin : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → (∀ y ∈ S, u =ᶠ[𝓝 y] 0) → a u = 0)
    (hout : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x ∉ S, a u x = 0)
    {v : M → Fin E.size → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) :
    ((∀ y ∈ S, v =ᶠ[𝓝 y] 0) → b v = 0) ∧ ∀ x ∉ S, b v x = 0 := by
  refine ⟨fun h0 => ?_, fun x hx => ?_⟩
  · refine eq_of_forall_test_integral_eq hμ (h.right.contMDiff_apply hv) contMDiff_const
      fun u hu huc => ?_
    rw [← h.exists_integral_eq huc u v hu subset_rfl hv]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · simp [(h0 y hy).eq_of_nhds]
    · simp [hout u hu y hy]
  · refine eqOn_of_forall_integral_eq hμ hS.isOpen_compl (h.right.contMDiff_apply hv) (b := 0)
      contMDiff_const (fun u hu huc hus => ?_) hx
    rw [← h.exists_integral_eq huc u v hu subset_rfl hv,
      hin u hu fun y hy => notMem_tsupport_iff_eventuallyEq.1 fun hyt => hus hyt hy]
    simp

/-- **A locally finite sum of transposed maps living over compact sets has the sum of the
transposes as transpose.** -/
theorem IsTransposePair.finsum (hμ : IsSmoothPositiveDensity n μ)
    (h : ∀ i, IsTransposePair μ (A i) (B i)) (hCc : ∀ i, IsCompact (C i)) (hC : LocallyFinite C)
    (hin : ∀ i u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → (∀ y ∈ C i, u =ᶠ[𝓝 y] 0) →
      A i u = 0)
    (hout : ∀ i u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x ∉ C i, A i u x = 0) :
    IsTransposePair μ (fun u x => ∑ᶠ i, A i u x) (fun u x => ∑ᶠ i, B i u x) := by
  classical
  have := hμ.isLocallyFiniteMeasure
  have hBs := fun i v hv =>
    (h i).eq_zero_of_support hμ (hCc i).isClosed (hin i) (hout i) (v := v) hv
  refine ⟨IsProperFieldMap.finsum (fun i => (h i).left) hCc hC hin hout,
    IsProperFieldMap.finsum (fun i => (h i).right) hCc hC (fun i v hv => (hBs i v hv).1)
      fun i v hv => (hBs i v hv).2, fun u v hu huc hv hvc => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, ∀ i, (C i ∩ (tsupport u ∪ tsupport v)).Nonempty → i ∈ s :=
    ⟨(hC.finite_nonempty_inter_compact (huc.union hvc)).toFinset, fun i hi => by simpa using hi⟩
  have hA : ∀ x, ∑ a, (∑ᶠ i, A i u x) a * v x a = ∑ i ∈ s, ∑ a, A i u x a * v x a := fun x => by
    by_cases hx : x ∈ tsupport u ∪ tsupport v
    · rw [finsum_apply_eq_sum hout hs hu hx, Finset.sum_comm]
      simp [Finset.sum_apply, Finset.sum_mul]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (.inr h)]
  have hB : ∀ x, ∑ a, u x a * (∑ᶠ i, B i v x) a = ∑ i ∈ s, ∑ a, u x a * B i v x a := fun x => by
    by_cases hx : x ∈ tsupport u ∪ tsupport v
    · rw [finsum_apply_eq_sum (fun i w hw => (hBs i w hw).2) hs hv hx, Finset.sum_comm]
      simp [Finset.sum_apply, Finset.mul_sum]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (.inl h)]
  simp only [hA, hB]
  rw [integral_finsetSum _ fun i _ => by
      simpa only [mul_comm] using integrable_sum_mul (μ := μ) hv.continuous hvc
        ((h i).left.contMDiff_apply hu).continuous,
    integral_finsetSum _ fun i _ =>
      integrable_sum_mul hu.continuous huc ((h i).right.contMDiff_apply hv).continuous]
  exact Finset.sum_congr rfl fun i _ => (h i).integral_eq u v hu huc hv hvc

variable [SecondCountableTopology M] {T : ClassicalTheory n M}

/-- **The Laplacian of a gauge fixing has a global right inverse up to smoothing**, composed with
the coevaluation: a proper map `L` with a transpose and with `D L - C` given by a smooth kernel. -/
theorem GaugeFixing.exists_approximateInverse (G : GaugeFixing T) :
    ∃ L L', IsTransposePair T.density L L' ∧ IsExchanging L ∧ IsExchanging L' ∧
      HasSmoothKernel T.density (opForm T.density
        (G.laplacian ∘ L + (-1 : ℝ) • coevaluationMap T : FieldOp T.bundle)) := by
  classical
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  -- a locally finite cover by relatively compact sets, shrunk
  choose N hNc hN using fun p : M => exists_compact_mem_nhds p
  obtain ⟨η, hη⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun p => interior (N p)) (fun _ => isOpen_interior)
    fun p _ => mem_iUnion.2 ⟨p, mem_interior_iff_mem_nhds.2 (hN p)⟩
  set U : M → Set M := fun p => Function.support (η p) with hUdef
  have hU : ∀ p, IsOpen (U p) := fun p =>
    isOpen_ne_fun (η p).contMDiff.continuous continuous_const
  have hUlf : LocallyFinite fun p => tsupport (η p) := η.locallyFinite.closure
  have hUc : ∀ p, IsCompact (tsupport (η p)) := fun p =>
    (hNc p).of_isClosed_subset (isClosed_tsupport _) ((hη p).trans interior_subset)
  obtain ⟨V, hV, hVc, hVU⟩ := exists_iUnion_eq_closed_subset hU
    (fun x => (η.locallyFinite.point_finite x)) (eq_univ_of_forall fun x => by
      obtain ⟨p, hp⟩ := η.exists_pos_of_mem (mem_univ x)
      exact mem_iUnion.2 ⟨p, hp.ne'⟩)
  have hVk : ∀ p, IsCompact (V p) := fun p =>
    (hUc p).of_isClosed_subset (hVc p) ((hVU p).trans (subset_tsupport _))
  -- finitely many parametrices over each member
  have hpar : ∀ (p : M) (x : U p), ∃ W, IsOpen W ∧ x.1 ∈ W ∧
      ∃ H, IsLocalParametrix T.density (doubleOp G.laplacian) (U p) W H := fun p x =>
    (G.isGeneralisedLaplacian.isEllipticComplex_doubleOp
      G.isFieldOperator_laplacian.1).exists_isLocalParametrix hμ (hU p) x.2
  choose W hW hxW H hH using hpar
  have hcov : ∀ p, ∃ s : Finset (U p), V p ⊆ ⋃ x ∈ s, W p x ∩ U p := fun p =>
    (hVk p).elim_finite_subcover _ (fun x => (hW p x).inter (hU p))
      fun y hy => mem_iUnion.2 ⟨⟨y, hVU p hy⟩, hxW p _, hVU p hy⟩
  choose s hs using hcov
  let J := Σ p, {x : U p // x ∈ s p}
  let O : J → Set M := fun i => W i.1 i.2.1 ∩ U i.1
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ O
    (fun i => (hW i.1 i.2.1).inter (hU i.1)) fun y _ => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 (hV.symm ▸ mem_univ y : y ∈ ⋃ p, V p)
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hs p hp)
      exact mem_iUnion.2 ⟨⟨p, x, hx⟩, hyx⟩
  have hρc : ∀ i, HasCompactSupport (ρ i) := fun i =>
    (hUc i.1).of_isClosed_subset (isClosed_tsupport _)
      (((hρ i).trans inter_subset_right).trans (subset_tsupport _))
  have hD := G.isFieldOperator_laplacian.1
  choose P P' K hR hhom C hCU hC hsupp using fun i : J =>
    (hH i.1 i.2.1).exists_isRightInverse hD (ρ i).contMDiff (hρc i)
      ((hρ i).trans inter_subset_left)
  -- cut-off functions over locally finite compact sets
  choose θ hθ hθc hθU hθ1 using fun i : J =>
    exists_compact_cutoff (n := n) ((hC i).union (hρc i)) (hU i.1)
      (union_subset (hCU i) ((hρ i).trans inter_subset_right))
  let S : J → Set M := fun i => tsupport (θ i)
  have hSc : ∀ i, IsCompact (S i) := hθc
  have hSlf : LocallyFinite S := fun x => by
    obtain ⟨t, ht, hfin⟩ := hUlf x
    refine ⟨t, ht, (hfin.biUnion fun p _ =>
      finite_range fun q : {x : U p // x ∈ s p} => (⟨p, q⟩ : J)).subset ?_⟩
    rintro ⟨p, q⟩ ⟨y, hy, hyt⟩
    exact mem_biUnion (x := p) ⟨y, subset_tsupport _ (hθU _ hy), hyt⟩ ⟨q, rfl⟩
  have hsub : ∀ i, C i ∪ tsupport (ρ i) ⊆ S i := fun i y hy =>
    subset_tsupport _ (by simp [mem_support, (hθ1 i y hy).eq_of_nhds])
  -- the maps
  have hCm := isProperFieldMap_coevaluationMap (T := T)
  let A : J → FieldOp T.bundle := fun i => P i ∘ coevaluationMap T
  let A' : J → FieldOp T.bundle := fun i => coevaluationMap T ∘ P' i
  have hA : ∀ i, IsTransposePair T.density (A i) (A' i) := fun i =>
    (hR i).isTransposePair.comp isTransposePair_coevaluationMap
  have hin : ∀ i u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u →
      (∀ y ∈ S i, u =ᶠ[𝓝 y] 0) → A i u = 0 := fun i u hu h0 =>
    (hsupp i _ (hCm.contMDiff_apply hu)).1 fun y hy =>
      (h0 y (hsub i (.inl hy))).mono fun z hz => funext fun a => by
        simp [coevaluationMap, hz]
  have hout : ∀ i u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u →
      ∀ x ∉ S i, A i u x = 0 := fun i u hu x hx =>
    (hsupp i _ (hCm.contMDiff_apply hu)).2 x fun h => hx (hsub i (.inl h))
  have hL := IsTransposePair.finsum hμ hA hSc hSlf hin hout
  set L : FieldOp T.bundle := fun u x => ∑ᶠ i, A i u x with hLdef
  have hexA : ∀ i, IsExchanging (A i) := fun i =>
    isExchanging_coevaluationMap.homogeneous_comp (hhom i) hCm
  have hex : IsExchanging L := fun u hu a x h => by
    obtain ⟨t, ht⟩ : ∃ t : Finset J, ∀ i, (S i ∩ {x}).Nonempty → i ∈ t :=
      ⟨(hSlf.finite_nonempty_inter_compact isCompact_singleton).toFinset, fun i hi => by
        simpa using hi⟩
    show (∑ᶠ i, A i u x) a = 0
    rw [finsum_apply_eq_sum hout ht hu (rfl : x ∈ ({x} : Set M)), Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => hexA i u hu a x h
  refine ⟨L, _, hL, hex, hex.transpose hμ hL, ?_⟩
  -- the kernel of the remainder
  let k : Kernel T.bundle 2 := fun x α => ∑ᶠ i, -(θ i (x 0) *
    ∑ b, K i (x 0) (x 1) (α 0) b * T.coevaluation (x 1) b (α 1))
  have hk : IsSmoothKernel k := by
    refine contMDiff_pi_space.2 fun α => contMDiff_finsum (fun i => (((hθ i).comp
      (contMDiff_pow_apply 0)).mul (contMDiff_finsetSum fun b _ => (((hR i).contMDiff_kernel _ _).comp
        ((contMDiff_pow_apply 0).prodMk (contMDiff_pow_apply 1))).mul
        ((T.contMDiff_coevaluation b _).comp (contMDiff_pow_apply 1)))).neg) ?_
    exact (hSlf.preimage_continuous (continuous_apply (0 : Fin 2))).subset fun i x hx =>
      by_contra fun h => hx (by
        simp [image_eq_zero_of_notMem_tsupport (f := θ i) h])
  obtain ⟨r, hr⟩ := hD.isDiffOp
  have hDL : IsProperFieldMap (G.laplacian ∘ L + (-1 : ℝ) • coevaluationMap T :
      FieldOp T.bundle) :=
    (hD.isProperFieldMap.comp hL.left).add (hCm.const_smul _)
  refine ⟨T.bundle.projectKernel k, hk.projectKernel, fun t ht =>
    (isTestFunctional_opForm hμ hDL).eq_kernelIntegral_of_forall_pairKernel hμ hk
      (fun u v _ _ hv hvc => ?_) ht⟩
  rw [opForm_pairKernel hDL u hv, kernelIntegral_pairKernel hμ hk u hv hvc]
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ =>
    congrArg (u x a * ·) ?_)
  -- near `x` finitely many maps are left
  obtain ⟨Z, hZc, hxZ⟩ := exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ : ∃ t : Finset J, ∀ i, (S i ∩ Z).Nonempty → i ∈ t :=
    ⟨(hSlf.finite_nonempty_inter_compact hZc).toFinset, fun i hi => by simpa using hi⟩
  have hCv := hCm.contMDiff_apply hv
  have hCvc := hCm.hasCompactSupport_apply hv hvc
  have hLv : G.laplacian (L v) x = ∑ i ∈ t, G.laplacian (A i v) x := by
    rw [hr.apply_congr_nhds (hL.left.contMDiff_apply hv)
      (contMDiff_finsetSum' fun i _ => (hA i).left.contMDiff_apply hv)
      (v := ∑ i ∈ t, A i v) (by
        filter_upwards [hxZ] with z hz
        simp only [hLdef, finsum_apply_eq_sum hout ht hv hz, Finset.sum_apply]),
      hr.map_sum _ fun i _ => (hA i).left.contMDiff_apply hv, Finset.sum_apply]
  have hone : ∀ b, ∑ i ∈ t, ρ i x * T.bundle.projectField (coevaluationMap T v) x b =
      coevaluationMap T v x b := fun b => by
    rw [← Finset.sum_mul, hCm.projectField_apply v hv,
      ← finsum_eq_sum_of_support_subset (fun i => ρ i x) fun i hi => ht i
        ⟨x, hsub i (.inr (subset_tsupport _ hi)), mem_of_mem_nhds hxZ⟩,
      ρ.sum_eq_one (mem_univ x), one_mul]
  have heq : ∀ i, G.laplacian (A i v) x a = ρ i x * T.bundle.projectField (coevaluationMap T v) x a +
      -(θ i x * ∫ y, ∑ b, K i x y a b * coevaluationMap T v y b ∂T.density) := fun i => by
    have e := (hR i).apply_eq _ hCv hCvc x a
    by_cases hx : x ∈ C i ∪ tsupport (ρ i)
    · rw [show θ i x = 1 from (hθ1 i x hx).eq_of_nhds, one_mul]
      show G.laplacian (P i (coevaluationMap T v)) x a = _
      linarith
    · have hρ0 : ρ i x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (.inr h)
      have hA0 : G.laplacian (P i (coevaluationMap T v)) x a = 0 := by
        rw [hr.apply_congr_nhds ((hR i).isTransposePair.left.contMDiff_apply hCv) (v := 0)
          contMDiff_const (by
            filter_upwards [(hC i).isClosed.isOpen_compl.mem_nhds fun h => hx (.inl h)] with z hz
            exact (hsupp i _ hCv).2 z hz), hr.map_zero]
        rfl
      rw [hρ0, hA0] at e
      show G.laplacian (P i (coevaluationMap T v)) x a = _
      rw [hA0, hρ0, show ∫ y, ∑ b, K i x y a b * coevaluationMap T v y b ∂T.density = 0 by
        linarith]
      ring
  have hint : ∀ i, Integrable (fun y => -(θ i x * ∑ b, K i x y a b *
      coevaluationMap T v y b)) T.density := fun i =>
    ((continuous_finsetSum _ fun b _ => (((hR i).contMDiff_kernel a b).continuous.comp
      (continuous_const.prodMk continuous_id)).mul
        ((continuous_apply b).comp hCv.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hCvc fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy]) |>.const_mul _).neg
  have hkx : ∀ y, ∑ b, k ![x, y] ![a, b] * v y b =
      ∑ i ∈ t, -(θ i x * ∑ b, K i x y a b * coevaluationMap T v y b) := fun y => by
    simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Finset.sum_congr rfl fun b _ => congrArg (· * v y b)
      (finsum_eq_sum_of_support_subset _ (s := t) fun i hi => by_contra fun h => hi (by
        simp [image_eq_zero_of_notMem_tsupport (f := θ i) fun hm => h (ht i
          ⟨x, hm, mem_of_mem_nhds hxZ⟩)]))]
    simp only [Finset.sum_mul, coevaluationMap, Finset.mul_sum, neg_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [hkx]
  rw [integral_finsetSum _ fun i _ => hint i]
  simp only [Pi.add_apply, Pi.smul_apply, comp_apply, smul_eq_mul, neg_one_mul, hLv,
    Finset.sum_apply, heq, Finset.sum_add_distrib, hone, integral_neg, integral_const_mul]
  ring

end BVTheory
