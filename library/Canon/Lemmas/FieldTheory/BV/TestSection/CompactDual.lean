/-
Functionals with compact support are the continuous linear forms on smooth sections.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.SectionPairing
import Canon.Lemmas.FieldTheory.BV.TestSection.Dual
import Canon.Lemmas.FieldTheory.BV.TestSection.OverOpen

/-!
# The dual of the smooth sections over an open set

A functional of polynomial degree `k` on the fields with compact support in an open set `U` pairs
with every smooth section of `E^{⊠ k}` over `U^k`.  These functionals are all the continuous linear
forms on these sections.  So a classical observable on `U` is a sequence of elements of the
continuous duals, that is an element of the completed symmetric algebra on the dual of the fields.

## Main results

* `BVTheory.exists_equiv_openSection_dual`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

open OpenSection

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k : ℕ} {V : Set (Fin k → M)}

omit [T2Space M] in
/-- A continuous linear form on smooth sections sees only a compact set. -/
theorem OpenSection.exists_isCompact (hV : IsOpen V) (T : OpenSection E k V →L[ℝ] ℝ) :
    ∃ L ⊆ V, IsCompact L ∧ ∀ s : OpenSection E k V, toKernel s =ᶠ[𝓝ˢ L] 0 → T s = 0 := by
  by_contra! h
  let ι := {L : Set (Fin k → M) // L ⊆ V ∧ IsCompact L}
  have : Nonempty ι := ⟨⟨∅, empty_subset V, isCompact_empty⟩⟩
  have : IsDirectedOrder ι := ⟨fun A B => ⟨⟨A.1 ∪ B.1, union_subset A.2.1 B.2.1, A.2.2.union B.2.2⟩,
    subset_union_left, subset_union_right⟩⟩
  choose s hs hT using fun L : ι => h L.1 L.2.1 L.2.2
  have h0 : Tendsto (fun L => (T (s L))⁻¹ • s L) atTop (𝓝 0) := by
    refine (tendsto_iff hV).2 fun α x₀ j K hK hKV δ hδ => ?_
    filter_upwards [eventually_ge_atTop (⟨(extChartAt (powModel n k) x₀).symm '' K,
      image_subset_iff.2 fun y hy => (hKV hy).2, hK.image_of_continuousOn
        ((continuousOn_extChartAt_symm x₀).mono fun y hy => (hKV hy).1)⟩ : ι)] with L hL y hy
    have := boundaryless_powModel n k
    have hc : ContinuousAt (extChartAt (powModel n k) x₀).symm y :=
      (continuousOn_extChartAt_symm x₀).continuousAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hKV hy).1)
    have h0 := hc.eventually (eventually_nhdsSet_iff_forall.1 (hs L) _ (hL (mem_image_of_mem _ hy)))
    rw [iteratedFDerivWithin_of_isOpen j (isOpen_chartPart x₀ hV) (hKV hy),
      ((?_ : _ =ᶠ[𝓝 y] fun _ => (0 : ℝ)).iteratedFDeriv ℝ j).eq_of_nhds]
    · simpa using hδ
    · filter_upwards [h0] with z hz
      rw [Pi.sub_apply, map_smul, Pi.smul_apply, hz, map_zero]
      simp
  refine one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
    (((T.continuous.tendsto 0).comp h0).congr fun L => ?_) |>.trans (map_zero T))
  simp [hT L]

/-- A functional with compact support in `V` is a continuous linear form on the smooth sections over
`V`. -/
theorem IsDistribution.exists_openSection_dual (hV : IsOpen V) {F : Functional E k}
    (hF : IsDistribution F) (hc : IsCompact (distSupport F)) (hFV : distSupport F ⊆ V) :
    ∃ T : OpenSection E k V →L[ℝ] ℝ, ∀ s t, IsSmoothKernel t →
      t =ᶠ[𝓝ˢ (distSupport F)] toKernel s → T s = F t := by
  obtain ⟨χ, hχ, hχc, hχV, h1⟩ := exists_pow_cutoff (n := n) hc hV hFV
  obtain ⟨e, he⟩ := exists_equiv_testSection_dual E k
  refine ⟨⟨(e ⟨F, hF⟩).toLinearMap ∘ₗ cutoff hV hχ hχc hχV, ?_⟩, fun s t ht h => ?_⟩
  · exact @Continuous.comp _ _ _ _ (TestSection.supportTopology (tsupport χ)) _
      (fun s => ⟨cutoff hV hχ hχc hχV s, by
        rw [toKernel_cutoff]; exact tsupport_smul_subset_left χ _⟩) _
      (TestSection.continuous_iff.1 (e ⟨F, hF⟩).continuous _ hχc)
      (continuous_induced_rng.2 (continuous_cutoff hV hχ hχc hχV))
  · exact (he _ _).trans (hF.apply_congr hc (TestSection.isTestKernel _).1 ht
      (eventually_nhdsSet_iff_forall.1 ((eventuallyEq_cutoff hV hχ hχc hχV h1 s).trans h.symm)))

/-- Each continuous linear form on the smooth sections over `V` is a functional with compact support
in `V`. -/
theorem OpenSection.exists_isDistribution (hV : IsOpen V) (T : OpenSection E k V →L[ℝ] ℝ) :
    ∃ F : Functional E k, IsDistribution F ∧ IsCompact (distSupport F) ∧ distSupport F ⊆ V ∧
      ∀ s t, IsSmoothKernel t → t =ᶠ[𝓝ˢ (distSupport F)] toKernel s → T s = F t := by
  obtain ⟨L, hLV, hL, hT⟩ := exists_isCompact hV T
  obtain ⟨e, he⟩ := exists_equiv_testSection_dual E k
  obtain ⟨⟨F, hF⟩, hFT⟩ := e.surjective ⟨T.toLinearMap ∘ₗ restrict V,
    TestSection.continuous_iff.2 fun K _ => by
      let := TestSection.smoothTopology E k
      exact (T.continuous.comp (continuous_restrict hV)).comp continuous_induced_dom⟩
  have hr (s : TestSection E k) : F (TestSection.toKernel s) = T (restrict V s) :=
    (he ⟨F, hF⟩ s).symm.trans (DFunLike.congr_fun hFT s)
  have hFL : distSupport F ⊆ L := by
    intro x hx
    by_contra hxL
    obtain ⟨s, hs, hsL, hne⟩ := hx Lᶜ hL.isClosed.isOpen_compl hxL
    refine hne ((hF.isTestFunctional.apply_projectKernel s hs).symm.trans
      ((hr hs.toTestSection).trans (hT _ ((eventuallyEq_restrict hV hLV _).symm.trans ?_))))
    filter_upwards [(isClosed_tsupport s).isOpen_compl.mem_nhdsSet.2
      (subset_compl_comm.1 hsL)] with y hy
    exact funext fun α => Finset.sum_eq_zero fun β _ => by
      rw [image_eq_zero_of_notMem_tsupport hy, Pi.zero_apply, mul_zero]
  have hFc : IsCompact (distSupport F) := hL.of_isClosed_subset (isClosed_distSupport F) hFL
  refine ⟨F, hF, hFc, hFL.trans hLV, fun s t ht h => ?_⟩
  obtain ⟨χ, hχ, hχc, hχV, h1⟩ := exists_pow_cutoff (n := n) hL hV hLV
  have hχs := eventuallyEq_cutoff hV hχ hχc hχV h1 s
  have h0 : T (s - restrict V (cutoff hV hχ hχc hχV s)) = 0 := hT _ (by
    filter_upwards [hχs, eventuallyEq_restrict hV hLV (cutoff hV hχ hχc hχV s)] with y hy hy'
    rw [map_sub, Pi.sub_apply, ← hy', hy, sub_self, Pi.zero_apply])
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, ← hr]
  exact hF.apply_congr hFc (TestSection.isTestKernel _).1 ht (eventually_nhdsSet_iff_forall.1
    ((hχs.filter_mono (nhdsSet_mono hFL)).trans h.symm))

/-- **Functionals with compact support in `U` are the continuous linear forms** on the smooth
sections of `E^{⊠ k}` over `U^k`.  The value at a section is the value at each smooth array on `M^k`
that agrees with it near the support. -/
theorem exists_equiv_openSection_dual (E : FieldBundle n M) (k : ℕ) {U : Set M} (hU : IsOpen U) :
    ∃ e : {F : Functional E k // IsDistribution F ∧ HasCompactSupportIn F U} ≃
        (OpenSection E k (univ.pi fun _ => U) →L[ℝ] ℝ),
      ∀ F s t, IsSmoothKernel t → t =ᶠ[𝓝ˢ (distSupport F.1)] toKernel s → e F s = F.1 t := by
  have hV : IsOpen (univ.pi fun _ : Fin k => U) := isOpen_set_pi finite_univ fun _ _ => hU
  choose e he using fun F : {F : Functional E k // IsDistribution F ∧ HasCompactSupportIn F U} =>
    F.2.1.exists_openSection_dual hV (hasCompactSupportIn_iff.1 F.2.2).1
      (hasCompactSupportIn_iff.1 F.2.2).2
  have hr (F) {t : Kernel E k} (ht : IsTestKernel t) :
      e F (restrict _ ht.toTestSection) = F.1 t :=
    (he F _ _ ht.projectKernel.1 (eventuallyEq_restrict hV (hasCompactSupportIn_iff.1 F.2.2).2
      ht.toTestSection)).trans (F.2.1.isTestFunctional.apply_projectKernel t ht)
  refine ⟨Equiv.ofBijective e ⟨fun F G h => ?_, fun T => ?_⟩, he⟩
  · exact Subtype.ext (F.2.1.ext_of_testKernel G.2.1 fun t ht => by rw [← hr F ht, h, hr G ht])
  · obtain ⟨F, hF, hFc, hFV, hT⟩ := exists_isDistribution hV T
    let F' : {F : Functional E k // IsDistribution F ∧ HasCompactSupportIn F U} :=
      ⟨F, hF, hasCompactSupportIn_iff.2 ⟨hFc, hFV⟩⟩
    refine ⟨F', ContinuousLinearMap.ext fun s => ?_⟩
    obtain ⟨χ, hχ, hχc, hχV, h1⟩ := exists_pow_cutoff (n := n) hFc hV hFV
    have h := eventuallyEq_cutoff hV hχ hχc hχV h1 s
    exact (he F' s _ (TestSection.isTestKernel _).1 h).trans
      (hT s _ (TestSection.isTestKernel _).1 h).symm

end BVTheory
