/-
Framed curves lifted along an equidimensional immersion.
-/
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Lifts of framed curves

A continuous curve in a manifold is smooth on `[0, 1]` when its image under an immersion is, and
a field of tangent vectors along it is smooth when its image under a map with bijective
differentials is.

## Main results

* `Manifold.contMDiffOn_Icc_of_comp_immersion`
* `Manifold.contMDiffOn_vector_of_comp_bijective`
* `Manifold.contMDiffWithinAt_vector_smul_add`
* `Manifold.contMDiffWithinAt_vector_collar`: vectors pushed along a slice of a product.
-/

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace G Q] [IsManifold J ∞ Q]

/-- A curve whose image under an immersion is smooth on `[0, 1]` is smooth there. -/
theorem contMDiffOn_Icc_of_comp_immersion [T2Space Q] {f : M → Q} (hf : ContMDiff I J ∞ f)
    (hd : ∀ y, Injective (mfderiv I J f y)) {T : ℝ → M} (hT : ContinuousOn T (Icc 0 1))
    (hfT : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (f ∘ T) (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ T (Icc 0 1) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hg : ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => T t :=
    contMDiff_of_comp_immersion hf hd (continuousOn_iff_continuous_domRestrict.1 hT)
      (hfT.comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2)
  exact (contMDiffOn_comp_projIcc_iff.2 hg).congr fun t ht => by simp [projIcc_of_mem _ ht]

omit [FiniteDimensional ℝ F] in
/-- A field along a map is smooth when its image under a map with bijective differentials is. -/
theorem contMDiffOn_vector_of_comp_bijective {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {K : Set N}
    {f : M → Q} (hf : ContMDiff I J ∞ f) (hd : ∀ y, Bijective (mfderiv I J f y))
    {T : N → M} (hT : ContMDiffOn I' I ∞ T K) {v : ∀ s, TangentSpace I (T s)}
    (hv : ContMDiffOn I' J.tangent ∞
      (fun s => (⟨f (T s), mfderiv I J f (T s) (v s)⟩ : TangentBundle J Q)) K) :
    ContMDiffOn I' I.tangent ∞ (fun s => (⟨T s, v s⟩ : TangentBundle I M)) K := by
  intro s₀ hs₀
  set x₀ := T s₀
  set A : N → (E →L[ℝ] F) := fun s => inTangentCoordinates I J id f (mfderiv I J f) x₀ (T s)
    with hA
  set n : N → F := fun s =>
    (trivializationAt F (TangentSpace J) (f x₀) ⟨f (T s), mfderiv I J f (T s) (v s)⟩).2 with hn
  set w : N → E := fun s => (trivializationAt E (TangentSpace I) x₀ ⟨T s, v s⟩).2 with hw
  have hAs : ContMDiffWithinAt I' 𝓘(ℝ, E →L[ℝ] F) ∞ A K s₀ :=
    ((hf x₀).mfderiv_const (m := ∞) (by simp)).comp_contMDiffWithinAt s₀ (hT s₀ hs₀)
  have hns : ContMDiffWithinAt I' 𝓘(ℝ, F) ∞ n K s₀ :=
    ((contMDiffWithinAt_totalSpace).1 (hv s₀ hs₀)).2
  have hsrc : ∀ᶠ s in 𝓝[K] s₀, T s ∈ (chartAt H x₀).source ∧
      f (T s) ∈ (chartAt G (f x₀)).source :=
    ((hT s₀ hs₀).continuousWithinAt.eventually_mem (chart_source_mem_nhds H x₀)).and
      (((hf.continuous.continuousAt).comp_continuousWithinAt
        (hT s₀ hs₀).continuousWithinAt).eventually_mem (chart_source_mem_nhds G (f x₀)))
  have key : ∀ᶠ s in 𝓝[K] s₀, A s (w s) = n s := hsrc.mono fun s hs => by
    have h1 := (tangentBundleCore I M).coordChange_comp (achart H (T s)) (achart H x₀)
      (achart H (T s)) (T s) ⟨⟨mem_chart_source H (T s), hs.1⟩, mem_chart_source H (T s)⟩ (v s)
    have h2 := (tangentBundleCore I M).coordChange_self (achart H (T s)) _
      (mem_chart_source H (T s)) (v s)
    show inTangentCoordinates I J id f (mfderiv I J f) x₀ (T s) (w s) = n s
    rw [inTangentCoordinates_eq (I := I) (I' := J) id f (mfderiv I J f) hs.1 hs.2]
    exact congrArg (fun z => (tangentBundleCore J Q).coordChange (achart G (f (T s)))
      (achart G (f x₀)) (f (T s)) (mfderiv I J f (T s) z)) (h1.trans h2)
  have hinv : (A s₀).IsInvertible := by
    rw [show A s₀ = mfderiv I J f x₀ from ContinuousLinearMap.ext fun u => by
      show inTangentCoordinates I J id f (mfderiv I J f) x₀ x₀ u = _
      rw [inTangentCoordinates_eq (I := I) (I' := J) id f (mfderiv I J f)
        (mem_chart_source H x₀) (mem_chart_source G (f x₀))]
      exact ((tangentBundleCore J Q).coordChange_self (achart G (f x₀)) _
        (mem_chart_source G (f x₀)) _).trans (congrArg (mfderiv I J f x₀)
          ((tangentBundleCore I M).coordChange_self (achart H x₀) _ (mem_chart_source H x₀) u))]
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have : T2Space (TangentSpace I x₀) := inferInstanceAs (T2Space E)
    let L : E →L[ℝ] F := mfderiv I J f x₀
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap (hd x₀)).toContinuousLinearEquiv, rfl⟩
  obtain ⟨e, he⟩ := hinv
  have hcinv : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E) (A s₀) := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    exact he ▸ contDiffAt_map_inverse e
  have hev : ∀ᶠ s in 𝓝[K] s₀, w s = (A s).inverse (n s) := by
    have hopen : ∀ᶠ s in 𝓝[K] s₀, A s ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
      have : CompleteSpace E := FiniteDimensional.complete ℝ E
      exact hAs.continuousWithinAt.eventually_mem
        (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, he⟩)
    filter_upwards [key, hopen] with s hs ⟨e', he'⟩
    rw [← hs, ← he', ContinuousLinearMap.inverse_equiv]
    exact (e'.symm_apply_apply _).symm
  refine contMDiffWithinAt_totalSpace.2 ⟨hT s₀ hs₀, ?_⟩
  refine ((hcinv.contMDiffAt.comp_contMDiffWithinAt s₀ hAs).clm_apply hns)
    |>.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hs₀)

omit [FiniteDimensional ℝ E] in
/-- Combinations of smooth fields along one map are smooth. -/
theorem contMDiffWithinAt_vector_smul_add {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {K : Set N} {s₀ : N}
    {T : N → M} {a : N → ℝ} {v w : ∀ s, TangentSpace I (T s)} (hs₀ : s₀ ∈ K)
    (ha : ContMDiffWithinAt I' 𝓘(ℝ, ℝ) ∞ a K s₀)
    (hv : ContMDiffWithinAt I' I.tangent ∞ (fun s => (⟨T s, v s⟩ : TangentBundle I M)) K s₀)
    (hw : ContMDiffWithinAt I' I.tangent ∞ (fun s => (⟨T s, w s⟩ : TangentBundle I M)) K s₀) :
    ContMDiffWithinAt I' I.tangent ∞
      (fun s => (⟨T s, a s • v s + w s⟩ : TangentBundle I M)) K s₀ := by
  obtain ⟨hT, hv'⟩ := contMDiffWithinAt_totalSpace.1 hv
  obtain ⟨-, hw'⟩ := contMDiffWithinAt_totalSpace.1 hw
  refine contMDiffWithinAt_totalSpace.2 ⟨hT, ?_⟩
  have hev : ∀ᶠ s in 𝓝[K] s₀,
      (trivializationAt E (TangentSpace I) (T s₀) ⟨T s, a s • v s + w s⟩).2 =
        a s • (trivializationAt E (TangentSpace I) (T s₀) ⟨T s, v s⟩).2 +
          (trivializationAt E (TangentSpace I) (T s₀) ⟨T s, w s⟩).2 := by
    filter_upwards [hT.continuousWithinAt.eventually_mem
      ((trivializationAt E (TangentSpace I) (T s₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) (T s₀)))] with s hs
    have hl := (trivializationAt E (TangentSpace I) (T s₀)).linear ℝ hs
    exact (hl.map_add _ _).trans (congrArg (· + _) (hl.map_smul _ _))
  exact ((ha.smul hv').add hw').congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hs₀)

omit [FiniteDimensional ℝ E] in
/-- A vector of the second factor pushed along the slices of a product is a smooth field along the
line of the first factor. -/
theorem contMDiffWithinAt_vector_collar {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {K : Set N} {s₀ : N}
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
    [IsManifold I₁ ∞ L]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S]
    [IsManifold I₂ ∞ S] {c : L × S → M} (hc : ContMDiff (I₁.prod I₂) I ∞ c) {l : N → L}
    (hl : ContMDiffWithinAt I' I₁ ∞ l K s₀) (y : S) (v : TangentSpace I₂ y) :
    ContMDiffWithinAt I' I.tangent ∞ (fun s => (⟨c (l s, y),
      mfderiv I₂ I (fun z => c (l s, z)) y v⟩ : TangentBundle I M)) K s₀ := by
  have hsec : ContMDiffWithinAt I' (I₁.prod I₂).tangent ∞ (fun s =>
      ((equivTangentBundleProd I₁ L I₂ S).symm
        (⟨l s, 0⟩, ⟨y, v⟩) : TangentBundle (I₁.prod I₂) (L × S))) K s₀ :=
    contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp_contMDiffWithinAt s₀
      (((Bundle.contMDiff_zeroSection (IB := I₁) ℝ (TangentSpace I₁ : L → Type _)
        (n := ∞)).contMDiffAt.comp_contMDiffWithinAt s₀ hl).prodMk contMDiffWithinAt_const)
  refine ((hc.contMDiff_tangentMap (by simp)).contMDiffAt.comp_contMDiffWithinAt s₀
    hsec).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_) ?_ <;>
  · refine TotalSpace.ext rfl (heq_of_eq ?_)
    exact ((mfderiv_prod_eq_add_apply (p := (_, y)) (v := ((0, v) : E₁ × E₂))
      (hc.mdifferentiableAt (by simp))).trans
        ((congrArg (· + _) (map_zero _)).trans (zero_add _))).symm

end Manifold

end
