/-
Critical values of a Fredholm map near a point.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.FloerAnalysis.SS.NormalForm
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Critical values of a Fredholm map near a point

In the normal form `(y, k) ↦ (y, h (y, k))` of a Fredholm map the kernel variable runs over a
space of finite dimension, so on a small closed product of balls the image of the critical points
is closed, and by the theorem of Morse and Sard for each slice `h (y, ·)` it has no interior.

## Main results

* `FloerAnalysis.exists_nhds_critical_values`: each point has a neighbourhood on which the
  critical values are closed with empty interior.
-/

open Set Filter Function Module ContinuousLinearMap Metric
open scoped Topology ContDiff

namespace FloerAnalysis

section Family

variable {R K C : Type*} [TopologicalSpace R] [TopologicalSpace K]
  [TopologicalSpace C] [T2Space C] {h : R × K → C} {S : Set (R × K)}

/-- The image of a closed set with compact projection to the second factor under
`(y, k) ↦ (y, h (y, k))` is closed. -/
theorem isClosed_image_prodMk_fst {B : Set K} (hB : IsCompact B) (hS : IsClosed S)
    (hSB : ∀ z ∈ S, z.2 ∈ B) (hh : ContinuousOn h S) :
    IsClosed ((fun z => (z.1, h z)) '' S) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  let j : (R × C) × B → R × K := fun w => (w.1.1, w.2)
  have hj : Continuous j :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hP : IsClosed (j ⁻¹' S ∩ (fun w => (h (j w), w.1.2)) ⁻¹' diagonal C) :=
    ((hh.comp hj.continuousOn fun w hw => hw).prodMk
      (continuous_snd.comp continuous_fst).continuousOn).preimage_isClosed_of_isClosed
      (hS.preimage hj) isClosed_diagonal
  convert! isClosedMap_fst_of_compactSpace _ hP using 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨((z.1, h z), ⟨z.2, hSB z hz⟩), ⟨hz, rfl⟩, rfl⟩
  · rintro _ ⟨w, ⟨hw, hwd⟩, rfl⟩
    exact ⟨j w, hw, Prod.ext rfl hwd⟩

omit [TopologicalSpace K] [T2Space C] in
/-- If the image of each slice misses a dense set, the image under `(y, k) ↦ (y, h (y, k))` has
empty interior. -/
theorem interior_image_prodMk_fst (hS : ∀ y, Dense ((fun k => h (y, k)) '' {k | (y, k) ∈ S})ᶜ) :
    interior ((fun z => (z.1, h z)) '' S) = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw => ?_
  obtain ⟨c, hc, hcint⟩ := (hS w.1).exists_mem_open
    (isOpen_interior.preimage (Continuous.prodMk continuous_const continuous_id)) ⟨w.2, hw⟩
  obtain ⟨z, hz, hzc⟩ := interior_subset hcint
  have h1 : z.1 = w.1 := congrArg Prod.fst hzc
  have h2 : h z = c := congrArg Prod.snd hzc
  refine hc ⟨z.2, ?_, ?_⟩
  · show (w.1, z.2) ∈ S
    rwa [← h1]
  · show h (w.1, z.2) = c
    rwa [← h1]

end Family

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Critical values near a point.**  If the derivative at `a` of a `C^k` map is Fredholm of
index less than `k`, then `a` has a neighbourhood on which the values at critical points form a
closed set with empty interior. -/
theorem exists_nhds_critical_values {U : Set X} (hU : IsOpen U) {f : X → Y} {k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ k f U) {a : X} (ha : a ∈ U) (hT : (fderiv ℝ f a).IsFredholm)
    (hidx : (fderiv ℝ f a).toLinearMap.index < k) :
    ∃ N ∈ 𝓝 a, N ⊆ U ∧ IsClosed (f '' (N ∩ {x | ¬Surjective (fderiv ℝ f x)})) ∧
      interior (f '' (N ∩ {x | ¬Surjective (fderiv ℝ f x)})) = ∅ := by
  have hk0 : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  obtain ⟨K, C, hC, σ, Φ, h, hK, hCdim, haΦ, hΦU, hh, -, -, hnf, hcrit⟩ :=
    exists_fredholm_normalForm hU hk0 hf ha
      ((hf.differentiableOn hk0).differentiableAt (hU.mem_nhds ha)).hasFDerivAt hT
  have hKfd : FiniteDimensional ℝ K := hK ▸ hT.finite_ker
  have hdim : finrank ℝ K < finrank ℝ C + k := by
    rw [LinearMap.index_eq_finrank_sub] at hidx
    rw [hK, hCdim]
    omega
  obtain ⟨ε, hε, hball⟩ :=
    nhds_basis_closedBall.mem_iff.1 (Φ.open_target.mem_nhds (Φ.map_source haΦ))
  set S := {z | z ∈ closedBall (Φ a) ε ∧
    ¬Surjective (fderiv ℝ (fun k => h (z.1, k)) z.2)} with hSdef
  have hS : IsClosed S := by
    have hfib : ∀ z ∈ Φ.target, fderiv ℝ (fun k => h (z.1, k)) z.2
        = fderiv ℝ h z ∘L .inr ℝ (fderiv ℝ f a).range K := fun z hz => by
      have hd : HasFDerivAt h (fderiv ℝ h z) (z.1, z.2) :=
        ((hh.differentiableOn hk0).differentiableAt (Φ.open_target.mem_nhds hz)).hasFDerivAt
      exact (hd.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv
    have hc : ContinuousOn (fun z => fderiv ℝ (fun k => h (z.1, k)) z.2) (closedBall (Φ a) ε) := by
      have hc' : ContinuousOn (fderiv ℝ h) Φ.target :=
        hh.continuousOn_fderiv_of_isOpen Φ.open_target (ENat.one_le_iff_ne_zero_withTop.mpr hk0)
      exact ((hc'.mono hball).clm_comp continuousOn_const).congr fun z hz => hfib z (hball hz)
    exact hc.preimage_isClosed_of_isClosed isClosed_closedBall
      (MorseSard.isOpen_setOf_surjective (E := K) (F := C)).isClosed_compl
  have hSt : S ⊆ Φ.target := fun z hz => hball hz.1
  set g : (fderiv ℝ f a).range × K → (fderiv ℝ f a).range × C := fun z => (z.1, h z)
  set N := Φ.source ∩ Φ ⁻¹' closedBall (Φ a) ε
  have himage : σ.toHomeomorph '' (f '' (N ∩ {x | ¬Surjective (fderiv ℝ f x)})) = g '' S := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, ⟨⟨hx, hxb⟩, hxc⟩, rfl⟩, rfl⟩
      exact ⟨Φ x, ⟨hxb, fun hs => hxc ((hcrit x hx).2 hs)⟩, (hnf x hx).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hxs := Φ.map_target (hSt hz)
      have hΦx := Φ.right_inv (hSt hz)
      refine ⟨_, ⟨Φ.symm z, ⟨⟨hxs, ?_⟩, fun hs => hz.2 ?_⟩, rfl⟩, ?_⟩
      · show Φ (Φ.symm z) ∈ closedBall (Φ a) ε
        rw [hΦx]
        exact hz.1
      · have := (hcrit _ hxs).1 hs
        rwa [hΦx] at this
      · show σ (f (Φ.symm z)) = _
        rw [hnf _ hxs, hΦx]
  refine ⟨N, Filter.inter_mem (Φ.open_source.mem_nhds haΦ)
    ((Φ.continuousAt haΦ).preimage_mem_nhds (closedBall_mem_nhds _ hε)), fun x hx => hΦU hx.1,
    ?_, ?_⟩
  · rw [← σ.toHomeomorph.isClosed_image, himage]
    refine isClosed_image_prodMk_fst (isCompact_closedBall (Φ a).2 ε) hS (fun z hz => ?_)
      (hh.continuousOn.mono hSt)
    have hz1 := hz.1
    rw [← closedBall_prod_same] at hz1
    exact hz1.2
  · refine (image_eq_empty (f := σ.toHomeomorph)).1 ?_
    rw [σ.toHomeomorph.image_interior, himage]
    refine interior_image_prodMk_fst fun y => ?_
    have hV : IsOpen {k | (y, k) ∈ Φ.target} :=
      Φ.open_target.preimage (Continuous.prodMk continuous_const continuous_id)
    have hd := MorseSard.dense_compl_image_not_surjective_fderiv hk hdim hV
      (hh.comp (contDiff_prodMk_right y).contDiffOn fun k hk => hk)
    refine hd.mono (compl_subset_compl.2 (image_mono ?_))
    exact fun k hk => ⟨hSt hk, hk.2⟩

end FloerAnalysis
