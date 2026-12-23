/-
Preimages of small sets under submersions.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets.SingularElements
import Canon.Lemmas.Goldman.LieGroup.CycleForm

/-!
# Small sets under submersions

Near a point where a continuously differentiable map has surjective derivative, the preimage of a
set covered by images of a space of dimension `k` is covered by images of one of dimension `k` plus
the dimension of the source less that of the target.  In particular a group valued map with
surjective velocity takes singular values only on a set covered from dimension three less than
that of its source.

## Main results

* `Goldman.CompactErgodicity.exists_local_cover_preimage`: the preimage near a point.
* `Goldman.CompactErgodicity.exists_cover_singular_values`: singular values of submersions.
-/

open Filter Function Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

open LieGroup LieGroup.ChartCalculus

/-- **Preimages under submersions.**  Near a point where the derivative is onto, the preimage of
countably many continuously differentiable images of a space is covered by countably many images
of any space of its dimension plus the difference of dimensions. -/
theorem exists_local_cover_preimage {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {k : ℕ}
    (hk : finrank ℝ P + finrank ℝ X ≤ k + finrank ℝ E) {ι : Type*} {f : ι → P → M}
    {D : ι → Set P} (hD : ∀ i, IsOpen (D i)) (hf : ∀ i, ContMDiffOn 𝓘(ℝ, P) I 1 (f i) (D i))
    {s : Set M} (hs : s ⊆ ⋃ i, f i '' D i) {φ : X → M} {x₀ : X}
    (hφ : ContMDiffAt 𝓘(ℝ, X) I 1 φ x₀)
    (hsurj : Surjective (fderiv ℝ (extChartAt I (φ x₀) ∘ φ) x₀)) :
    ∃ (g : ι → EuclideanSpace ℝ (Fin k) → X) (D' : ι → Set (EuclideanSpace ℝ (Fin k))),
      (∀ i, IsOpen (D' i) ∧ ContDiffOn ℝ 1 (g i) (D' i)) ∧
      ∃ O ∈ 𝓝 x₀, ∀ x ∈ O, φ x ∈ s → x ∈ ⋃ i, g i '' D' i := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  set c := extChartAt I (φ x₀)
  set A := fderiv ℝ (c ∘ φ) x₀
  have hg : ContDiffAt ℝ 1 (c ∘ φ) x₀ := (contMDiffAt_extChartAt.comp x₀ hφ).contDiffAt
  set K := LinearMap.ker A.toLinearMap
  obtain ⟨π, hπ⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let πc : X →L[ℝ] K := LinearMap.toContinuousLinearMap π
  have hdim : finrank ℝ E + finrank ℝ K = finrank ℝ X := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rwa [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
  have hinj : Injective (A.prod πc).toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hA : v ∈ K := congrArg Prod.fst hv
    exact congrArg Subtype.val ((LinearMap.congr_fun hπ ⟨v, hA⟩).symm.trans (congrArg Prod.snd hv))
  let e : X ≃L[ℝ] E × K := (LinearEquiv.ofBijective (A.prod πc).toLinearMap ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_prod, hdim])).1 hinj⟩).toContinuousLinearEquiv
  let Ψ : X → E × K := fun x => (c (φ x), πc x)
  have hΨ : ContDiffAt ℝ 1 Ψ x₀ := hg.prodMk πc.contDiff.contDiffAt
  have hΨd : HasFDerivAt Ψ (e : X →L[ℝ] E × K) x₀ :=
    ((hg.differentiableAt one_ne_zero).hasFDerivAt.prodMk πc.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  set χ := hΨ.localInverse hΨd one_ne_zero
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1
    ((hΨ.to_localInverse hΨd one_ne_zero).eventually (by simp))
  obtain ⟨L, hL⟩ := exists_clm_surjective (P × K) (k := k) (by rw [finrank_prod]; omega)
  -- the parameters
  let S : ι → Set P := fun i => D i ∩ f i ⁻¹' c.source
  have hS : ∀ i, IsOpen (S i) := fun i =>
    (hf i).continuousOn.isOpen_inter_preimage (hD i) (isOpen_extChartAt_source _)
  let T : ι → P × K → E × K := fun i u => (c (f i u.1), u.2)
  have hT : ∀ i, ContDiffOn ℝ 1 (T i) (S i ×ˢ univ) := fun i => by
    have h : ContDiffOn ℝ 1 (c ∘ f i) (S i) :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp ((hf i).mono inter_subset_left)
        fun u hu => by simpa only [c, extChartAt_source, mem_preimage] using hu.2)
    exact (h.comp contDiff_fst.contDiffOn fun u hu => hu.1).prodMk contDiff_snd.contDiffOn
  refine ⟨fun i q => χ (T i (L q)), fun i => L ⁻¹' (S i ×ˢ univ ∩ T i ⁻¹' V), fun i =>
    ⟨((hT i).continuousOn.isOpen_inter_preimage ((hS i).prod isOpen_univ) hVo).preimage
      L.continuous, ?_⟩, _, inter_mem (hφ.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) (φ x₀))) (inter_mem
        (hΨ.continuousAt.preimage_mem_nhds (hVo.mem_nhds hxV))
        (hΨ.hasStrictFDerivAt' hΨd one_ne_zero).eventually_left_inverse), fun x hx hxs => ?_⟩
  · exact ContDiffOn.comp (t := V) (fun y hy => (hV y hy).contDiffWithinAt)
      ((hT i).comp L.contDiff.contDiffOn fun q hq => hq.1) fun q hq => hq.2
  · obtain ⟨hxc, hxV', hxl⟩ := hx
    obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 (hs hxs)
    obtain ⟨q, hq⟩ := hL (p, πc x)
    have hTq : T i (L q) = Ψ x := by simp [T, Ψ, hq, hpx]
    have hq1 : L q ∈ S i ×ˢ univ := by
      rw [hq]
      exact ⟨⟨hp, show f i p ∈ c.source from hpx ▸ hxc⟩, mem_univ _⟩
    exact mem_iUnion.2 ⟨i, q, ⟨hq1, show T i (L q) ∈ V from hTq ▸ hxV'⟩,
      (congrArg χ hTq).trans hxl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

include hB hpos in
/-- **Singular values of submersions.**  The points of an open set at which a group valued map
with surjective velocity takes a singular value are covered by countably many continuously
differentiable images of a space of dimension three less than that of the source. -/
theorem exists_cover_singular_values {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {W : Set X} (hW : IsOpen W) {φ : X → G}
    (hφ : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E) 1 φ W)
    (hsurj : ∀ x ∈ W, Surjective (rightLogDeriv 𝓘(ℝ, E) φ x)) :
    ∃ (g : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ X - 3)) → X)
      (D : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ X - 3)))),
      (∀ i, IsOpen (D i) ∧ ContDiffOn ℝ 1 (g i) (D i)) ∧
      W ∩ φ ⁻¹' {g : G | ∃ x y, chartAd 𝓘(ℝ, E) g x = x ∧ chartAd 𝓘(ℝ, E) g y = y ∧
        structureForm 𝓘(ℝ, E) G x y ≠ 0} ⊆ ⋃ i, g i '' D i := by
  set Sg := {g : G | ∃ x y, chartAd 𝓘(ℝ, E) g x = x ∧ chartAd 𝓘(ℝ, E) g y = y ∧
    structureForm 𝓘(ℝ, E) G x y ≠ 0}
  rcases Sg.eq_empty_or_nonempty with h | ⟨g₀, a, b, -, -, hab⟩
  · exact ⟨fun _ _ => 0, fun _ => ∅, fun _ => ⟨isOpen_empty, contDiffOn_empty⟩, by simp [h]⟩
  have h3 : 3 ≤ finrank ℝ E := by
    simpa [finrank_top] using finrank_center_add_three_le Bc hB hpos (z := ⊤) (c := ⊥)
      (fun _ _ _ _ => trivial) bot_le (fun e he a _ => by rw [(Submodule.mem_bot ℝ).1 he, map_zero])
      (x := a) trivial (y := b) trivial hab
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  obtain ⟨f, D, hfD, hcov⟩ := exists_cover_singularElements Bc hB hpos
  choose! g D' hgD O hO hsub using fun (x : X) (hx : x ∈ W) => by
    refine exists_local_cover_preimage (k := finrank ℝ X - 3)
      (by rw [finrank_euclideanSpace_fin]; omega) (fun i => (hfD i).1)
      (f := fun i q => (φ x)⁻¹ * f i q) (fun i => contMDiffOn_const.mul (hfD i).2)
      (s := (fun k => (φ x)⁻¹ * k) '' Sg) ?_ (φ := fun y => (φ x)⁻¹ * φ y) (x₀ := x)
      (contMDiffAt_const.mul (hφ.contMDiffAt (hW.mem_nhds hx))) ?_
    · rintro _ ⟨k, hk, rfl⟩
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 (hcov hk)
      exact mem_iUnion.2 ⟨i, q, hq, rfl⟩
    · rw [inv_mul_cancel]
      intro y
      obtain ⟨w, hw⟩ := hsurj x hx (chartAd 𝓘(ℝ, E) (φ x) y)
      refine ⟨w, ?_⟩
      have hl : ∀ z : E, chartAd 𝓘(ℝ, E) (φ x)⁻¹ (chartAd 𝓘(ℝ, E) (φ x) z) = z := fun z => by
        simpa using chartAd_apply_inv 𝓘(ℝ, E) (φ x)⁻¹ z
      have h := congrArg (chartAd 𝓘(ℝ, E) (φ x)⁻¹) hw
      simp only [rightLogDeriv, ContinuousLinearMap.comp_apply, hl] at h
      exact h
  obtain ⟨t, htW, htc, hcovW⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := O) (s := W)
    fun x hx => mem_nhdsWithin_of_mem_nhds (hO x hx)
  have := htc.to_subtype
  obtain ⟨g', E', hg', hsub'⟩ := exists_nat_family (ι := t × ℕ)
    (p := fun (h : EuclideanSpace ℝ (Fin (finrank ℝ X - 3)) → X) T =>
      IsOpen T ∧ ContDiffOn ℝ 1 h T)
    (fun _ => ⟨isOpen_empty, contDiffOn_empty⟩) (f := fun j => g j.1 j.2)
    (D := fun j => D' j.1 j.2) fun j => hgD _ (htW j.1.2) j.2
  refine ⟨g', E', hg', fun x ⟨hxW, hxS⟩ => hsub' ?_⟩
  obtain ⟨x₀, hx₀, hxO⟩ := mem_iUnion₂.1 (hcovW hxW)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub x₀ (htW hx₀) x hxO (mem_image_of_mem _ hxS))
  exact mem_iUnion.2 ⟨(⟨x₀, hx₀⟩, i), hi⟩

end Goldman.CompactErgodicity
