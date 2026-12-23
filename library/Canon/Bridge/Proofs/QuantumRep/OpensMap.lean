/-
Maps read between open subsets, and connected pieces of families of bands.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.ComponentCount

/-!
# Maps between open subsets and connected pieces of bands

## Main definitions and results

* `QuantumRep.opensMap`: a map of manifolds read between open subsets.
* `QuantumRep.preserves_opensMap`: it preserves restricted orientations.
* `QuantumRep.exists_band_eq_of_isConnected`: a connected closed piece of the set swept out by a
  family of bands is one of the bands.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

/-! ### Maps between open subsets -/

section OpensMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N} {f : M → N}

/-- A map of manifolds read between open subsets. -/
def opensMap (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N) (f : M → N)
    (h : ∀ x : U, f x ∈ V) (x : U) : V :=
  ⟨f x, h x⟩

/-- A smooth map read between open subsets is smooth. -/
theorem contMDiff_opensMap (hf : ContMDiff I I' ∞ f) (h : ∀ x : U, f x ∈ V) :
    ContMDiff I I' ∞ (opensMap U V f h) :=
  (ContMDiff.subtypeVal_comp_iff V _).1 (hf.comp contMDiff_subtype_val)

/-- An injective map read between open subsets is injective. -/
theorem injective_opensMap (hf : Injective f) (h : ∀ x : U, f x ∈ V) :
    Injective (opensMap U V f h) := fun _ _ hxy =>
  Subtype.ext (hf (congrArg Subtype.val hxy))

/-- The differential of a map read between open subsets is that of the map. -/
theorem mfderiv_opensMap (hf : ContMDiff I I' ∞ f) (h : ∀ x : U, f x ∈ V) (x : U) :
    mfderiv I I' (opensMap U V f h) x = mfderiv I I' f (x : M) := by
  have h1 : mfderiv I I' ((Subtype.val : V → N) ∘ opensMap U V f h) x =
      mfderiv I I' (opensMap U V f h) x := by
    rw [mfderiv_comp x ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((contMDiff_opensMap hf h).mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  have h2 : mfderiv I I' (f ∘ (Subtype.val : U → M)) x = mfderiv I I' f (x : M) := by
    rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.comp_id _
  rw [← h1, ← h2]
  rfl

variable [IsManifold I ∞ M] [IsManifold I' ∞ N]

/-- An orientation-preserving map read between open subsets preserves the restricted
orientations. -/
theorem preserves_opensMap {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N}
    (hf : ContMDiff I I' ∞ f) (ho : o.Preserves o' f) (h : ∀ x : U, f x ∈ V) :
    (o.restrictOpens U).Preserves (o'.restrictOpens V) (opensMap U V f h) := by
  intro x
  obtain ⟨A, hA, hAo⟩ := ho (x : M)
  refine ⟨A, fun v => ?_, hAo⟩
  rw [mfderiv_opensMap hf h]
  exact hA v

end OpensMap

/-! ### A connected piece of a family of bands -/

/-- A connected closed piece of the set swept out by a family of bands is one of the bands. -/
theorem exists_band_eq_of_isConnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : Skein.IsBandFamily I b) {C U : Set M} (hU : IsConnected U) (hUcl : IsClosed U)
    (hC : IsClosed C) (hUC : Disjoint U C) (h : Skein.bandSet b = C ∪ U) :
    ∃ k, Skein.band b k = U := by
  obtain ⟨y, hy⟩ := hU.nonempty
  rw [Skein.bandSet_eq_iUnion] at h
  obtain ⟨k, hk⟩ := mem_iUnion.1 (h.ge (Or.inr hy))
  refine ⟨k, subset_antisymm ?_ fun x hx => ?_⟩
  · exact (isPreconnected_iff_subset_of_disjoint_closed.1 (hb.isConnected_band k).isPreconnected
      C U hC hUcl ((subset_iUnion _ k).trans h.subset)
      (by rw [hUC.symm.inter_eq, inter_empty])).resolve_left fun hc =>
        disjoint_left.1 hUC hy (hc hk)
  · have hcl : IsClosed (⋃ l ∈ {l | l ≠ k}, Skein.band b l) :=
      (Set.toFinite _).isClosed_biUnion fun l _ => (hb.isCompact_band l).isClosed
    have hdj : Disjoint (Skein.band b k) (⋃ l ∈ {l | l ≠ k}, Skein.band b l) :=
      disjoint_iUnion₂_right.2 fun l hl => hb.pairwise_disjoint_band (Ne.symm hl)
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hU.isPreconnected _ _
      (hb.isCompact_band k).isClosed hcl (fun z hz => ?_)
      (by rw [hdj.inter_eq, inter_empty])).resolve_right
        fun hc => disjoint_left.1 hdj hk (hc hy)) hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 (h.ge (Or.inr hz))
    by_cases hlk : l = k
    · exact Or.inl (hlk ▸ hl)
    · exact Or.inr (mem_biUnion hlk hl)

end QuantumRep
