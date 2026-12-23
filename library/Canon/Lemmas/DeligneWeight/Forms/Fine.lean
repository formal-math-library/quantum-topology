/-
The forms on an open part of a manifold are fine along its inclusion.
-/
import Canon.Lemmas.DeligneWeight.Comparison.DirectImage
import Canon.Lemmas.DeligneWeight.Forms.Complex
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Forms can be glued

The complex valued forms on an open part `U` of a manifold `M` can be glued with smooth partitions
of unity on `U`.  So their complex is fine over the traces on `U` of the closed subsets of `M`.

## Main results

* `FurtherNotions.DeligneWeight.exists_partition`: partitions of unity on an open part of a manifold.
* `FurtherNotions.DeligneWeight.openForms.isFineAlong_restrict`: the forms on `U` are fine along the
  inclusion in `M`.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {U : Opens M}

/-- Finite sums of smooth forms are smooth. -/
theorem IsSmoothFormAt.sum {ι : Type*} (s : Finset ι) {k : ℕ}
    {η : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ} {x : M}
    (h : ∀ i ∈ s, IsSmoothFormAt I (η i) x) : IsSmoothFormAt I (∑ i ∈ s, η i) x :=
  Finset.sum_induction η (IsSmoothFormAt I · x) (fun _ _ => .add) .zero h

/-- The steps of the complex of forms. -/
theorem openForms.mem_localComplex {V : Set M} {n m : ℤ} {α : openForms I U} :
    α ∈ (localComplex I U).P V n m ↔ α ∈ ofDegree I U n ∧ (m < 0 → α ∈ vanishing I U V) :=
  LocalComplex.mem_ofVanishing (d_vanish := deriv_mem_vanishing)

variable [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]

variable (I) in
/-- **Partitions of unity on an open part** `U` of a manifold, for open subsets of the manifold that
cover `U`, as functions on the manifold that are zero off `U`.  Near the point `x` of `U` only the
functions with index in the finite set `T x` are not zero. -/
theorem exists_partition {ι : Type*} {W : ι → Set M} (hW : ∀ i, IsOpen (W i))
    (hU : (U : Set M) ⊆ ⋃ i, W i) : ∃ (g : ι → M → ℝ) (T : M → Finset ι),
      (∀ i, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (g i) x) ∧ (∀ i, ∀ x ∉ U, g i x = 0) ∧
      (∀ x ∈ U, ∀ᶠ y in 𝓝 x, ∀ i ∉ T x, g i y = 0) ∧ (∀ x ∈ U, ∑ i ∈ T x, g i x = 1) ∧
      ∀ x ∈ U, ∀ i ∈ T x, x ∈ W i := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace U := U.2.locallyCompactSpace
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (M := U) I isClosed_univ
    (fun i => Subtype.val ⁻¹' W i) (fun i => (hW i).preimage continuous_subtype_val)
    fun x _ => by simpa using hU x.2
  let g (i : ι) (x : M) : ℝ := if h : x ∈ U then ρ i ⟨x, h⟩ else 0
  have hg (i : ι) (x : U) : g i x = ρ i x := dif_pos x.2
  let T (x : M) : Finset ι := if h : x ∈ U then ρ.fintsupport ⟨x, h⟩ else ∅
  have hT (x : U) : T x = ρ.fintsupport x := dif_pos x.2
  refine ⟨g, T, fun i x hx => ?_, fun i x hx => dif_neg hx, fun x hx => ?_, fun x hx => ?_,
    fun x hx i hi => ?_⟩ <;> lift x to U using hx
  · refine contMDiffAt_subtype_iff.1 ?_
    simp only [hg]
    exact (ρ i).contMDiff.contMDiffAt
  · rw [← U.2.isOpenEmbedding_subtypeVal.map_nhds_eq x, eventually_map, hT]
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy i hi
    rw [hg]
    by_contra h
    exact hi (hy ((ρ.mem_finsupport y).2 h))
  · simp only [hT, hg]
    exact ρ.sum_finsupport' x (mem_univ x) (ρ.finsupport_subset_fintsupport x)
  · rw [hT] at hi
    exact hρ i ((ρ.mem_fintsupport_iff x i).1 hi)

namespace openForms

/-- **The forms on `U` are fine** over the trace on `U` of a closed subset. -/
theorem isFine_restrict {K : Set M} (hK : IsClosed K)
    (hne : (Subtype.val ⁻¹' K : Set (U : Set M)).Nonempty) :
    (((localComplex I U).restrict U).restrict (Subtype.val ⁻¹' K)).IsFine := by
  intro N hN
  let C : Set (U : Set M) := Subtype.val ⁻¹' K
  have hO (y : C) : ∃ O : Set M, IsOpen O ∧ (y : M) ∈ O ∧ ∀ z : C, (z : M) ∈ O → z ∈ N y := by
    have h := hN y
    rw [(Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal).nhds_eq_comap] at h
    obtain ⟨t, ht, htN⟩ := h
    exact ⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.2 ht, fun z hz =>
      htN (interior_subset (s := t) hz)⟩
  choose O hO hyO hON using hO
  obtain ⟨g, T, hg, hg0, hT, hsum, hW⟩ := exists_partition I (U := U)
    (W := fun y : C => O y ∪ Kᶜ) (fun y => (hO y).union hK.isOpen_compl) fun x hx => by
      by_cases hxK : x ∈ K
      · exact mem_iUnion.2 ⟨⟨⟨x, hx⟩, hxK⟩, Or.inl (hyO _)⟩
      · exact mem_iUnion.2 ⟨⟨_, hne.some_mem⟩, Or.inr hxK⟩
  have hnear (a : C → openForms I U) (k : ℕ) {x : M} (hx : x ∈ U) : ∀ᶠ x' in 𝓝 x,
      ∑ y ∈ T x', g y x' • (a y).1 k x' = ∑ y ∈ T x, g y x' • (a y).1 k x' := by
    filter_upwards [hT x hx, U.2.mem_nhds hx] with x' hx' hx'U
    refine Finset.sum_congr_of_eq_on_inter (fun y _ hy => ?_) (fun y _ hy => ?_) fun _ _ _ => rfl
    · rw [hx' y hy, zero_smul]
    · rw [(hT x' hx'U).self_of_nhds y hy, zero_smul]
  let s (a : C → openForms I U) : openForms I U :=
    ⟨fun k x => ∑ y ∈ T x, g y x • (a y).1 k x, fun k x => ⟨fun hx => by
      have h : IsSmoothFormAt I (∑ y ∈ T x, fun x' => g y x' • (a y).1 k x') x :=
        .sum _ fun y _ => (((a y).2 k x).1 hx).fun_smul (hg y x hx)
      exact h.congr ((hnear a k hx).mono fun x' hx' => (Finset.sum_apply ..).trans hx'.symm),
      fun hx => Finset.sum_eq_zero fun y _ => by rw [hg0 y x hx, zero_smul]⟩⟩
  refine ⟨AddMonoidHom.mk' s fun a b => Subtype.ext <| funext fun k => funext fun x =>
    (Finset.sum_congr rfl fun y _ => smul_add ..).trans Finset.sum_add_distrib,
    fun a => Subtype.ext <| funext fun k => funext fun x => ?_, fun V _ n m a ha =>
    mem_localComplex.2 ⟨fun k hk => funext fun x => Finset.sum_eq_zero fun y _ => ?_,
      fun hm k => ?_⟩⟩
  · change ∑ y ∈ T x, g y x • a.1 k x = a.1 k x
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ U
    · rw [hsum x hx, one_smul]
    · rw [(a.2 k x).2 hx, smul_zero]
  · rw [(mem_localComplex.1 (ha y)).1 k hk]
    exact smul_zero _
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h (y) (hy : y ∈ T v) : ∀ᶠ x in 𝓝 (v : M), (a y).1 k x = 0 := by
      refine (mem_localComplex.1 (ha y)).2 hm k v ⟨_, ⟨v, ⟨hv, hON y v ?_⟩, rfl⟩, rfl⟩
      exact (hW v v.1.2 y hy).resolve_right fun h => h v.2
    filter_upwards [hnear a k v.1.2, (Finset.eventually_all (T v)).2 h] with x hx h
    exact hx.trans (Finset.sum_eq_zero fun y hy => by rw [h y hy, smul_zero])

/-- **The forms on `U` are fine along the inclusion** of `U` in the manifold. -/
theorem isFineAlong_restrict :
    ((localComplex I U).restrict U).IsFineAlong (Subtype.val : ↥(U : Set M) → M) := by
  intro x N hN
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, ⟨hK, hK'⟩, hKN⟩ := (closed_nhds_basis x).mem_iff.1 hN
  exact ⟨K, hK, hKN, isFine_restrict hK'⟩

end openForms

end FurtherNotions.DeligneWeight

end
