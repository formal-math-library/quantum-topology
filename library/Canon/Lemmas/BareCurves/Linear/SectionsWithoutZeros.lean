/-
Sections without zeros that solve the equation of a bundle along a curve off an open set.
-/
import Canon.Lemmas.BareCurves.Linear.FlatStokes
import Canon.Lemmas.BareCurves.Linear.PointRange

/-!
# Sections without zeros

The sections of a bundle along a curve that solve the equation off a given open set have all values
at an interior point.  If the rank of the bundle is greater than two, then some of them have no
zeros on a given compact set.

## Main results

* `BareCurves.exists_section_apply_eq`: sections with given values.
* `BareCurves.exists_section_ne_zero`: sections without zeros.
-/

open Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {O : Set S}

/-- At an interior point a section that solves the equation off an open set has a given value. -/
theorem exists_section_apply_eq (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {p : S} (hp : p ∈ (𝓡∂ 2).interior S) {e : E}
    (he : π p e = e) :
    ∃ w : sectionSpace hu π, (∀ q ∉ O, (operatorMap hu hπ hA w).1 q = 0) ∧ w.1 p = e := by
  obtain ⟨w₀, hw₀, hwp, hb⟩ := exists_field_eq hu (p₀ := p) (e := e) fun h =>
    absurd hp ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_right h)
  let w₁ : sectionSpace hu π := ⟨fun q => π q (w₀ q), hπ.isSmoothAlong w₀ hw₀,
    fun q => hπ.apply_apply q _, fun q hq =>
      let ⟨m, hm, v, hv⟩ := hb q hq
      ⟨m, hm, v, congrArg (π q) hv⟩⟩
  obtain ⟨w, hw, hwp', h, -, hhO, hwh⟩ := exists_bundleOperator_add_eq_of_finite hu hπ hA hO hne
    (finite_singleton p) (operatorMap hu hπ hA w₁).2
  refine ⟨w₁ - ⟨w, hw⟩, fun q hq => ?_, ?_⟩
  · rw [map_sub]
    refine (sub_eq_of_eq_add' (hwh q).symm).trans (image_eq_zero_of_notMem_tsupport fun h => hq ?_)
    exact hhO h
  · change π p (w₀ p) - w p = e
    rw [hwp, hwp' p rfl, he, sub_zero]

/-- **Sections without zeros** on a compact set that solve the equation off an open set. -/
theorem exists_section_ne_zero (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hd : ∀ p, 2 < finrank ℝ (π p).range) (hA : A ∈ bundlePotentials J u π) (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {K : Set S} (hK : IsCompact K)
    (hKi : K ⊆ (𝓡∂ 2).interior S) :
    ∃ w : sectionSpace hu π, (∀ q ∉ O, (operatorMap hu hπ hA w).1 q = 0) ∧ ∀ p ∈ K, w.1 p ≠ 0 := by
  classical
  obtain ⟨n, a, b, ha, -, hab, -, -⟩ := exists_isSummand hu hπ
  have h1 (p : K) : ∃ s : Fin 3 → sectionSpace hu π,
      (∀ j, ∀ q ∉ O, (operatorMap hu hπ hA (s j)).1 q = 0) ∧
        LinearIndependent ℝ fun j => a p ((s j).1 p) := by
    obtain ⟨e, he⟩ := exists_linearIndependent_of_le_finrank (hd p)
    have he' (j) : π p (e j) = e j := by
      obtain ⟨x, hx⟩ := (e j).2
      rw [← hx]
      exact hπ.apply_apply p x
    choose s hs hse using fun j => exists_section_apply_eq hu hπ hA hO hne (hKi p.2) (he' j)
    refine ⟨s, hs, .of_comp (b p).toLinearMap ?_⟩
    convert! he.map' (π p).range.subtype (π p).range.ker_subtype using 1
    exact funext fun j => (hab p _).1.trans ((congrArg (π p) (hse j)).trans (he' j))
  choose s hs hsi using h1
  have hU (p : K) : IsOpen {q | LinearIndependent ℝ fun j => a q ((s p j).1 q)} :=
    isOpen_setOfPred_linearIndependent.preimage
      (continuous_pi fun j => (ha _ (s p j).2.1).continuous)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' _ fun p hp => (hU ⟨p, hp⟩).mem_nhds (hsi ⟨p, hp⟩)
  let σ (c : t × Fin 3 → ℝ) : sectionSpace hu π := ∑ k, c k • s k.1 k.2
  have hσ (c q) : (σ c).1 q = ∑ k, c k • (s k.1 k.2).1 q := by simp [σ]
  let L (q : S) : (t × Fin 3 → ℝ) →L[ℝ] (Fin n → ℂ) :=
    ∑ k, (ContinuousLinearMap.proj k).smulRight (a q ((s k.1 k.2).1 q))
  have hL (q c) : L q c = a q ((σ c).1 q) := by simp [L, hσ]
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have hdense := dense_setOf_forall_ne (I := 𝓡∂ 2) (ι := Unit) (L := fun _ => L)
    (z := fun _ _ => 0) (((isOpen_biUnion fun p (_ : p ∈ t) => hU p)).inter
      ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))) inter_subset_right (fun _ c => by
        simp only [hL]
        exact ((ha _ (σ c).2.1).of_le (by simp)).contMDiffOn)
    (fun _ => contMDiffOn_const) fun _ q hq => by
      obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 hq.1
      have h1 := finrank_span_eq_card hq
      rw [finrank_euclideanSpace, Fintype.card_fin]
      refine (Nat.lt_of_lt_of_eq (by simp) h1.symm).trans_le (Submodule.finrank_mono
        (Submodule.span_le.2 ?_))
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single (⟨p, hp⟩, j) 1, by simp [hL, hσ, Pi.single_apply]⟩
  obtain ⟨c, hc⟩ := hdense.nonempty
  refine ⟨σ c, fun q hq => ?_, fun p hp h => hc () p ⟨ht hp, hKi hp⟩ ?_⟩
  · simp only [σ, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, hs _ _ q hq, smul_zero, Finset.sum_const_zero]
  · rw [hL, h, map_zero]

end BareCurves
