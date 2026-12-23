/-
Intersection numbers over a part of the pairs of points.
-/
import Canon.Lemmas.EmbeddedContact.Index.Homotopy

/-!
# Intersection numbers over parts

The intersection number of two surfaces over a set of pairs of points is the sum of the numbers over
disjoint open parts that contain the common points.

## Main results

* `EmbeddedContact.HasIntersectionNumber.restrict`: only a neighbourhood of the common points
  matters.
* `EmbeddedContact.HasIntersectionNumber.biUnion`: numbers add over disjoint sets.
* `EmbeddedContact.HasIntersectionNumber.add_sum`: the number after a change near the punctures.
-/

open Filter Manifold3 Set SignedZeros Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']
  {Ω Ω' : Set (D × D')} {g : D → ℝ × M} {g' : D' → ℝ × M} {n : ℤ}

/-- Over a set without common points the intersection number is zero. -/
theorem hasIntersectionNumber_zero (h : ∀ r ∈ Ω, g r.1 ≠ g' r.2) :
    HasIntersectionNumber α Ω g g' 0 := fun Δ hΔ =>
  ⟨∅, 1, isCompact_empty, empty_subset _, fun r hr h0 =>
    absurd (hΔ.mem_detected_and_eq_zero_iff.1 ⟨hr.2, h0⟩) (h r hr.1), one_pos,
    fun G _ _ _ => by simp [count]⟩

variable [T2Space D] [T2Space D'] [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D']

/-- Only a neighbourhood of the common points matters. -/
theorem HasIntersectionNumber.restrict (h : HasIntersectionNumber α Ω' g g' n) (hΩ : IsOpen Ω)
    (hΩ' : IsOpen Ω') (hΩΩ' : Ω ⊆ Ω')
    (hg : ContinuousOn (fun r : D × D' => (g r.1, g' r.2)) Ω')
    (hc : IsCompact {r ∈ Ω' | g r.1 = g' r.2}) (hr : ∀ r ∈ Ω', g r.1 = g' r.2 → r ∈ Ω) :
    HasIntersectionNumber α Ω g g' n := by
  intro Δ hΔ
  let V : Set (D × D') := {r ∈ Ω | (g r.1, g' r.2) ∈ detected Δ}
  have hV : IsOpen V := isOpen_detected hΩ (hg.mono hΩΩ')
  have hf : ContinuousOn (fun r : D × D' => Δ (g r.1) (g' r.2)) Ω' := hΔ.continuousOn hg
  have hz : {q ∈ (univ : Set ℝ) ×ˢ V | q.1 ∈ Icc (0 : ℝ) 1 ∧ Δ (g q.2.1) (g' q.2.2) = 0} =
      Icc 0 1 ×ˢ {r ∈ Ω' | g r.1 = g' r.2} := by
    ext q
    exact ⟨fun hq => ⟨hq.2.1, hΩΩ' hq.1.2.1, hΔ.mem_detected_and_eq_zero_iff.1 ⟨hq.1.2.2, hq.2.2⟩⟩,
      fun hq => ⟨⟨mem_univ _, hr _ hq.2.1 hq.2.2, (hΔ.mem_detected_and_eq_zero_iff.2 hq.2.2).1⟩,
        hq.1, (hΔ.mem_detected_and_eq_zero_iff.2 hq.2.2).2⟩⟩
  obtain ⟨n', hn'⟩ := isOrientedAtlas_pairChart.exists_eventually_hasZeroNumber
    (Ω := (univ : Set ℝ) ×ˢ V) (F := fun _ r => Δ (g r.1) (g' r.2)) (isOpen_univ.prod hV)
    ((hf.mono fun r hr => hΩΩ' hr.1).comp continuousOn_snd fun q hq => hq.2)
    (hz ▸ isCompact_Icc.prod hc) (left_mem_Icc.2 zero_le_one)
  have hn : HasZeroNumber pairChart V (fun r => Δ (g r.1) (g' r.2)) n' := by
    simpa using hn'.self_of_nhdsWithin (left_mem_Icc.2 zero_le_one)
  obtain ⟨K, ε, hK, hKV, hKz, hε, hn1⟩ := hn
  have h1 : HasZeroNumber pairChart {r ∈ Ω' | (g r.1, g' r.2) ∈ detected Δ}
      (fun r => Δ (g r.1) (g' r.2)) n' :=
    ⟨K, ε, hK, fun r hr => ⟨hΩΩ' (hKV hr).1, (hKV hr).2⟩, fun r hr' h0 => hKz r
      ⟨hr r hr'.1 (hΔ.mem_detected_and_eq_zero_iff.1 ⟨hr'.2, h0⟩), hr'.2⟩ h0, hε, hn1⟩
  rw [isOrientedAtlas_pairChart.hasZeroNumber_unique (isOpen_detected hΩ' hg)
    (hf.mono fun r hr => hr.1) (h Δ hΔ) h1]
  exact ⟨K, ε, hK, hKV, hKz, hε, hn1⟩

/-- **Intersection numbers add** over disjoint sets. -/
theorem HasIntersectionNumber.biUnion {ι : Type*} {s : Finset ι} {Ω : ι → Set (D × D')}
    (hd : (s : Set ι).PairwiseDisjoint Ω) {n : ι → ℤ}
    (h : ∀ i ∈ s, HasIntersectionNumber α (Ω i) g g' (n i)) :
    HasIntersectionNumber α (⋃ i ∈ s, Ω i) g g' (∑ i ∈ s, n i) := by
  intro Δ hΔ
  have h1 := fun i hi => h i hi Δ hΔ
  choose! K ε hK hKV hKz hε hn using h1
  obtain ⟨ε₀, hε₀, hε₀i⟩ := (((Finset.eventually_all s).2 fun i hi =>
    Ioc_mem_nhdsGT (hε i hi)).and self_mem_nhdsWithin).exists
  have hKs {i : ι} (hi : i ∈ s) : K i ⊆ ⋃ i ∈ s, K i := subset_biUnion_of_mem (u := K) hi
  refine ⟨⋃ i ∈ s, K i, ε₀, s.isCompact_biUnion hK, iUnion₂_subset fun i hi r hr =>
    ⟨mem_biUnion hi (hKV i hi hr).1, (hKV i hi hr).2⟩, fun r hr h0 => ?_, hε₀i,
    fun G hG hGr hGf => ?_⟩
  · obtain ⟨i, hi, hr'⟩ := mem_iUnion₂.1 hr.1
    exact interior_mono (hKs hi) (hKz i hi r ⟨hr', hr.2⟩ h0)
  · rw [count, iUnion₂_inter, ← Finset.sum_congr rfl fun i hi => hn i hi G
      (fun r hr => hG r (hKs hi hr)) (fun r hr => hGr r (hKs hi hr))
      fun r hr => (hGf r (hKs hi hr)).trans_le (hε₀ i hi).2]
    refine (finsum_mem_biUnion (hd.mono_on fun i hi r hr => (hKV i hi hr.1).1) s.finite_toSet
      fun i hi => isOrientedAtlas_pairChart.finite_zeros (hK i hi) (fun r hr => hG r (hKs hi hr))
        fun r hr => hGr r (hKs hi hr)).trans (finsum_mem_coe_finset _ _)

/-- **Changes near the punctures**: if a surface is changed over a closed set `F` where before it
did not meet the other one, then the intersections over `F` are added. -/
theorem HasIntersectionNumber.add_sum {S : Set D} {S' F : Set D'} (hS : IsOpen S) (hS' : IsOpen S')
    (hF : IsClosed F) {f' : D' → ℝ × M} (h : HasIntersectionNumber α (S ×ˢ S') g g' n)
    (hg : ContinuousOn (fun r : D × D' => (g r.1, g' r.2)) (S ×ˢ S'))
    (hc : IsCompact {r ∈ S ×ˢ S' | g r.1 = g' r.2}) (hf : ∀ w ∈ S' \ F, f' w = g' w)
    {A : Finset D} {A' : Finset D'} {U : D → Set D} {U' : D' → Set D'}
    (hU : (A : Set D).PairwiseDisjoint U) (hU' : (A' : Set D').PairwiseDisjoint U')
    (hUS : ∀ p ∈ A, U p ⊆ S) (hUS' : ∀ p' ∈ A', U' p' ⊆ S' ∩ F) {c : D → D' → ℤ}
    (hUc : ∀ p ∈ A, ∀ p' ∈ A', HasIntersectionNumber α (U p ×ˢ U' p') g f' (c p p'))
    (h0 : ∀ r ∈ S ×ˢ S', g r.1 = g' r.2 → r.2 ∉ F)
    (h1 : ∀ r ∈ S ×ˢ S', g r.1 = f' r.2 → r.2 ∈ F → ∃ p ∈ A, ∃ p' ∈ A', r ∈ U p ×ˢ U' p') :
    HasIntersectionNumber α (S ×ˢ S') g f' (n + ∑ p ∈ A, ∑ p' ∈ A', c p p') := by
  let Ω (i : Option (D × D')) : Set (D × D') := i.elim (S ×ˢ (S' \ F)) fun r => U r.1 ×ˢ U' r.2
  have h2 : HasIntersectionNumber α (S ×ˢ (S' \ F)) g f' n :=
    (h.restrict (hS.prod (hS'.sdiff hF)) (hS.prod hS') (prod_mono_right sdiff_subset) hg hc
      fun r hr he => ⟨hr.1, hr.2, h0 r hr he⟩).congr (fun _ _ => rfl) fun r hr => (hf _ hr.2).symm
  have h3 := HasIntersectionNumber.biUnion (α := α) (g := g) (g' := f')
    (s := Finset.insertNone (A ×ˢ A')) (Ω := Ω)
    (n := fun i => i.elim n fun r => c r.1 r.2) ?_ ?_
  · rw [Finset.sum_insertNone, Finset.sum_product] at h3
    refine h3.mono (iUnion₂_subset fun i hi => ?_) fun r hr he => ?_
    · rcases i with _ | ⟨p, p'⟩
      · exact prod_mono_right sdiff_subset
      · obtain ⟨hp, hp'⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hi)
        exact prod_mono (hUS p hp) fun w hw => (hUS' p' hp' hw).1
    · by_cases hF : r.2 ∈ F
      · obtain ⟨p, hp, p', hp', hr'⟩ := h1 r hr he hF
        exact mem_biUnion (x := some (p, p')) (Finset.some_mem_insertNone.2
          (Finset.mem_product.2 ⟨hp, hp'⟩)) hr'
      · exact mem_biUnion (x := none) (Finset.none_mem_insertNone) ⟨hr.1, hr.2, hF⟩
  · have h4 {p : D} {p' : D'} (hp : some (p, p') ∈ Finset.insertNone (A ×ˢ A')) :
        Disjoint (Ω none) (Ω (some (p, p'))) := disjoint_left.2 fun r hr hr' =>
      hr.2.2 (hUS' p' (Finset.mem_product.1 (Finset.some_mem_insertNone.1 hp)).2 hr'.2).2
    rintro (_ | ⟨p, p'⟩) hi (_ | ⟨q, q'⟩) hj hij
    · exact absurd rfl hij
    · exact h4 hj
    · exact (h4 hi).symm
    · obtain ⟨hp, hp'⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hi)
      obtain ⟨hq, hq'⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hj)
      by_cases h5 : p = q
      · exact (hU' hp' hq' fun h6 => hij (congrArg some (Prod.ext h5 h6))).set_prod_right _ _
      · exact (hU hp hq h5).set_prod_left _ _
  · rintro (_ | ⟨p, p'⟩) hi
    · exact h2
    · obtain ⟨hp, hp'⟩ := Finset.mem_product.1 (Finset.some_mem_insertNone.1 hi)
      exact hUc p hp p' hp'

end EmbeddedContact
