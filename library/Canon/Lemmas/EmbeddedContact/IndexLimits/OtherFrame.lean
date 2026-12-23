/-
The index of a family of surfaces in a symplectisation does not depend on the frame.
-/
import Canon.Lemmas.EmbeddedContact.Index.IntersectionFrame
import Canon.Lemmas.EmbeddedContact.Index.Turns
import Canon.Lemmas.EmbeddedContact.IndexLimits.FamilyIndex

/-!
# The index of a family in another frame

The index of a family of surfaces is computed with a section `ψ` of `ker α` without zeros on the
orbits at their ends.  Another section turns `t C` times along the orbit `C` in the frame of the
first one; then the three parts of the index change by multiples of the numbers `t C`, and these
changes cancel.

## Main results

* `EmbeddedContact.indexValue_eq_of_turns`: the changes of the three parts cancel.
* `EmbeddedContact.HasFamilyIndex.unique`: a family has at most one index, whatever the frames.
* `EmbeddedContact.HasFamilyIndex.of_isFrameOn`: the index in another frame.
-/

open Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section Arithmetic

variable {ι β : Type*} {n n' : β → ℕ → ℤ} {p m : β →₀ ℕ} {t : β → ℤ}

/-- The sum over the covers when the index of the `k`-fold cover of `C` changes by `-2 k t C`. -/
theorem coverSum_eq_sub
    (h : ∀ C ∈ p.support, ∀ k ∈ Finset.Icc 1 (p C), n' C k = n C k - 2 * k * t C) :
    coverSum n' p = coverSum n p - ∑ C ∈ p.support, (p C : ℤ) * (p C + 1) * t C := by
  have hk (a : ℕ) : ∑ k ∈ Finset.Icc 1 a, 2 * (k : ℤ) = a * (a + 1) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 a), ih]
      push_cast
      ring
  unfold coverSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.sum_congr rfl (h C hC), Finset.sum_sub_distrib, ← Finset.sum_mul, hk]

/-- **The changes of the three parts of the index cancel**, when a frame is replaced by one that
turns `t C` times along the orbit `C`. -/
theorem indexValue_eq_of_turns [Fintype ι] {d : ι → ℕ} {c c' : ι → ℤ} {q q' : ι → ι → ℤ}
    {P N : ι → β →₀ ℕ} (hp : p = ∑ i, d i • P i) (hm : m = ∑ i, d i • N i) {S : Finset β}
    (hpS : p.support ⊆ S) (hmS : m.support ⊆ S)
    (hc : ∀ i, c' i = c i + ∑ C ∈ S, ((P i C : ℤ) - N i C) * t C)
    (hq : ∀ i j, q' i j = q i j + ∑ C ∈ S, ((P i C * P j C : ℕ) - (N i C * N j C : ℕ) : ℤ) * t C)
    (hn : ∀ C ∈ S, ∀ k ∈ Finset.Icc 1 (max (p C) (m C)), n' C k = n C k - 2 * k * t C) :
    indexValue d c' q' n' p m = indexValue d c q n p m := by
  have hd (Q : ι → β →₀ ℕ) (C : β) :
      (((∑ i, d i • Q i : β →₀ ℕ) C : ℕ) : ℤ) = ∑ i, (d i : ℤ) * Q i C := by
    simp [Finsupp.finsetSum_apply]
  have h₁ : ∑ i, (d i : ℤ) * c' i = ∑ i, (d i : ℤ) * c i + ∑ C ∈ S, ((p C : ℤ) - m C) * t C := by
    simp only [hc, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun C _ => ?_)
    rw [hp, hm, hd, hd, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₂ : ∑ i, ∑ j, (d i : ℤ) * d j * q' i j = ∑ i, ∑ j, (d i : ℤ) * d j * q i j +
      ∑ C ∈ S, ((p C : ℤ) * p C - m C * m C) * t C := by
    simp only [hq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hp, hm, hd, hd, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have h₃ {r : β →₀ ℕ} (hr : r.support ⊆ S) (hr' : ∀ C, r C ≤ max (p C) (m C)) :
      coverSum n' r = coverSum n r - ∑ C ∈ S, (r C : ℤ) * (r C + 1) * t C := by
    rw [coverSum_eq_sub fun C hC k hk => hn C (hr hC) k
      (Finset.Icc_subset_Icc_right (hr' C) hk)]
    refine congrArg _ (Finset.sum_subset hr fun C _ hC => ?_)
    simp [Finsupp.notMem_support_iff.1 hC]
  have h₄ : ∑ C ∈ S, ((p C : ℤ) - m C) * t C + ∑ C ∈ S, ((p C : ℤ) * p C - m C * m C) * t C -
      ∑ C ∈ S, (p C : ℤ) * (p C + 1) * t C + ∑ C ∈ S, (m C : ℤ) * (m C + 1) * t C = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun C _ => by ring
  unfold indexValue
  rw [h₁, h₂, h₃ hpS fun C => le_max_left _ _, h₃ hmS fun C => le_max_right _ _]
  linear_combination h₄

end Arithmetic

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ}

omit [CompactSpace M] in
/-- Over the orbits that its ends count a framed surface has a continuous frame. -/
theorem IsFramedSurface.isFrameOn {u : Parametrisation M} (hu : IsFramedSurface α ψ u)
    {P N : Set M →₀ ℕ} (h : u.HasEnds α P N) {C : Set M} (hC : C ∈ P.support ∪ N.support) :
    C ∈ reebOrbits α ∧ IsFrameOn α ψ C ∧
      ContinuousOn (fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) M)) C := by
  classical
  obtain ⟨σ, B, k, h, rfl, rfl⟩ := h
  have hs {s : Finset u.Domain} (hs : s ⊆ u.punctures)
      (hC : C ∈ (∑ z ∈ s, Finsupp.single (B z) (k z)).support) : ∃ z ∈ u.punctures, B z = C := by
    obtain ⟨z, hz, hC⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hC)
    exact ⟨z, hs hz, (Finset.mem_singleton.1 (Finsupp.support_single_subset hC)).symm⟩
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ u.punctures, B z = C := by
    obtain hC | hC := Finset.mem_union.1 hC <;> exact hs (Finset.filter_subset _ _) hC
  obtain ⟨σ', C', k', h₁, h₂, h₃⟩ := hu.2.2.2.2 z hz
  obtain ⟨-, h₄, -⟩ := (h z hz).unique h₁
  rw [h₄]
  exact ⟨h₁.mem_reebOrbits, h₂, fun y hy => (h₃ y hy).continuousWithinAt⟩

variable {κ : Type*} [Fintype κ] {w : κ → Parametrisation M} {d : κ → ℕ}

/-- **A family of surfaces has at most one index**, whatever the frames. -/
theorem HasFamilyIndex.unique (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hr : HasFamilyEnds α w d p m) {I I' : ℤ} (h : HasFamilyIndex α J ψ w d p m I)
    (h' : HasFamilyIndex α J ψ' w d p m I') : I' = I := by
  classical
  obtain ⟨P, N, hPN, hp, hm⟩ := hr
  obtain ⟨c, q, n, hc, hq, hn, rfl⟩ := h
  obtain ⟨c', q', n', hc', hq', hn', rfl⟩ := h'
  set S : Finset (Set M) := Finset.univ.biUnion fun i => (P i).support ∪ (N i).support
  have hs (i) : (P i).support ∪ (N i).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun i => (P i).support ∪ (N i).support) (Finset.mem_univ i)
  have hsum {r : Set M →₀ ℕ} {Q : κ → Set M →₀ ℕ} (hr : r = ∑ i, d i • Q i)
      (hQ : ∀ i, (Q i).support ⊆ (P i).support ∪ (N i).support) : r.support ⊆ S := fun C hC => by
    obtain ⟨i, -, hC⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum (hr ▸ hC))
    exact hs i (hQ i (Finsupp.support_smul hC))
  have ht (C : Set M) : ∃ t, C ∈ S → HasTurns α J ψ ψ' C t := by
    by_cases hC : C ∈ S
    · obtain ⟨i, -, hC⟩ := Finset.mem_biUnion.1 hC
      obtain ⟨h₁, h₂, h₃⟩ := (hc i).1.isFrameOn (hPN i) hC
      obtain ⟨-, h₄, h₅⟩ := (hc' i).1.isFrameOn (hPN i) hC
      obtain ⟨t, ht⟩ := exists_hasTurns hα hJ h₁ h₂ h₄ h₃ h₅
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose t ht using ht
  refine indexValue_eq_of_turns (t := t) hp hm (hsum hp fun i => Finset.subset_union_left)
    (hsum hm fun i => Finset.subset_union_right) (fun i => ?_) (fun i j => ?_) fun C hC k hk => ?_
  · rw [(hc i).eq_add hα hJ (hc' i) (hPN i) fun C hC => ht C (hs i hC)]
    refine congrArg _ (Finset.sum_subset (hs i) fun C _ hC => ?_)
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hC
    simp [hC]
  · rw [(hq i j).eq_add hα hJ he (hq' i j) (hPN i) (hPN j)
      fun C hC => ht C (hs i (Finset.mem_of_mem_inter_left hC))]
    refine congrArg _ (Finset.sum_subset (Finset.inter_subset_left.trans (hs i)) fun C _ hC => ?_)
    simp only [Finset.mem_inter, Finset.mem_union, Finsupp.mem_support_iff, not_and_or, not_or,
      not_not] at hC
    obtain hC | hC := hC <;> simp [hC]
  · have hC' : C ∈ p.support ∪ m.support := by
      have := Finset.mem_Icc.1 hk
      rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      omega
    exact (hn C hC' k hk).eq_sub hα hJ (hn' C hC' k hk) (ht C hC)

/-- **The index of a family** does not depend on the frame. -/
theorem HasFamilyIndex.of_isFrameOn (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M))
    (hψα' : ∀ x, α x (fun _ => ψ' x) = 0) (hψ0 : ∀ C ∈ reebOrbits α, IsFrameOn α ψ' C)
    (hr : HasFamilyEnds α w d p m) {I : ℤ} (h : HasFamilyIndex α J ψ w d p m I) :
    HasFamilyIndex α J ψ' w d p m I := by
  obtain ⟨_, -, -, hc, -⟩ := id h
  obtain ⟨I', h'⟩ := exists_hasFamilyIndex_of_isFramedSurface hα hn hJ he hψ' hψα' hψ0
    (fun k => (hc k).1.of_isFrameOn hψ' hψ0) d hr.isOrbitSet.1 hr.isOrbitSet.2
  rwa [← h.unique hα hJ he hr h']

end EmbeddedContact
