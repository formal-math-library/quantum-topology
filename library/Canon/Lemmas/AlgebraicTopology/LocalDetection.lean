/-
Detection of relative homology classes at the points of a closed set: the Mayer–Vietoris step.
-/
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique

/-!
# Homology relative to the complement of a set, detected at its points

For a manifold `M` of dimension `n` and a compact subset `A`, the homology of `M` relative to
the complement of `A` vanishes above the degree `n`, and a class of degree `n` vanishes when its
images in the local homology groups at the points of `A` vanish (Hatcher, Lemma 3.27: part (b),
and the uniqueness in part (a)).  This file states the property on singular chains and proves
its Mayer–Vietoris step.

## Main definitions

* `AlgebraicTopology.IsLocallyDetected n A`: the property above, for a subset `A` of a space.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- Chains which are homologous relative to a subset are homologous relative to every larger
subset. -/
theorem HomologousRel.mono {S T : Set X} (h : S ⊆ T) {i : ℕ} {c c' : singularChain X i}
    (hc : HomologousRel S c c') : HomologousRel T c c' := by
  obtain ⟨w, u, hu, hw⟩ := hc
  exact ⟨w, u, singularChainsIn_mono h i hu, hw⟩

/-- The homology of `X` relative to the complement of `A` **is detected at the points of `A` in
degree `n`**: above the degree `n`, every chain whose boundary misses `A` is homologous to zero
relative to the complement of `A`; in degree `n`, so is every such chain which is homologous to
zero relative to the complement of each point of `A`. -/
def IsLocallyDetected (n : ℕ) (A : Set X) : Prop :=
  (∀ i, n < i → ∀ z : singularChain X i,
      singularChainBoundary X i z ∈ singularChainsIn X Aᶜ (i - 1) → HomologousRel Aᶜ z 0) ∧
    ∀ z : singularChain X n, singularChainBoundary X n z ∈ singularChainsIn X Aᶜ (n - 1) →
      (∀ x ∈ A, HomologousRel {x}ᶜ z 0) → HomologousRel Aᶜ z 0

/-- Let the homology relative to the complement of `A ∩ B` be detected in degree `n`, where `A`
and `B` are closed.  A chain of degree at least `n` which is homologous to zero relative to the
complement of `A` and relative to the complement of `B` is homologous to zero relative to the
complement of `A ∪ B`. -/
theorem IsLocallyDetected.homologousRel_compl_union {n : ℕ} {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (h₁₂ : IsLocallyDetected n (A ∩ B)) {i : ℕ} (hi : n ≤ i)
    {z : singularChain X i} (hzA : HomologousRel Aᶜ z 0) (hzB : HomologousRel Bᶜ z 0) :
    HomologousRel (A ∪ B)ᶜ z 0 := by
  -- the boundaries from the degrees `i + 1` and `i + 2`, with the degrees of their values
  obtain ⟨d₁, hd₁⟩ : ∃ d : singularChain X (i + 1) →ₗ[ℤ] singularChain X i,
      d = singularChainBoundary X (i + 1) := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d : singularChain X (i + 1 + 1) →ₗ[ℤ] singularChain X (i + 1),
      d = singularChainBoundary X (i + 1 + 1) := ⟨_, rfl⟩
  have hdd : ∀ c, d₁ (d₂ c) = 0 := fun c => by
    rw [hd₁, hd₂]
    exact singularChainBoundary_singularChainBoundary i c
  have hmem : ∀ {S : Set X} {c : singularChain X (i + 1)},
      c ∈ singularChainsIn X S (i + 1) → d₁ c ∈ singularChainsIn X S i := fun hc => by
    rw [hd₁]
    exact singularChainBoundary_mem_singularChainsIn (n := i + 1) hc
  obtain ⟨wA, uA, huA, hwA⟩ := hzA
  obtain ⟨wB, uB, huB, hwB⟩ := hzB
  rw [← hd₁] at hwA hwB
  -- the difference of the two chains that bound `z` has its boundary away from `A ∩ B`
  have he : d₁ (wB - wA) = uA - uB := by
    rw [map_sub, hwA, hwB]
    abel
  have hsub : d₁ (wB - wA) ∈ singularChainsIn X (A ∩ B)ᶜ i := by
    rw [he]
    exact Submodule.sub_mem _
      (singularChainsIn_mono (Set.compl_subset_compl.2 Set.inter_subset_left) i huA)
      (singularChainsIn_mono (Set.compl_subset_compl.2 Set.inter_subset_right) i huB)
  rw [hd₁] at hsub
  obtain ⟨f, v, hv, hf⟩ := h₁₂.1 (i + 1) (Nat.lt_succ_of_le hi) (wB - wA) hsub
  rw [← hd₂] at hf
  have hdv : d₁ v = uB - uA := by
    have h2 := hdd f
    rw [hf, map_sub, map_sub, map_zero, he, sub_eq_zero] at h2
    rw [← h2]
    abel
  -- small simplices: the remainder splits into a part away from `A` and a part away from `B`
  rw [Set.compl_inter] at hv
  have hsup : d₁ v ∈ singularChainsIn X Aᶜ i ⊔ singularChainsIn X Bᶜ i := by
    rw [hdv]
    exact Submodule.mem_sup.2 ⟨-uA, Submodule.neg_mem _ huA, uB, huB, by abel⟩
  rw [hd₁] at hsup
  obtain ⟨g, -, vA, hvA, vB, hvB, hg⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union (n := i + 1) hA.isOpen_compl
      hB.isOpen_compl hv hsup
  rw [← hd₂] at hg
  have hdv' : d₁ v = d₁ vA + d₁ vB := by
    have h2 := hdd g
    rw [hg, map_sub, map_sub] at h2
    rw [← sub_eq_zero, ← h2]
    abel
  -- the corrected remainder is away from `A` and away from `B`
  have hr : uA + d₁ vA = uB - d₁ vB := by
    have h3 := hdv.symm.trans hdv'
    rw [eq_sub_iff_add_eq, add_assoc, ← h3]
    abel
  have key : d₁ (wA - vA) = 0 - z - (uA + d₁ vA) := by
    rw [map_sub, hwA]
    abel
  rw [hd₁] at key
  refine ⟨wA - vA, _, ?_, key⟩
  rw [Set.compl_union, ← hd₁]
  refine mem_singularChainsIn_inter (Submodule.add_mem _ huA (hmem hvA)) ?_
  rw [hr]
  exact Submodule.sub_mem _ huB (hmem hvB)

/-- **The Mayer–Vietoris step.**  Detection for two closed sets and for their intersection
gives detection for their union. -/
theorem IsLocallyDetected.union {n : ℕ} {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (h₁ : IsLocallyDetected n A) (h₂ : IsLocallyDetected n B)
    (h₁₂ : IsLocallyDetected n (A ∩ B)) : IsLocallyDetected n (A ∪ B) := by
  have hAc : (A ∪ B)ᶜ ⊆ Aᶜ := Set.compl_subset_compl.2 Set.subset_union_left
  have hBc : (A ∪ B)ᶜ ⊆ Bᶜ := Set.compl_subset_compl.2 Set.subset_union_right
  refine ⟨fun i hi z hz => ?_, fun z hz hloc => ?_⟩
  · exact h₁₂.homologousRel_compl_union hA hB hi.le
      (h₁.1 i hi z (singularChainsIn_mono hAc _ hz))
      (h₂.1 i hi z (singularChainsIn_mono hBc _ hz))
  · exact h₁₂.homologousRel_compl_union hA hB le_rfl
      (h₁.2 z (singularChainsIn_mono hAc _ hz) fun x hx => hloc x (Or.inl hx))
      (h₂.2 z (singularChainsIn_mono hBc _ hz) fun x hx => hloc x (Or.inr hx))

end AlgebraicTopology
