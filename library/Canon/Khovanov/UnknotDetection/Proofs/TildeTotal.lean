/-
Total tilde homology of a knot is a power of two times total hat homology.
-/
import Canon.Khovanov.UnknotDetection.Proofs.HatRankGenus
import Canon.Lemmas.Homology.SyntheticSpectralSequence

/-!
# Tilde and hat homology in total

For a grid diagram of size `n` of a knot the total tilde homology over two elements has
`2 ^ (n - 1)` times the dimension of the total hat homology.

## Main results

* `FarTopology.KH.finite_tildeHomology_zmod_two`, `FarTopology.KH.finrank_tildeHomology`.
-/

open Finset
open scoped Manifold DirectSum

namespace FarTopology.KH

variable {n : ℕ} {G : Grid.Diagram n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The dimension of a finite-dimensional direct sum is the sum of the dimensions. -/
private theorem finrank_directSum_eq_finsum' {ι : Type} (k : Type) [Field k] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [Module.Finite k (⨁ i, M i)] :
    Module.finrank k (⨁ i, M i) = ∑ᶠ i, Module.finrank k (M i) := by
  have := SyntheticSpectralSequence.finite_summand k M
  obtain ⟨t, ht⟩ := SyntheticSpectralSequence.exists_finset_subsingleton k M
  rw [Module.finrank_directSum_of_subsingleton M t ht]
  refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
  by_contra hit
  exact hi (haveI := ht i (by simpa using hit); Module.finrank_zero_of_subsingleton)

/-- The total tilde homology over two elements is finite-dimensional. -/
theorem finite_tildeHomology_zmod_two (hG : G.Presents K) (c : Fin n) :
    Module.Finite (ZMod 2) (⨁ MA : ℤ × ℤ,
      G.gridHomology (ZMod 2) (fun _ => 1) univ MA.1 fun _ => (MA.2 : ℚ)) := by
  classical
  obtain ⟨S⟩ := Grid.nonempty_signAssignment n
  have h2 : (2 : ZMod 2) = 0 := by decide
  have : ∀ MA : ℤ × ℤ, Module.Finite (ZMod 2)
      (G.gridHomology (ZMod 2) (fun _ => 1) univ MA.1 fun _ => (MA.2 : ℚ)) :=
    fun MA => G.finite_gridHomology (ZMod 2) _ univ _ _
  refine Grid.finite_directSum_of_finite_nontrivial (R := ZMod 2) _ ?_
  refine Set.Finite.subset ((Finset.range n ×ˢ univ).image fun x : ℕ × Equiv.Perm (Fin n) =>
    ((G.maslov x.2 - x.1, ⌊G.alexander x.2 (G.comp c)⌋ - x.1) : ℤ × ℤ)).finite_toSet
    fun MA hMA => ?_
  have : Nontrivial (G.gridHomology (ZMod 2) S.sign univ MA.1 fun _ => (MA.2 : ℚ)) := by
    rw [G.gridHomology_eq_of_two_eq_zero h2 S.sign fun _ => 1]
    exact hMA
  have := G.finite_gridHomology (ZMod 2) S.sign univ MA.1 fun _ => (MA.2 : ℚ)
  have h0 : Module.finrank (ZMod 2)
      (G.gridHomology (ZMod 2) S.sign univ MA.1 fun _ => (MA.2 : ℚ)) ≠ 0 :=
    Module.finrank_pos.ne'
  rw [GridConcordance.finrank_gridHomology_univ_eq_sum_choose (ZMod 2) G hG.comp_eq
    (S.isSignFunction (ZMod 2)) c] at h0
  obtain ⟨j, hj, hj0⟩ := exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨x, hM, hA⟩ := GridConcordance.exists_maslov_eq_of_finrank_singleton_ne_zero (ZMod 2) G
    hG.comp_eq (S.isSignFunction (ZMod 2)) c _ _ (right_ne_zero_of_mul hj0)
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(j, x), mem_product.2 ⟨hj, mem_univ _⟩, ?_⟩)
  have hfl : ⌊G.alexander x (G.comp c)⌋ = MA.2 + j := by
    rw [hA, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  exact Prod.ext (by simp [hM]) (by simp [hfl])

/-- **Tilde is `2 ^ (n - 1)` times hat**, in total, for a knot. -/
theorem finrank_tildeHomology (hG : G.Presents K) (c : Fin n) :
    Module.finrank (ZMod 2) (⨁ MA : ℤ × ℤ,
        G.gridHomology (ZMod 2) (fun _ => 1) univ MA.1 fun _ => (MA.2 : ℚ)) =
      2 ^ (n - 1) * Module.finrank (ZMod 2) (⨁ MA : ℤ × ℤ,
        G.gridHomology (ZMod 2) (fun _ => 1) {c} MA.1 fun _ => (MA.2 : ℚ)) := by
  classical
  have := finite_hatHomology_zmod_two hG c
  have := finite_tildeHomology_zmod_two hG c
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨S⟩ := Grid.nonempty_signAssignment (m + 2)
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [finrank_directSum_eq_finsum', finrank_directSum_eq_finsum']
  let F : ℤ × ℤ → ℕ := fun MA =>
    Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) {c} MA.1 fun _ => (MA.2 : ℚ))
  obtain ⟨t, ht⟩ := SyntheticSpectralSequence.exists_finset_subsingleton (ZMod 2)
    (fun MA : ℤ × ℤ => G.gridHomology (ZMod 2) (fun _ => 1) {c} MA.1 fun _ => (MA.2 : ℚ))
  have hF : (Function.support F).Finite := t.finite_toSet.subset fun i hi => by
    by_contra hit
    exact hi (haveI := ht i (by simpa using hit); Module.finrank_zero_of_subsingleton)
  let τ : ℕ → ℤ × ℤ ≃ ℤ × ℤ := fun j => Equiv.addRight ((j : ℤ), (j : ℤ))
  calc ∑ᶠ MA : ℤ × ℤ, Module.finrank (ZMod 2)
        (G.gridHomology (ZMod 2) (fun _ => 1) univ MA.1 fun _ => (MA.2 : ℚ))
      = ∑ᶠ MA, ∑ j ∈ range (m + 2), (m + 1).choose j * F (τ j MA) := finsum_congr fun MA => by
        rw [← G.gridHomology_eq_of_two_eq_zero h2 S.sign,
          GridConcordance.finrank_gridHomology_univ_eq_sum_choose (ZMod 2) G hG.comp_eq
          (S.isSignFunction (ZMod 2)) c]
        refine sum_congr rfl fun j _ => congrArg _ ?_
        rw [G.gridHomology_eq_of_two_eq_zero h2 S.sign fun _ => 1]
        exact GridConcordance.finrank_gridHomology_congr _ _ _ rfl (by simp [τ])
    _ = ∑ j ∈ range (m + 2), ∑ᶠ MA, (m + 1).choose j * F (τ j MA) := by
        refine finsum_sum_comm _ _ fun j _ => ?_
        exact (hF.preimage (τ j).injective.injOn).subset fun MA h => right_ne_zero_of_mul h
    _ = ∑ j ∈ range (m + 2), (m + 1).choose j * ∑ᶠ MA, F MA := sum_congr rfl fun j _ => by
        rw [← mul_finsum, finsum_comp_equiv (τ j)]
    _ = 2 ^ (m + 2 - 1) * ∑ᶠ MA, F MA := by
        rw [← sum_mul, Nat.sum_range_choose]
        rfl

/-- A bound on the tilde homology bounds the hat homology. -/
theorem finrank_hatHomology_le_of_tilde (hG : G.Presents K) (c : Fin n) {b : ℕ}
    (h : Module.finrank (ZMod 2) (⨁ MA : ℤ × ℤ,
      G.gridHomology (ZMod 2) (fun _ => 1) univ MA.1 fun _ => (MA.2 : ℚ)) ≤ 2 ^ (n - 1) * b) :
    Module.finrank (ZMod 2) (⨁ MA : ℤ × ℤ,
      G.gridHomology (ZMod 2) (fun _ => 1) {c} MA.1 fun _ => (MA.2 : ℚ)) ≤ b := by
  rw [finrank_tildeHomology hG c] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _)

end FarTopology.KH
