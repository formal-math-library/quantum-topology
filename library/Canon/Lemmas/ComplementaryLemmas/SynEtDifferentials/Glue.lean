import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations

/-!
# Gluing elements of localised modules

Elements of the localisations of a module at finitely many functions without common zero come from
one element of the module if they agree on overlaps.
-/

namespace ComplementaryLemmas.SynEtDifferentials

/-- **Gluing**: elements of localisations `N i` of a module `M` that agree on overlaps come from an
element of `M`. -/
theorem exists_glue {ι B M : Type*} [Finite ι] [CommRing B] [AddCommGroup M] [Module B M]
    (b : ι → B) (hb : Ideal.span (Set.range b) = ⊤) {C N : ι → Type*} [∀ i, CommRing (C i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module (C i) (N i)] {r : ∀ i, B →+* C i}
    (ρ : ∀ i, M →ₛₗ[r i] N i) (hu : ∀ i, IsUnit (r i (b i)))
    (hs : ∀ i y, ∃ (n : ℕ) (x : M), ρ i x = r i (b i) ^ n • y) (y : ∀ i, N i)
    (hy : ∀ i j (n : ℕ) (x₁ x₂ : M), ρ i x₁ = r i (b i) ^ n • y i → ρ j x₂ = r j (b j) ^ n • y j →
      ∃ k : ℕ, (b i * b j) ^ k • (b j ^ n • x₁ - b i ^ n • x₂) = 0) :
    ∃ x, ∀ i, ρ i x = y i := by
  classical
  have := Fintype.ofFinite ι
  choose n x hx using fun i ↦ hs i (y i)
  let N := Finset.univ.sup n
  have hN (i) : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
  obtain ⟨x', hx'⟩ : ∃ x' : ι → M, ∀ i, ρ i (x' i) = r i (b i) ^ N • y i :=
    ⟨fun i ↦ b i ^ (N - n i) • x i, fun i ↦ by
      rw [map_smulₛₗ, hx, map_pow, smul_smul, ← pow_add, Nat.sub_add_cancel (hN i)]⟩
  choose k hk using fun i j ↦ hy i j N (x' i) (x' j) (hx' i) (hx' j)
  let K := Finset.univ.sup fun ij : ι × ι ↦ k ij.1 ij.2
  have hK (i j) : k i j ≤ K :=
    Finset.le_sup (f := fun ij : ι × ι ↦ k ij.1 ij.2) (Finset.mem_univ (i, j))
  have hij (i j) : b j ^ (N + K) • b i ^ K • x' i = b i ^ (N + K) • b j ^ K • x' j := by
    have := congrArg ((b i * b j) ^ (K - k i j) • ·) (hk i j)
    simp only [smul_zero, smul_smul, ← pow_add, Nat.sub_add_cancel (hK i j)] at this
    rw [smul_sub, sub_eq_zero, smul_smul, smul_smul] at this
    rw [smul_smul, smul_smul]
    convert this using 2 <;> ring
  obtain ⟨c, hc⟩ : ∃ c : ι → B, ∑ i, c i * b i ^ (N + K) = 1 := by
    rw [← Ideal.mem_span_range_iff_exists_fun, ← Function.comp_def (· ^ (N + K)), Set.range_comp,
      Ideal.span_pow_eq_top _ hb]
    trivial
  refine ⟨∑ j, c j • b j ^ K • x' j, fun i ↦ ?_⟩
  have h : b i ^ (N + K) • ∑ j, c j • b j ^ K • x' j = b i ^ K • x' i := by
    rw [Finset.smul_sum]
    conv_rhs => rw [← one_smul B (b i ^ K • x' i), ← hc, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm, ← hij, smul_smul]
  have h' := congrArg (ρ i) h
  rw [map_smulₛₗ, map_smulₛₗ, hx', smul_smul, map_pow, map_pow, ← pow_add, add_comm K] at h'
  exact ((hu i).pow (N + K)).smul_left_cancel.1 h'

end ComplementaryLemmas.SynEtDifferentials
