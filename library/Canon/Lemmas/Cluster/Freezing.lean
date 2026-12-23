import Canon.Cluster.Freezing
import Canon.Lemmas.Cluster.Reordering

/-!
# Mutations and cluster algebras of frozen quantum seeds

Mutations of the frozen seed are the frozen mutations of
the seed, so the quantum upper cluster algebra grows under freezing, while every element of the
quantum cluster algebra of a seed frozen at one index becomes an element of the quantum
cluster algebra of the seed after multiplication by a power of the cluster variable at that
index.
-/

namespace Cluster

namespace QuantumSeed

open Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- Freezing commutes with mutation at an index that stays exchangeable. -/
theorem IsMutation.freeze {S S' : QuantumSeed v F ex} {ex' : Finset ι} (h : ex' ⊆ ex) {i : ex'}
    (hm : S.IsMutation (⟨(i : ι), h i.2⟩ : ex) S') :
    (S.freeze ex' h).IsMutation i (S'.freeze ex' h) := by
  have hE : mutationE (S.freeze ex' h).B i = mutationE S.B ⟨i, h i.2⟩ := by
    ext j l
    simp [mutationE, QuantumSeed.freeze]
  refine ⟨?_, ?_, hm.2.2.1, hm.2.2.2⟩
  · ext j l
    have hinj : ((⟨l, h l.2⟩ : ex) = ⟨i, h i.2⟩) ↔ l = i := by
      rw [Subtype.mk.injEq, Subtype.ext_iff]
    change S'.B j ⟨l, h l.2⟩ = _
    rw [hm.1]
    simp [matrixMutation, QuantumSeed.freeze, hinj]
  · rw [hE]
    exact hm.2.1

/-- Every seed reached by mutations from a frozen seed is the frozen form of a seed reached by
mutations from the seed. -/
theorem Reachable.of_freeze {S : QuantumSeed v F ex} {ex' : Finset ι} (h : ex' ⊆ ex)
    {T : QuantumSeed v F ex'} (hr : Reachable (S.freeze ex' h) T) :
    ∃ S', Reachable S S' ∧ T = S'.freeze ex' h := by
  induction hr with
  | refl => exact ⟨S, Reachable.refl S, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    obtain ⟨S₁, hS₁, rfl⟩ := ih
    exact ⟨S₁.mutate ⟨i, h i.2⟩, hS₁.trans (S₁.isMutation_mutate _).reachable,
      hi.unique (IsMutation.freeze h (S₁.isMutation_mutate _))⟩

/-- The quantum upper cluster algebra grows under freezing. -/
theorem upperClusterAlgebra_le_freeze (S : QuantumSeed v F ex) (ex' : Finset ι) (h : ex' ⊆ ex) :
    S.upperClusterAlgebra ≤ (S.freeze ex' h).upperClusterAlgebra := by
  intro x hx
  rw [mem_upperClusterAlgebra_iff] at hx ⊢
  intro T hT
  obtain ⟨S', hS', rfl⟩ := hT.of_freeze h
  exact hx S' hS'

/-- Mutations of a frozen seed do not change the monomials of the vectors supported on the
frozen indices. -/
theorem Reachable.M_eq_of_freeze {S : QuantumSeed v F ex} {ex' : Finset ι} (h : ex' ⊆ ex)
    {T : QuantumSeed v F ex'} (hr : Reachable (S.freeze ex' h) T) {α : ι → ℤ}
    (hα : ∀ i ∈ ex', α i = 0) : T.M α = S.M α := by
  induction hr with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    rw [hi.2.2.1 α (hα i i.2), ih]

/-- Every element of the quantum cluster algebra of a seed frozen at one index becomes an
element of the quantum cluster algebra of the seed after multiplication by a power of the
cluster variable at that index. -/
theorem exists_pow_mul_mem_clusterAlgebra_of_mem_freeze (S : QuantumSeed v F ex) (j₀ : ι) {x : F}
    (hx : x ∈ (S.freeze (ex.erase j₀) (Finset.erase_subset j₀ ex)).clusterAlgebra) :
    ∃ c : ℕ, S.M (Pi.single j₀ 1) ^ c * x ∈ S.clusterAlgebra := by
  classical
  have hsub := Finset.erase_subset j₀ ex
  let G₀ : Set F := {y | ∃ S' : QuantumSeed v F ex, Reachable S S' ∧
    S'.M (Pi.single j₀ 1) = S.M (Pi.single j₀ 1) ∧
    ∃ α : ι → ℤ, (∀ i ∈ ex, 0 ≤ α i) ∧ y = S'.M α}
  have hA₀ : Algebra.adjoin k G₀ ≤ S.clusterAlgebra := by
    rw [S.clusterAlgebra_eq_adjoin_reachable]
    refine Algebra.adjoin_mono ?_
    rintro y ⟨S', hS', -, α, hα, rfl⟩
    exact ⟨S', hS', α, hα, rfl⟩
  have hconj : ∀ a ∈ Algebra.adjoin k G₀, ∃ a' ∈ Algebra.adjoin k G₀,
      S.M (Pi.single j₀ 1) * a = a' * S.M (Pi.single j₀ 1) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨S', hS', hX, α, hα, rfl⟩ := hy
      have hmem : S'.M α ∈ Algebra.adjoin k G₀ :=
        Algebra.subset_adjoin ⟨S', hS', hX, α, hα, rfl⟩
      refine ⟨v ^ (2 * S'.form (Pi.single j₀ 1) α) • S'.M α,
        Subalgebra.smul_mem _ hmem _, ?_⟩
      rw [← hX, S'.M_comm, smul_mul_assoc]
    | algebraMap r =>
      exact ⟨algebraMap k F r, Subalgebra.algebraMap_mem _ r, (Algebra.commutes r _).symm⟩
    | add a b _ _ iha ihb =>
      obtain ⟨a', ha', ea⟩ := iha
      obtain ⟨b', hb', eb⟩ := ihb
      exact ⟨a' + b', Subalgebra.add_mem _ ha' hb', by rw [mul_add, ea, eb, add_mul]⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨a', ha', ea⟩ := iha
      obtain ⟨b', hb', eb⟩ := ihb
      exact ⟨a' * b', Subalgebra.mul_mem _ ha' hb', by
        rw [← mul_assoc, ea, mul_assoc, eb, mul_assoc]⟩
  have hconjpow : ∀ (c : ℕ), ∀ a ∈ Algebra.adjoin k G₀, ∃ a' ∈ Algebra.adjoin k G₀,
      S.M (Pi.single j₀ 1) ^ c * a = a' * S.M (Pi.single j₀ 1) ^ c := by
    intro c
    induction c with
    | zero => exact fun a ha => ⟨a, ha, by simp⟩
    | succ c ih =>
      intro a ha
      obtain ⟨a', ha', ea⟩ := hconj a ha
      obtain ⟨a'', ha'', ea'⟩ := ih a' ha'
      exact ⟨a'', ha'', by rw [pow_succ, mul_assoc, ea, ← mul_assoc, ea', mul_assoc]⟩
  have hX : S.M (Pi.single j₀ 1) ∈ Algebra.adjoin k G₀ := by
    refine Algebra.subset_adjoin ⟨S, Reachable.refl S, rfl, Pi.single j₀ 1, fun i _ => ?_, rfl⟩
    by_cases hi : i = j₀
    · subst hi
      simp
    · simp [hi]
  suffices hmain : ∃ c : ℕ, S.M (Pi.single j₀ 1) ^ c * x ∈ Algebra.adjoin k G₀ by
    obtain ⟨c, hc⟩ := hmain
    exact ⟨c, hA₀ hc⟩
  rw [clusterAlgebra_eq_adjoin_reachable] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨T, hT, α, hα, rfl⟩ := hy
    obtain ⟨S', hS', rfl⟩ := hT.of_freeze hsub
    have hXS' : S'.M (Pi.single j₀ 1) = S.M (Pi.single j₀ 1) := by
      refine hT.M_eq_of_freeze hsub fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
    refine ⟨(-α j₀).toNat, ?_⟩
    change S.M (Pi.single j₀ 1) ^ (-α j₀).toNat * S'.M α ∈ _
    rw [← hXS', S'.M_pow, S'.M_mul_M]
    have hmem : S'.M ((-α j₀).toNat • (Pi.single j₀ 1 : ι → ℤ) + α) ∈ Algebra.adjoin k G₀ := by
      refine Algebra.subset_adjoin ⟨S', hS', hXS', _, fun i hi => ?_, rfl⟩
      by_cases hij : i = j₀
      · subst hij
        rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
        omega
      · have := hα i (Finset.mem_erase.mpr ⟨hij, hi⟩)
        simpa [hij] using this
    exact Subalgebra.smul_mem _ hmem _
  | algebraMap r => exact ⟨0, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨c, hc⟩ := iha
    obtain ⟨d, hd⟩ := ihb
    refine ⟨c + d, ?_⟩
    have e1 : S.M (Pi.single j₀ 1) ^ (c + d) * (a + b) =
        S.M (Pi.single j₀ 1) ^ d * (S.M (Pi.single j₀ 1) ^ c * a) +
          S.M (Pi.single j₀ 1) ^ c * (S.M (Pi.single j₀ 1) ^ d * b) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm d c]
    rw [e1]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hX d) hc)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hX c) hd)
  | mul a b _ _ iha ihb =>
    obtain ⟨c, hc⟩ := iha
    obtain ⟨d, hd⟩ := ihb
    obtain ⟨a', ha', ea⟩ := hconjpow d _ hc
    refine ⟨d + c, ?_⟩
    have e1 : S.M (Pi.single j₀ 1) ^ (d + c) * (a * b) =
        a' * (S.M (Pi.single j₀ 1) ^ d * b) := by
      rw [pow_add, mul_assoc, ← mul_assoc _ a b, ← mul_assoc, ea, mul_assoc]
    rw [e1]
    exact Subalgebra.mul_mem _ ha' hd

end QuantumSeed

end Cluster
