import Canon.Lemmas.Cluster.Isolated
import Canon.Lemmas.Cluster.UpperBound

/-!
# The quantum Laurent phenomenon

The quantum cluster algebra of a quantum seed lies in its quantum upper cluster algebra: every
cluster monomial of every mutation equivalent seed is a Laurent polynomial in the cluster of
every other one (Berenstein and Zelevinsky, Corollary 5.2).  Consequences: the quantum upper
cluster algebra is the upper bound of the seed, the two algebras agree when the exchangeable
indices are pairwise not joined, and both are computed when there is one exchangeable index.
-/

namespace Cluster

namespace QuantumSeed

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The quantum Laurent phenomenon: the quantum cluster algebra of a quantum seed lies in its
quantum upper cluster algebra. -/
theorem clusterAlgebra_le_upperClusterAlgebra (S : QuantumSeed v F ex) :
    S.clusterAlgebra ≤ S.upperClusterAlgebra := by
  rw [S.clusterAlgebra_eq_adjoin_reachable, ← S.upperBound_eq_upperClusterAlgebra]
  refine Algebra.adjoin_le ?_
  rintro x ⟨S', hS', α, hα, rfl⟩
  have h1 : S'.M α ∈ S'.upperBound := S'.M_mem_upperBound hα
  rw [hS'.upperBound_eq] at h1
  exact h1

/-- The quantum Laurent phenomenon for monomials: a cluster monomial of a seed lies in the based
quantum torus of every mutation equivalent seed. -/
theorem M_mem_torus_of_mutationEquiv {S S' : QuantumSeed v F ex} (h : MutationEquiv S S')
    {α : ι → ℤ} (hα : ∀ i ∈ ex, 0 ≤ α i) : S.M α ∈ S'.torus := by
  have h1 : S.M α ∈ S.clusterAlgebra :=
    Algebra.subset_adjoin ⟨S, Relation.EqvGen.refl S, α, hα, rfl⟩
  have h2 := S.clusterAlgebra_le_upperClusterAlgebra h1
  rw [upperClusterAlgebra, Algebra.mem_iInf] at h2
  exact h2 ⟨S', h⟩

/-- The quantum upper cluster algebra is the upper bound of the seed: the intersection of the
based quantum torus of the seed with those of its mutations at the exchangeable indices
(Berenstein and Zelevinsky, Theorem 5.1). -/
theorem upperClusterAlgebra_eq_inf_mutate (S : QuantumSeed v F ex) :
    S.upperClusterAlgebra = S.torus ⊓ ⨅ i : ex, (S.mutate i).torus :=
  S.upperBound_eq_upperClusterAlgebra.symm

/-- An element lies in the quantum upper cluster algebra exactly when it lies in the based
quantum torus of the seed and in those of all its mutations at one exchangeable index. -/
theorem mem_upperClusterAlgebra_iff_isMutation (S : QuantumSeed v F ex) {x : F} :
    x ∈ S.upperClusterAlgebra ↔
      x ∈ S.torus ∧ ∀ (i : ex) (S' : QuantumSeed v F ex), S.IsMutation i S' → x ∈ S'.torus := by
  rw [← S.upperBound_eq_upperClusterAlgebra, mem_upperBound]
  refine and_congr_right fun _ => ⟨fun h i S' hS' => ?_, fun h i => h i _ (S.isMutation_mutate i)⟩
  rw [hS'.eq_mutate]
  exact h i

/-- A seed whose exchangeable indices are pairwise not joined by the exchange matrix has its
quantum cluster algebra equal to its quantum upper cluster algebra. -/
theorem clusterAlgebra_eq_upperClusterAlgebra_of_isolated (S : QuantumSeed v F ex)
    (hS : ∀ l j : ex, S.B l j = 0) : S.clusterAlgebra = S.upperClusterAlgebra :=
  le_antisymm S.clusterAlgebra_le_upperClusterAlgebra
    (S.upperClusterAlgebra_le_clusterAlgebra_of_isolated hS)

/-- With a single exchangeable index, the seeds reached by mutations are the seed and its
mutation. -/
theorem reachable_iff_of_forall_eq (S : QuantumSeed v F ex) (i : ex) (hi : ∀ j : ex, j = i)
    {T : QuantumSeed v F ex} : Reachable S T ↔ T = S ∨ T = S.mutate i := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      obtain ⟨j, hj⟩ := hstep
      rw [hi j] at hj
      rcases ih with rfl | rfl
      · exact Or.inr hj.eq_mutate
      · exact Or.inl (by rw [hj.eq_mutate, S.mutate_mutate])
  · rintro (rfl | rfl)
    · exact Reachable.refl _
    · exact (S.isMutation_mutate i).reachable

/-- With a single exchangeable index, the quantum upper cluster algebra is the intersection of
the based quantum tori of the seed and of its mutation. -/
theorem upperClusterAlgebra_eq_inf_of_forall_eq (S : QuantumSeed v F ex) (i : ex)
    (hi : ∀ j : ex, j = i) : S.upperClusterAlgebra = S.torus ⊓ (S.mutate i).torus := by
  rw [S.upperClusterAlgebra_eq_inf_mutate]
  congr 1
  exact le_antisymm (iInf_le _ i) (le_iInf fun j => by rw [hi j])

/-- A monomial with non-negative exponent at `i` is, up to a power of the parameter, the product
of the monomial of the vector with that exponent removed and a power of the variable at `i`. -/
theorem M_eq_smul_mul_pow (S : QuantumSeed v F ex) (i : ι) {α : ι → ℤ} (hα : 0 ≤ α i) :
    ∃ c : kˣ, S.M α = c • (S.M (Function.update α i 0) * S.M (Pi.single i 1) ^ (α i).toNat) := by
  refine ⟨v ^ (-S.form (Function.update α i 0) ((α i).toNat • Pi.single i 1)), ?_⟩
  rw [S.M_pow, ← S.M_add]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp [Int.toNat_of_nonneg hα]
  · simp [hj]

/-- With a single exchangeable index `i`, the quantum cluster algebra is generated by the
variable at `i`, the new variable of the mutation at `i`, and the monomials in the frozen
variables and their inverses. -/
theorem clusterAlgebra_eq_adjoin_of_forall_eq (S : QuantumSeed v F ex) (i : ex)
    (hi : ∀ j : ex, j = i) :
    S.clusterAlgebra = Algebra.adjoin k
      ({S.M (Pi.single (i : ι) 1), (S.mutate i).M (Pi.single (i : ι) 1)} ∪
        {x | ∃ α : ι → ℤ, α i = 0 ∧ x = S.M α}) := by
  have hex : ∀ {α : ι → ℤ}, 0 ≤ α i → ∀ j ∈ ex, 0 ≤ α j := by
    intro α hα j hj
    have := congrArg Subtype.val (hi ⟨j, hj⟩)
    simp only at this
    rw [this]
    exact hα
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rw [S.clusterAlgebra_eq_adjoin_reachable]
    refine Algebra.adjoin_le ?_
    rintro x ⟨S', hS', α, hα, rfl⟩
    have h0 : S'.M (Function.update α (i : ι) 0) = S.M (Function.update α (i : ι) 0) := by
      rcases (S.reachable_iff_of_forall_eq i hi).mp hS' with rfl | rfl
      · rfl
      · exact (S.isMutation_mutate i).2.2.1 _ (by simp)
    obtain ⟨c, hc⟩ := S'.M_eq_smul_mul_pow (i : ι) (hα i i.2)
    rw [hc, h0]
    refine Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)) _
    · exact Algebra.subset_adjoin (Or.inr ⟨_, by simp, rfl⟩)
    · rcases (S.reachable_iff_of_forall_eq i hi).mp hS' with rfl | rfl
      · exact Algebra.subset_adjoin (Or.inl (Or.inl rfl))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr rfl))
  · rintro x ((rfl | rfl) | ⟨α, hα, rfl⟩)
    · exact S.M_mem_clusterAlgebra (hex (by simp))
    · exact (S.isMutation_mutate i).reachable.M_mem_clusterAlgebra (hex (by simp))
    · exact S.M_mem_clusterAlgebra (hex hα.ge)

end QuantumSeed

end Cluster
