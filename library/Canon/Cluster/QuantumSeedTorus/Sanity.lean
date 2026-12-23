/-
Tests for `Cluster.QuantumSeed.quantumTorus`.
-/
import Canon.Cluster.QuantumSeedTorus
import Canon.Cluster.QuantumSeed.Sanity
import Canon.Lemmas.Cluster.TorusUnits

/-!
# Tests for the quantum torus of a quantum seed

The quantum torus of a seed is the span of its monomials, which are a basis of it: it is the
image of an injective homomorphism from the quantum torus of the compatibility matrix, and the
skew field of the seed is its skew field of fractions.  It is the based quantum torus beneath
the quantum upper cluster algebra, which is the intersection of the quantum tori of the mutation
equivalent seeds: the quantum torus of a seed contains the quantum cluster algebra and the
quantum upper cluster algebra, strictly when the seed has an exchangeable index, with equality
when it has none.  The inverse of a sum of two monomials is not in the quantum torus, so the
quantum torus is not the whole skew field; a reordering of the seed does not change it and a
mutation does.  Values: the seed of type `A₁` over `ℤ[q ^ (± 1 / 2)]`.
-/

namespace Cluster

namespace QuantumSeedTorusSanity

open Matrix QuantumSeedSanity

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-! ### Monomials, span and basis -/

/-- Every monomial of the toric frame lies in the quantum torus, whatever the signs of its
exponents. -/
theorem M_mem_quantumTorus (S : QuantumSeed v F ex) (α : ι → ℤ) : S.M α ∈ S.quantumTorus :=
  Algebra.subset_adjoin ⟨α, rfl⟩

/-- The inverses of the monomials lie in the quantum torus: the cluster variables of the seed,
exchangeable or frozen, are invertible in it. -/
theorem inv_M_mem_quantumTorus (S : QuantumSeed v F ex) (α : ι → ℤ) :
    (S.M α)⁻¹ ∈ S.quantumTorus := by
  rw [← S.M_neg]
  exact M_mem_quantumTorus S (-α)

/-- The quantum torus of a seed is the based quantum torus of which the quantum upper cluster
algebra is made: the span of the monomials, as a subalgebra. -/
theorem quantumTorus_eq_torus (S : QuantumSeed v F ex) : S.quantumTorus = S.torus := by
  apply le_antisymm
  · exact Algebra.adjoin_le fun x hx => Submodule.subset_span hx
  · intro x hx
    have hx' : x ∈ Submodule.span k (Set.range S.M) := hx
    exact Algebra.span_le_adjoin k _ hx'

/-- The quantum torus is the span of the monomials: no products are needed to generate it. -/
theorem mem_quantumTorus_iff (S : QuantumSeed v F ex) (x : F) :
    x ∈ S.quantumTorus ↔ x ∈ Submodule.span k (Set.range S.M) := by
  rw [quantumTorus_eq_torus]
  rfl

/-- The elements of the quantum torus are the quantum Laurent polynomials in the cluster
variables: the finite linear combinations of monomials. -/
theorem mem_quantumTorus_iff_exists_finsupp (S : QuantumSeed v F ex) (x : F) :
    x ∈ S.quantumTorus ↔ ∃ c : (ι → ℤ) →₀ k, x = c.sum fun α a => a • S.M α := by
  rw [mem_quantumTorus_iff, Finsupp.mem_span_range_iff_exists_finsupp]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

/-- A sum of multiples of monomials lies in the quantum torus, also when it is written as a sum
over all exponents: such a sum is zero unless finitely many of its terms are not zero. -/
theorem finsum_smul_M_mem_quantumTorus (S : QuantumSeed v F ex) (c : (ι → ℤ) → k) :
    ∑ᶠ α, c α • S.M α ∈ S.quantumTorus :=
  finsum_induction (· ∈ S.quantumTorus) (zero_mem _) (fun _ _ => add_mem)
    fun α => Subalgebra.smul_mem _ (M_mem_quantumTorus S α) _

/-- The monomials are a basis of the quantum torus: it is the based quantum torus of the
seed. -/
theorem exists_basis_quantumTorus (S : QuantumSeed v F ex) :
    ∃ b : Module.Basis (ι → ℤ) k S.quantumTorus, ∀ α, (b α : F) = S.M α := by
  let w : (ι → ℤ) → S.quantumTorus := fun α => ⟨S.M α, M_mem_quantumTorus S α⟩
  have hli : LinearIndependent k w :=
    LinearIndependent.of_comp S.quantumTorus.val.toLinearMap S.M_linearIndependent
  have hsp : ⊤ ≤ Submodule.span k (Set.range w) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.span k (Set.range S.M) := (mem_quantumTorus_iff S x).1 hx
    have hmap : Submodule.map S.quantumTorus.val.toLinearMap (Submodule.span k (Set.range w)) =
        Submodule.span k (Set.range S.M) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hmap] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy
  exact ⟨Module.Basis.mk hli hsp, fun α => by rw [Module.Basis.mk_apply]⟩

/-- The quantum torus of a seed is a quantum torus of its compatibility matrix: the quantum
torus of the form of `Λ` at the parameter `v` maps isomorphically onto it, the generators going
to the monomials. -/
theorem exists_algHom_range_eq_quantumTorus (S : QuantumSeed v F ex) :
    ∃ φ : Skein.QuantumTorus k v (TorusModel.form S.Λ) →ₐ[k] F,
      (∀ α, φ (Skein.QuantumTorus.e v (TorusModel.form S.Λ) α) = S.M α) ∧
        Function.Injective φ ∧ φ.range = S.quantumTorus := by
  rw [quantumTorus_eq_torus]
  exact exists_quantumTorus_algHom S

/-- The skew field of a seed is a skew field of fractions of the quantum torus of the seed. -/
theorem isSkewFieldOfFractions_quantumTorus (S : QuantumSeed v F ex) :
    IsSkewFieldOfFractions (S.quantumTorus.val : S.quantumTorus →+* F) :=
  quantumTorus_eq_torus S ▸ isSkewFieldOfFractions_torus S

/-! ### Cluster algebras and upper cluster algebras -/

/-- The quantum upper cluster algebra of a seed is the intersection of the quantum tori of all
the seeds that are mutation equivalent to it. -/
theorem upperClusterAlgebra_eq_iInf_quantumTorus (S : QuantumSeed v F ex) :
    S.upperClusterAlgebra =
      ⨅ S' : {S' : QuantumSeed v F ex // S.MutationEquiv S'}, S'.1.quantumTorus :=
  iInf_congr fun S' => (quantumTorus_eq_torus S'.1).symm

/-- The quantum upper cluster algebra of a seed lies in the quantum torus of every mutation
equivalent seed, in particular in that of the seed itself. -/
theorem upperClusterAlgebra_le_quantumTorus {S S' : QuantumSeed v F ex}
    (h : S.MutationEquiv S') : S.upperClusterAlgebra ≤ S'.quantumTorus := by
  rw [quantumTorus_eq_torus]
  exact upperClusterAlgebra_le_torus h

/-- The quantum Laurent phenomenon: the quantum cluster algebra of a seed lies in the quantum
torus of every mutation equivalent seed. -/
theorem clusterAlgebra_le_quantumTorus {S S' : QuantumSeed v F ex} (h : S.MutationEquiv S') :
    S.clusterAlgebra ≤ S'.quantumTorus :=
  (clusterAlgebra_le_upperClusterAlgebra S).trans (upperClusterAlgebra_le_quantumTorus h)

/-- With an exchangeable index the quantum upper cluster algebra is strictly smaller than the
quantum torus of the seed. -/
theorem upperClusterAlgebra_lt_quantumTorus (S : QuantumSeed v F ex) (i : ex) :
    S.upperClusterAlgebra < S.quantumTorus := by
  rw [quantumTorus_eq_torus]
  exact upperClusterAlgebra_lt_torus S i

/-- Without exchangeable indices the quantum torus is the quantum upper cluster algebra and
the quantum cluster algebra of the seed. -/
theorem quantumTorus_eq_of_empty (S : QuantumSeed v F (∅ : Finset ι)) :
    S.quantumTorus = S.upperClusterAlgebra ∧ S.quantumTorus = S.clusterAlgebra := by
  rw [quantumTorus_eq_torus, upperClusterAlgebra_eq_torus_of_empty,
    clusterAlgebra_eq_torus_of_empty]
  exact ⟨rfl, rfl⟩

/-! ### What is not in the quantum torus -/

/-- The inverse of a sum of two different monomials is not in the quantum torus: a quantum
Laurent polynomial with two terms is not invertible there. -/
theorem inv_add_not_mem_quantumTorus (S : QuantumSeed v F ex) {p m : ι → ℤ} (hne : p ≠ m) :
    (S.M p + S.M m)⁻¹ ∉ S.quantumTorus := by
  rw [quantumTorus_eq_torus]
  exact inv_add_not_mem_torus S hne

/-- The quantum torus of a seed with at least one index is not the whole skew field. -/
theorem quantumTorus_ne_top [Nonempty ι] (S : QuantumSeed v F ex) : S.quantumTorus ≠ ⊤ := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : (0 : ι → ℤ) ≠ Pi.single i 1 := fun h0 => by
    have := congrFun h0 i
    simp at this
  exact inv_add_not_mem_quantumTorus S hne (h ▸ Algebra.mem_top)

/-! ### Reorderings and mutations -/

/-- A reordering of the indices of a seed does not change its quantum torus. -/
theorem quantumTorus_eq_of_isReordering {σ : Equiv.Perm ι} {S S' : QuantumSeed v F ex}
    (h : QuantumSeed.IsReordering σ S S') : S'.quantumTorus = S.quantumTorus := by
  unfold QuantumSeed.quantumTorus
  rw [range_M_eq_of_isReordering h]

/-- The new cluster variable of a mutation lies in the quantum torus of the old seed: it is
the sum of two monomials of the old seed. -/
theorem M_single_mem_quantumTorus_of_isMutation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') : S'.M (Pi.single (i : ι) 1) ∈ S.quantumTorus := by
  rw [h.2.2.2]
  exact add_mem (M_mem_quantumTorus S _) (M_mem_quantumTorus S _)

/-- The inverse of the exchanged variable of a seed is not in the quantum torus of the mutated
seed. -/
theorem inv_M_single_not_mem_quantumTorus_of_isMutation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') : (S.M (Pi.single (i : ι) 1))⁻¹ ∉ S'.quantumTorus := by
  rw [quantumTorus_eq_torus]
  exact inv_M_single_not_mem_torus_of_isMutation h

/-- A mutation changes the quantum torus: the quantum torus belongs to the seed, not to its
mutation class. -/
theorem quantumTorus_ne_of_isMutation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') : S.quantumTorus ≠ S'.quantumTorus := fun he =>
  inv_M_single_not_mem_quantumTorus_of_isMutation h (he ▸ inv_M_mem_quantumTorus S _)

/-! ### The seed of type `A₁` over `ℤ[q ^ (± 1 / 2)]` -/

/-- In the seed of type `A₁` with one frozen index the inverse of the exchangeable variable
`X₀` lies in the quantum torus and not in the quantum upper cluster algebra. -/
theorem seedA₁_inv_mem_quantumTorus :
    (seedA₁.M (Pi.single 0 1))⁻¹ ∈ seedA₁.quantumTorus ∧
      (seedA₁.M (Pi.single 0 1))⁻¹ ∉ seedA₁.upperClusterAlgebra :=
  ⟨inv_M_mem_quantumTorus seedA₁ _, inv_M_single_not_mem_upperClusterAlgebra seedA₁ i₀⟩

/-- In the seed of type `A₁` the element `1 + X₀` has no inverse in the quantum torus. -/
theorem seedA₁_inv_one_add_not_mem_quantumTorus :
    (1 + seedA₁.M (Pi.single 0 1))⁻¹ ∉ seedA₁.quantumTorus := by
  rw [← M_zero seedA₁]
  refine inv_add_not_mem_quantumTorus seedA₁ fun h0 => ?_
  have := congrFun h0 0
  simp at this

/-- In the seed of type `A₁` the quantum Laurent polynomial `X₀⁻¹ + q ^ (1 / 2) • X₀ X₁⁻¹`, with
a negative exponent at the exchangeable and at the frozen variable, lies in the quantum
torus. -/
theorem seedA₁_laurent_mem_quantumTorus :
    (seedA₁.M (Pi.single 0 1))⁻¹ +
        qHalf • (seedA₁.M (Pi.single 0 1) * (seedA₁.M (Pi.single 1 1))⁻¹) ∈
      seedA₁.quantumTorus :=
  add_mem (inv_M_mem_quantumTorus seedA₁ _)
    (Subalgebra.smul_mem _ (mul_mem (M_mem_quantumTorus seedA₁ _)
      (inv_M_mem_quantumTorus seedA₁ _)) _)

end QuantumSeedTorusSanity

end Cluster
