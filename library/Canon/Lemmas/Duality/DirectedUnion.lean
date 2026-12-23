/-
Directed unions of open sets: compact sets, chains, and rational cochains.
-/
import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Chains and rational cochains on a directed union of open sets

Let `S` be a non-empty family of open subsets of a space `X`, directed by inclusion.  A compact
subset of the union lies in a member of `S`, and so does every singular chain carried by the
union.  Together with the divisibility of `ℚ` this passes statements on rational cochains from
the members of `S` to the union:

* `AlgebraicTopology.exists_subset_of_isCompact_of_directedOn`,
  `AlgebraicTopology.exists_mem_singularChainsIn_of_directedOn`: compact sets and chains;
* `AlgebraicTopology.exists_cochain_linearCombination_eq`: an additive functional with rational
  values on a subgroup of chains is the evaluation of a cochain;
* `AlgebraicTopology.exists_cochain_eq_coboundary_on`: a rational cochain which vanishes on the
  cycles carried by a subset `W` agrees with a coboundary on the simplices of `W`.
-/

open CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- A compact subset of the union of a non-empty directed family of open sets lies in one of
them. -/
theorem exists_subset_of_isCompact_of_directedOn {K : Set X} (hK : IsCompact K)
    {S : Set (Set X)} (hne : S.Nonempty) (hdir : DirectedOn (· ⊆ ·) S)
    (hopen : ∀ W ∈ S, IsOpen W) (hKS : K ⊆ ⋃₀ S) : ∃ W ∈ S, K ⊆ W := by
  have : Nonempty S := hne.to_subtype
  obtain ⟨W, hW⟩ := hK.elim_directed_cover (fun W : S => (W : Set X)) (fun W => hopen W W.2)
    (by rwa [← sUnion_eq_iUnion]) (directedOn_iff_directed.mp hdir)
  exact ⟨W, W.2, hW⟩

/-- A singular chain carried by the union of a non-empty directed family of open sets is carried
by one of them. -/
theorem exists_mem_singularChainsIn_of_directedOn {S : Set (Set X)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) S) (hopen : ∀ W ∈ S, IsOpen W) {k : ℕ} {z : singularChain X k}
    (hz : z ∈ singularChainsIn X (⋃₀ S) k) : ∃ W ∈ S, z ∈ singularChainsIn X W k := by
  have hK : IsCompact (⋃ σ ∈ z.support, range (SingularSimplex.toMap σ)) :=
    z.support.isCompact_biUnion fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous
  have hKS : (⋃ σ ∈ z.support, range (SingularSimplex.toMap σ)) ⊆ ⋃₀ S :=
    iUnion₂_subset fun σ hσ => by
      rintro _ ⟨t, rfl⟩
      exact (mem_singularChainsIn_iff z).1 hz σ hσ t
  obtain ⟨W, hW, hKW⟩ := exists_subset_of_isCompact_of_directedOn hK hne hdir hopen hKS
  exact ⟨W, hW, (mem_singularChainsIn_iff z).2 fun σ hσ t =>
    hKW (mem_biUnion hσ (mem_range_self t))⟩

/-- An additive functional with rational values on a subgroup of a commutative group extends to
the group: `ℚ` is divisible. -/
theorem exists_linearMap_rat_extension {C : Type*} [AddCommGroup C] (N : Submodule ℤ C)
    (f : N →ₗ[ℤ] ℚ) : ∃ g : C →ₗ[ℤ] ℚ, ∀ x : N, g x = f x := by
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℚ).extension_property N.subtype
    N.injective_subtype f
  exact ⟨g, fun x => by rw [← hg]; rfl⟩

/-- An additive functional with rational values on a subgroup of the group of singular chains is
the evaluation of a rational cochain. -/
theorem exists_cochain_linearCombination_eq {j : ℕ} (N : Submodule ℤ (singularChain X j))
    (f : N →ₗ[ℤ] ℚ) :
    ∃ ψ : singularCochain X ℚ j, ∀ z : N,
      Finsupp.linearCombination ℤ ψ (z : singularChain X j) = f z := by
  obtain ⟨g, hg⟩ := exists_linearMap_rat_extension N f
  refine ⟨fun σ => g (Finsupp.single σ 1), fun z => ?_⟩
  have h : Finsupp.linearCombination ℤ (fun σ => g (Finsupp.single σ 1)) = g := by
    refine Finsupp.lhom_ext fun σ m => ?_
    rw [Finsupp.linearCombination_single, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h, hg]

/-- **Universal coefficients over `ℚ`, on a subset.**  A rational cochain of positive degree that
vanishes on every cycle carried by a subset `W` agrees, on the simplices lying in `W`, with the
coboundary of a cochain. -/
theorem exists_cochain_eq_coboundary_on {W : Set X} {k : ℕ} (ψ : singularCochain X ℚ (k + 1))
    (h : ∀ z ∈ singularChainsIn X W (k + 1), singularChainBoundary X (k + 1) z = 0 →
      Finsupp.linearCombination ℤ ψ z = 0) :
    ∃ β : singularCochain X ℚ k, ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ W) →
      ψ σ = singularCoboundary ℚ X ℚ k β σ := by
  -- the boundary on the chains carried by `W`, onto its image
  let bdW : singularChainsIn X W (k + 1) →ₗ[ℤ] singularChain X k :=
    (singularChainBoundary X (k + 1)).comp (singularChainsIn X W (k + 1)).subtype
  let φ : singularChainsIn X W (k + 1) →ₗ[ℤ] ℚ :=
    (Finsupp.linearCombination ℤ ψ).comp (singularChainsIn X W (k + 1)).subtype
  have hker : LinearMap.ker bdW ≤ LinearMap.ker φ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact h x.1 x.2 hx
  -- `φ` factors through the image of the boundary
  obtain ⟨β, hβ⟩ := exists_cochain_linearCombination_eq (LinearMap.range bdW)
    (((LinearMap.ker bdW).liftQ φ hker).comp bdW.quotKerEquivRange.symm.toLinearMap)
  refine ⟨β, fun σ hσ => ?_⟩
  have hmem : Finsupp.single σ (1 : ℤ) ∈ singularChainsIn X W (k + 1) :=
    single_mem_singularChainsIn_of_forall_mem σ hσ 1
  have h1 := hβ ⟨bdW ⟨Finsupp.single σ 1, hmem⟩, LinearMap.mem_range_self bdW _⟩
  change _ = (LinearMap.ker bdW).liftQ φ hker
    (bdW.quotKerEquivRange.symm ⟨bdW ⟨Finsupp.single σ 1, hmem⟩, _⟩) at h1
  rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply] at h1
  have h2 := linearCombination_singularCoboundary_eq (R := ℚ) k β (Finsupp.single σ 1)
  rw [Finsupp.linearCombination_single, one_smul] at h2
  rw [h2]
  have h3 : φ ⟨Finsupp.single σ 1, hmem⟩ = ψ σ := by
    change Finsupp.linearCombination ℤ ψ (Finsupp.single σ 1) = ψ σ
    rw [Finsupp.linearCombination_single, one_smul]
  rw [← h3, ← h1]
  rfl

end AlgebraicTopology
